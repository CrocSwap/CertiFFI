# SPDX-License-Identifier: Apache-2.0
"""An index of the lemmas and definitions that a proof by hand can use, made from the compiled library.

    python3 -B -m tools.open_door.index build --out DIR
    python3 -B -m tools.open_door.index find DIR [WORD ...] [--purpose P] [--op OP] [--concludes NAME] [--core]

`build` needs the built library. It writes DIR/index.jsonl (all names, one JSON object per line), DIR/core.jsonl
(the names in core.txt) and DIR/core.md (the same to read). `find` prints the entries that match everything asked.
The words are looked for in the name, the statement and the doc comment.

The statements come from Lean. The purpose is a rough sorting by rules in this file, a help for searching and no more.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from ..walk_gen.safety.step_table import TABLE
from .check import current_library

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
CARD = "CertiFFI.Card."
BELOW = "IsaWitness.Release.Export."
SOURCES = ("CertiFFI/Card/Entry", "CertiFFI/Card/Walk", "CertiFFI/Card/Interrupt",
           "CertiFFI/Card/Rules/Release/Export/KitLoadVal.lean", "CertiFFI/Card/Rules/Release/Export/KitMemDefs.lean")
PURPOSES = {
    "claim": "Claim texts: what a certificate says",
    "code": "The code of the function: instructions, addresses, access plan",
    "state": "Machine states, registers, runs",
    "step": "One instruction: from the state before to the state after",
    "record": "Turn a step into a recorded step, and join recorded steps",
    "read": "Loads: a place can be read and holds this value",
    "write": "Stores: a place can be written, and what the memory holds afterwards",
    "span": "The touched bytes lie in the allowed area",
    "loop": "Loops and searches",
    "stack": "Stack frames and saved registers",
    "call": "Calls of other functions",
    "value": "From register values to the model: words, flags, comparisons, divisions",
    "finish": "The return and the end of the proof",
    "example": "The example state: all conditions can hold together",
    "two runs": "Constant time: two runs compared",
    "interrupted": "Runs that Linux interrupts",
    "generator": "Shapes that our generator uses for its own header",
    "other": "Everything else",
}
STEP_RULES = {}
for _tag, _entry in TABLE.items():
    for _rule in _entry.rules:
        STEP_RULES.setdefault(_rule, set()).add(_tag)


# Definitions whose module or conclusion does not show what they are for.
NAMED = {"ReadOK": "read", "ReadGrant": "read", "WriteNormalOK": "write", "WriteNoAlias": "write", "Timed": "step",
         "Continues": "step", "NonRaiserWord": "step", "destination": "read", "Width": "read", "inRange": "read", "AccessPlan": "code"}


def purpose(entry):
    """The first rule that fits. The conclusion of a theorem counts more than the module."""
    name, module = entry["name"].removeprefix(CARD).removeprefix(BELOW), entry["module"].removeprefix(CARD).removeprefix(BELOW)
    end = module.rsplit(".", 1)[-1]
    head = [x.rsplit(".", 1)[-1] for x in entry["conclusion"]]
    first = head[0] if head and entry["kind"] == "theorem" else ""
    begins = lambda *words: end.startswith(words)
    if ".Claim." in f".{name}.":
        return "claim"
    if named := NAMED.get(name.rsplit(".", 1)[-1]):
        return named
    if begins("Certify"):
        return "generator"
    if begins("Platform", "TreeInverse") or ".Platform." in f".{name}.":
        return "example"
    if entry["ops"] or first == "Timed":
        return "step"
    if first in ("SpanAt",) or end in ("SpanAt", "AccessSpan"):
        return "span"
    if module.startswith(("Interrupt", "Entry.Interrupted")) and not name.endswith((".SpanAt", ".narrow")):
        return "interrupted"
    if first in ("ReadOK", "ReadsAs"):
        return "read"
    if first in ("WriteNormalOK", "WriteOK", "WriteNoAlias", "WordOutput", "Effect", "wordView", "SameOn"):
        return "write"
    if begins("CT0", "CT1", "CT2", "TwoRun"):
        return "two runs"
    if begins("Known", "Call", "SnapshotCall"):
        return "call"
    if begins("Saved", "LocalArray", "Local", "Frame", "CalleeFrame", "ByteBudget", "Spill"):
        return "stack"
    if first in ("RecordedContract", "RecordedContractN", "Recorded") or begins("Recorded", "ByteAccess", "Retired", "Retry"):
        return "record"
    if begins("Finish", "Return", "Assembly", "FirstReturn"):
        return "finish"
    if begins("Loop", "ValueLoop", "Exit", "Range", "Latch", "Counter", "RegionLoop"):
        return "loop"
    if begins("Store", "Version", "Write", "Stp", "Str"):
        return "write"
    if begins("Load", "Ldr", "Ldp", "Read", "Table", "OffsetRead", "KitLoad"):
        return "read"
    if begins("Layout", "Listing", "Site", "Straight"):
        return "code"
    if module.startswith("Entry.CallSafety") and (first in ("Eq", "Iff", "And", "Ne", "LE", "LT") or
                                                 begins("Scalar", "Flag", "Compare", "Divide", "Branch", "Transfer", "Value")):
        return "value"
    if begins("WordResult", "Lower"):
        return "value"
    if begins("OpStep", "Region", "Snapshot", "Bytes", "State", "Env"):
        return "state"
    return "other"


def source(entry, root):
    """The text of a definition. Its name and type alone do not say what it means."""
    if entry["kind"] not in ("def", "abbrev", "structure", "inductive") or not entry["line"]:
        return None
    package = root / ".lake/packages/IsaWitness" if entry["module"].startswith("IsaWitness.") else root
    path = package / (entry["module"].replace(".", "/") + ".lean")
    text = "\n".join(path.read_text().splitlines()[entry["line"] - 1:entry["last"]])
    return re.sub(r"\A\s*/--.*?-/\s*", "", text, flags=re.S)


def core_names():
    lines = (HERE / "core.txt").read_text().splitlines()
    return [line.strip() for line in lines if line.strip() and not line.startswith("#")]


def sort(raw, root=ROOT):
    """All entries with purpose and instructions, and the entries of the core list in its order."""
    entries = []
    for line in raw.splitlines():
        entry = json.loads(line)
        last = entry["name"].rsplit(".", 1)[-1]
        rule = last if last in STEP_RULES else last.removesuffix("Timed")
        entry["ops"] = sorted(STEP_RULES.get(rule, ())) if entry["kind"] == "theorem" else []
        entry["purpose"] = purpose(entry)
        entry["source"] = source(entry, root)
        entry["core"] = False
        entries.append(entry)
    known = {entry["name"]: entry for entry in entries}
    names = core_names()
    full = {name: name if name.startswith("IsaWitness.") else CARD + name for name in names}
    gone = [name for name in names if full[name] not in known]
    if gone or len(set(names)) != len(names):
        raise ValueError(f"core.txt names what the library does not have, or a name twice: {gone}")
    core = [known[full[name]] for name in names]
    for entry in core:
        entry["core"] = True
    return entries, core


def opened():
    """The `open` lines of index.lean, which the names in the statements suppose."""
    return "\n".join(line for line in (HERE / "index.lean").read_text().splitlines()
                     if line.startswith(("open CertiFFI", "open IsaWitness")))


def page(core):
    out = ["# Lemmas and definitions for a proof by hand: the core list", "",
           "Made by `tools/open_door/index.py` from the compiled library. Do not edit. The names come from "
           "`tools/open_door/core.txt`: what the proofs of 18 accepted example programs use, the claim texts, "
           "and what proofs by hand needed. "
           "All other names: `python3 -B -m tools.open_door.index find`.", "",
           "Every name begins with `CertiFFI.Card.`, left out in the headings, or with `IsaWitness.`. The statements suppose:", "", "```lean", opened(), "```", ""]
    groups = {key: [e for e in core if e["purpose"] == key] for key in PURPOSES}
    out += ["| What for | Names |", "| --- | --- |"]
    out += [f"| {PURPOSES[key]} | {', '.join('`' + '.'.join(e['name'].split('.')[-2:]) + '`' for e in some)} |"
            for key, some in groups.items() if some] + [""]
    for key, title in PURPOSES.items():
        some = [entry for entry in core if entry["purpose"] == key]
        if not some:
            continue
        out += [f"## {title}", ""]
        if key == "step":
            out += ["| Instruction | Lemma |", "| --- | --- |"]
            out += [f"| {', '.join(e['ops']) or 'see the statement'} | `{e['name'].removeprefix(CARD)}` |" for e in some] + [""]
        for entry in some:
            out += [f"### {entry['name'].removeprefix(CARD)}", ""]
            if entry["doc"]:
                out += [" ".join(entry["doc"].split()), ""]
            out += ["```lean", entry["source"] or entry["statement"], "```", ""]
    return "\n".join(out)


def modules(root=ROOT):
    files = [f for s in SOURCES for f in ([root / s] if s.endswith(".lean") else sorted((root / s).rglob("*.lean")))]
    return [".".join(f.relative_to(root).with_suffix("").parts) for f in files]


def program(root=ROOT):
    """The Lean program with one import for each module that the index covers."""
    imports = "\n".join(f"import {name}" for name in modules(root))
    return (HERE / "index.lean").read_text().replace("import Lean\n", f"import Lean\n{imports}\n", 1)


def build(out, lean=None):
    if lean is None:
        current_library()
        lean = ("lake", "env", "lean")
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as folder:
        file, raw = Path(folder) / "Index.lean", Path(folder) / "raw.jsonl"
        file.write_text(program())
        run = subprocess.run([*lean, str(file)], cwd=ROOT, env=os.environ | {"OPEN_DOOR_INDEX": str(raw)},
                             capture_output=True, text=True)
        if run.returncode or "INDEX DONE" not in run.stdout:
            raise RuntimeError("Lean could not read the library. Is it built?\n" + (run.stdout + run.stderr)[-2000:])
        return write(raw.read_text(), out)


def write(raw, out):
    entries, core = sort(raw)
    for name, some in (("index.jsonl", entries), ("core.jsonl", core)):
        (out / name).write_text("".join(json.dumps(entry, ensure_ascii=False) + "\n" for entry in some))
    (out / "core.md").write_text(page(core))
    return len(entries), len(core)


def find(entries, words=(), *, purpose=None, op=None, concludes=None, core=False):
    """The entries that match everything. Names that hold a word come first, then the core list."""
    words = [w.lower() for w in words]
    found = []
    for e in entries:
        text = " ".join((e["name"], e["statement"], e["doc"] or "")).lower()
        if (all(w in text for w in words) and (purpose in (None, e["purpose"])) and (op is None or op in e["ops"]) and
                (not core or e["core"]) and
                (concludes is None or any(c == concludes or c.endswith("." + concludes) for c in e["conclusion"]))):
            found.append(e)
    return sorted(found, key=lambda e: (-sum(w in e["name"].lower() for w in words), not e["core"], len(e["statement"])))


def main(argv=None):
    parser = argparse.ArgumentParser(description="Index of lemmas and definitions for a proof by hand")
    sub = parser.add_subparsers(dest="command", required=True)
    make = sub.add_parser("build", help="read the built library")
    make.add_argument("--out", type=Path, required=True, metavar="DIR", help="folder for the index")
    look = sub.add_parser("find", help="search an index")
    look.add_argument("folder", type=Path, help="the folder that `build` wrote")
    look.add_argument("words", nargs="*", metavar="WORD",
                      help="show only entries with all these words in the name, the statement or the comment")
    look.add_argument("--purpose", choices=PURPOSES, metavar="P", help="show only entries for this purpose: " +
                      ", ".join(PURPOSES) + ". A rough sorting")
    look.add_argument("--op", choices=sorted(TABLE), metavar="OP", help="show only the theorems that carry out this "
                      "instruction, for example ldp. The JSON of the listing command names each instruction so, as `op`. These "
                      "theorems conclude `Timed`: a run from the state before to the state after, with its number of steps. "
                      "What such a theorem needs, for example ReadOK, has no `op`")
    look.add_argument("--concludes", metavar="NAME", help="show only theorems that give NAME, for example "
                      "ReadOK: memory can be read at an address and holds a value there")
    look.add_argument("--core", action="store_true", help="show only the core list: about 300 names that finished proofs "
                      "used or that a proof by hand needed. Look here first")
    look.add_argument("--limit", type=int, default=20, help="show at most this many (normally 20)")
    look.add_argument("--json", action="store_true", help="print JSON and not text")
    args = parser.parse_args(argv)
    if args.command == "build":
        print("index: %d names, core list: %d" % build(args.out))
        return 0
    entries = [json.loads(line) for line in (args.folder / "index.jsonl").read_text().splitlines()]
    found = find(entries, args.words, purpose=args.purpose, op=args.op, concludes=args.concludes, core=args.core)
    for e in found[:args.limit]:
        if args.json:
            print(json.dumps(e, ensure_ascii=False))
        else:
            print(f"-- {e['kind']}, {e['purpose']}, {e['module']}:{e['line']}\n{e['source'] and e['name'] + chr(10) + e['source'] or e['statement']}\n")
    print(f"{len(found)} found" + (f", {args.limit} shown" if len(found) > args.limit else ""), file=sys.stderr)
    if not found:
        asked = dict(purpose=args.purpose, op=args.op, concludes=args.concludes)
        alone = [(f"--{key} {value}", find(entries, **{key: value})) for key, value in asked.items() if value]
        alone += [(word, find(entries, [word])) for word in args.words] + [("--core", find(entries, core=True))] * args.core
        if len(alone) > 1:
            print("Each part alone: " + ", ".join(f"{name}: {len(some)}" for name, some in alone), file=sys.stderr)
    return 0 if found else 1


if __name__ == "__main__":
    raise SystemExit(main())
