# SPDX-License-Identifier: Apache-2.0
"""After pass 1 left a goal: look for an input on which the program and the model differ.

The value of the program is the one in the goal, so in the statement that the proof needs. Lean's kernel computes both
sides, see differ.lean. This runs after the verdict and cannot change it. Finding nothing proves nothing.
"""
import json
import os
from pathlib import Path
import re
import resource
import signal
import subprocess

from . import struct_spec, wraps
from .typed_spec import _headers

RULES = Path(__file__).with_name("differ.lean")
COUNT = 20000            # sample inputs for each function, at most
SECONDS = 30             # for the whole run, with the start of Lean
MILLISECONDS = 6000      # for each function; less if there are several
MEMORY = 20 << 30       # bytes that the run can reserve. The library that Lean maps counts for 12 GB of it.
# Not `overlap`: its goal speaks of more lists than a call can have, so an input could be one that no call has.
FORMS = (None, "scalar", "struct", "table", "search", "record", "map", "fixed")
SHOWN = 16               # numbers of one list in the message
_MODELS = re.compile(r"\bmodels\s+[A-Za-z_][A-Za-z_0-9.]*")


def program(text, before):
    """The Lean text to run: the rules, then the author's file with `differ` in place of each proof."""
    code = _headers(text)
    ends = [m.end() for m in _MODELS.finditer(code)]
    each = min(MILLISECONDS, 3 * MILLISECONDS // max(len(ends), 1))
    pieces, at = [], 0
    for end in ends:
        pieces += [text[at:end], f"\n  by differ {COUNT} {each}\n"]
        at = end
    imports = "".join(line + "\n" for line in before.splitlines() if line.startswith("import "))
    rest = "".join(line + "\n" for line in before.splitlines() if not line.startswith("import "))
    rules = RULES.read_text()
    assert rules.count("import Lean\n") == 1
    return rules.replace("import Lean\n", "import Lean\n" + imports) + rest + "".join(pieces) + text[at:]


def _limit():
    """The kernel can be asked for a number with 2^60 digits. It then reports an error instead of taking all memory."""
    hard = resource.getrlimit(resource.RLIMIT_DATA)[1]
    limit = MEMORY if hard == resource.RLIM_INFINITY else min(MEMORY, hard)
    resource.setrlimit(resource.RLIMIT_DATA, (limit, limit))


def _run(args, log, errors):
    """The output so far also counts if the time is over."""
    with log.open("wb") as output, errors.open("wb") as other:
        process = subprocess.Popen(args, stdout=output, stderr=other, start_new_session=True, preexec_fn=_limit)
        try:
            process.wait(timeout=SECONDS)
        except BaseException as exc:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            if not isinstance(exc, subprocess.TimeoutExpired):
                raise


def look(out, build, unproved):
    """One entry for each function. `build` is the command that built the author's part, `unproved` the functions that Lean
    reported an error for, or None if that is not clear. A failure of this step is noted and changes nothing else.

    In the goal of a caller the model of the called function stands for its code. That is the program only if the called
    function is proved. So a caller is left out unless it is the only one without a proof."""
    try:
        text = (out / "input.lean").read_text()
        # With several functions a proof stands after each certify line, so only the text up to the first one is whole.
        first = _MODELS.search(_headers(text)).end()
        before, found, _ = (out / "Author.lean").read_text().partition(text[:first])
        lake = build[:build.index("build")]
        assert found, "the author's file is not in the file that Lean read"
        path = out / "Differ.lean"
        path.write_text(program(text, before))
        log = out / "differ.log"
        _run([*lake, "env", "lean", "-j1", "-M8192", "-DElab.async=false", str(path.resolve())], log, out / "differ.err.log")
        found = [json.loads(line.split("\t", 1)[1]) for line in log.read_text(errors="replace").splitlines()
                 if line.startswith("DIFFER\t")]
        if not found:
            return dict(ran=False, reason="see differ.log")
        for entry in found:
            name = entry["name"].removesuffix(".certified")
            entry["name"] = name
            if entry.get("calls") and unproved != {name.split(".", 1)[-1]}:
                entry.clear()
                entry.update(name=name, skipped="calls a function that may have no proof")
            elif entry.get("found"):
                entry["shown"] = shown(entry, text)
        return dict(ran=True, functions=found)
    except Exception as exc:  # A help for the author must never cost a run its result.
        return dict(ran=False, reason=type(exc).__name__)


def _number(text):
    n = int(text)
    return text if n < 10000 else f"{n} ({n:#x})"


def _items(value):
    """The elements of a list, an array or a vector, else None."""
    while isinstance(value, list) and value[0] in (".Vector.mk", ".Array.mk") and len(value) == 2:
        value = value[1]
    items = []
    while isinstance(value, list) and value[0] == ".List.cons" and len(value) == 3:
        items.append(value[1])
        value = value[2]
    return items if value == [".List.nil"] else None


def _parts(value):
    """The parts of a nested pair that ends in the unit."""
    parts = []
    while isinstance(value, list) and value[0] == ".Prod.mk":
        parts.append(value[1])
        value = value[2]
    return parts if parts and isinstance(value, list) and value[0].endswith(".unit") else None


def show(value, fields=()):
    """A value as a reader writes it. `fields` are the names of the fields of a struct or a record."""
    if isinstance(value, str):
        return _number(value)
    items = _items(value)
    if items is not None:
        texts = [show(x, fields) for x in items]
        if len(texts) <= SHOWN:
            return f"[{', '.join(texts)}]"
        common = max(sorted(set(texts)), key=texts.count)
        rest = [f"[{i}] = {x}" for i, x in enumerate(texts) if x != common]
        more = f" and {len(rest) - SHOWN} others" if len(rest) > SHOWN else ""
        return f"{len(texts)} values, " + (f"all {common}" if not rest else
                                           f"{common} except {', '.join(rest[:SHOWN])}{more}")
    parts = _parts(value)
    if parts is None:
        parts = value[1:]
        name = value[0].rsplit(".", 1)[1]
        if name == "inr" and len(parts) == 1:
            return f"the element with the number {show(parts[0])} of the first array"
        if name not in ("mk", "inl", "some") or not parts:
            return " ".join([name, *(show(x) for x in parts)])
    else:
        # A field with one element.
        parts = [xs[0] if (xs := _items(x)) is not None and len(xs) == 1 else x for x in parts]
    if len(parts) == 1 and not fields:
        return show(parts[0])
    texts = [show(x) for x in parts]
    if len(fields) == len(texts):
        texts = [f"{f} = {x}" for f, x in zip(fields, texts)]
    return f"({', '.join(texts)})"


def shown(entry, text):
    """The lines of the message: each input, then the two values."""
    code = _headers(text)
    name = entry["name"].rsplit(".", 1)[-1]
    header = re.search(rf"\bcertify\s+[\w.]*\b{re.escape(name)}\b(.*?)\bmodels\b", code, re.S)
    header = header[1] if header else ""
    arguments = [(m[1], m[2]) for m in re.finditer(r"\(\s*(\w+)\s*:\s*([^()@]+?)\s*@", header) if not m[2].startswith("woArray")]
    # Lean lost some names. Then the certify line has them in the same order.
    known = {x["name"] for x in entry["inputs"] if x["given"]}
    lost = [x for x in entry["inputs"] if not x["given"]]
    names = [a for a, _ in arguments if a not in known]
    names = names if len(names) == len(lost) else [f"input {i + 1}" for i in range(len(lost))]
    records = {m[1]: re.findall(r"(\w+)\s*:", m[2]) for m in wraps._RECORD.finditer(code)}
    if struct_spec.declared(text):
        structs = struct_spec._structs(struct_spec._LAYOUT.search(struct_spec.header_text(text))["structs"])
        records |= {s.name: [f.name for f in s.fields] for s in structs.values()}
    lines = []
    for x in entry["inputs"]:
        own = x["name"] if x["given"] else names.pop(0)
        kind = dict(arguments).get(own, "")
        fields = next((records[w] for w in re.findall(r"\w+", kind) if w in records), ())
        line = f"  {own} = {show(x['value'], fields)}"
        if x["low"] and int(x["value"]) >= 2 ** x["low"]:
            low = _number(str(int(x["value"]) % 2 ** x["low"]))
            line += f". This is the whole register. Your model gets its low {x['low']} bits: {low}"
        lines.append(line)
    return [*lines, f"  The program gives {show(entry['program'])}", f"  The model gives   {show(entry['model'])}"]


def message(result, goals=""):
    """The words for the author, or an empty text. With several functions `goals` names those that have an open goal."""
    texts = []
    functions = result.get("functions", ()) if result.get("ran") else ()
    for x in functions:
        if x.get("found") and x.get("shown"):
            texts.append(f"The program and the model of {x['name']} differ for this input:\n" + "\n".join(x["shown"]))
    if texts:
        texts.append("Lean computed both values. Check them by hand: the tool can't know which of the two is wrong, the program or the "
                     "model. The input meets the conditions that the certify line states. If your function is never called with "
                     'such an input, the tool can\'t know that either: see "If the function is right only for some inputs" in '
                     "docs/MATRIX.md.")
    tried = [x for x in functions if x.get("found") is False and x["tried"] and
             (len(functions) == 1 or f"In certify {x['name']}:" in goals)]
    for x in tried:
        texts.append(f"The tool tried {x['tried']} sample inputs for {x['name']} and found none on which the program and the "
                     "model differ. This does not show that they agree: they can still differ for another input.")
    return "\n".join(texts)
