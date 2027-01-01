# SPDX-License-Identifier: Apache-2.0
"""Trials for memory that a called function lends (`lends` in an entry of `assumed`, `Reply.lent` in the model): right statements, and others that differ from one in ONE point and must be refused, each for its own reason. None is proved.
The theorems `Example.lent_NAME` are tried in whole runs of `check`, for they need a certificate.

    python3 -B -m tools.open_door.tricks_lent --elf FILE --dir DIR --lean "COMMAND {dir}"

The file is our own example, built from C, with fixed addresses: `size_of` and `length_of` call find once, `sum` two times; `copy_size` calls find, then make. DIR holds the files that `listing` has written for each of these functions."""
import argparse
import json
import pathlib
import re
import sys

from . import check, joint, paths, tricks_common
from .tricks_joint import record

TRIED = {"size_of": ["find"], "sum": ["find"], "copy_size": ["find", "make"]}
HEAD = """import CertiFFI.Card.Entry.CallSafety.JointHandedFrom
""" + "".join(f"import OpenDoor.{fn}\n" for fn in TRIED) + """noncomputable section
namespace OpenDoor.trials
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std
set_option autoImplicit false
abbrev box : Block := ⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩
"""
FIND = {"blocks": "[box]", "inputs": "[⟨1, 0, 64, []⟩]", "answer": ".bits 0 0 64", "allowed": "fun _ _ => True"}
MAKE = {"library": "true", "inputs": "[⟨0, 0, 64, []⟩]", "answer": ".bits 0 0 64", "allowed": "fun _ _ => True"}
ITEM = "{ at_ := .result, size := 24, align := 8 }"
READS = "(fun c _ _ => ∀ r ∈ c.replies, r.x0 ≠ 0 → ∃ n, r.lent header_NAME 0 16 4 = some n)"


def cases(sites):
    """{function: {trial: (its definitions, a pattern for the answer)}}. `sites`: {function: {helper: what joint.far has read}}."""
    def stated(fn, lends=f"[{ITEM}]", find={}, header={}, entry={}, value=READS, before=""):
        """`find`: what is different in its description; None takes a field away. `entry`: the same for its entry in `assumed`."""
        text = []
        for name in TRIED[fn]:
            x = sites[fn][name]
            ways = {k: "[" + ", ".join(map(hex, x[k])) + "]" for k in ("calls", "jumps", "inner") if x[k] or k == "calls"}
            says = {k: v for k, v in ((FIND | find) if name == "find" else MAKE).items() if v is not None}
            more = {"says": f".described {name}_says_NAME", "lends": lends} | entry if name == "find" else {"outside": ".system (.told [] 16)", "says": f".dealing {name}_says_NAME []"}
            at = f".at_ {x['start']:#x}"
            text += [f"def {name}_says_NAME : Described := {record(says)}", f"def {name}_NAME : Assumption := {record({'entry': at, 'room': '0', **ways} | more)}"]
        head = {"code": f"fun _ => OpenDoor.{fn}.code", "blocks": "[box]", "inputs": "[⟨1, 0, 64, []⟩]", "assumed": "[" + ", ".join(f"{n}_NAME" for n in TRIED[fn]) + "]", "listed": "[0]", "free18": "true", "kept": "18", "answer": ".bits 0 0 64" if fn == "copy_size" else ".bits 0 0 32"}
        models = "(" + ", ".join([*("(fun _ _ _ _ => True)" if n == "make" else "(fun _ _ _ => True)" for n in TRIED[fn]), "()"]) + ")"
        stack = 32 if fn != "size_of" else 16
        return "\n".join(text) + (f"\ndef header_NAME : Header := {record({k: v for k, v in (head | header).items() if v is not None})}\n{before}"
                                  f"def NAME : Prop := CertifiedJoint header_NAME (Choice := Unit) .fixed .back (fun _ => {models}) [] [] (fun _ _ => True) (fun _ _ => {stack}) {stack} none (fun _ => {value[1:-1]})\n")

    lends = lambda *pieces: r"find at position 0 lends \[" + ", ".join(rf"\({re.escape(place)}, \({size}, {align}\)\)" for place, size, align in pieces) + r"\]"
    yes = r"^accepted: .*"
    form, left = r"reads lent memory \(`Reply\.lent`\) in a form that this check doesn't support", r"reads what a listed call has left in memory"
    value = lambda text: f"(fun c _ _ => ∀ r ∈ c.replies, {text})"
    calls = sites["sum"]["find"]["calls"]
    two_entries = stated("sum", header={"assumed": "[find_NAME, other_NAME]", "listed": "[0, 1]"}, entry={"calls": f"[{calls[0]:#x}]"})
    i = two_entries.index("\ndef header_NAME")
    two_entries = (two_entries[:i] + f"\ndef other_NAME : Assumption := {{ find_NAME with calls := [{calls[1]:#x}], lends := [] }}" + two_entries[i:]).replace("((fun _ _ _ => True), ())", "((fun _ _ _ => True), (fun _ _ _ => True), ())")
    return {
        "size_of": {
            "one": (stated("size_of"), yes + lends(("the address in x0", 24, 8))),
            "behind_x0": (stated("size_of", "[{ at_ := .result 8, size := 24, align := 8 }]"), yes + lends(("the address in x0 plus 8", 24, 8))),
            "before_x0": (stated("size_of", "[{ at_ := .result 0 16, size := 40, align := 8 }]"), yes + lends(("the address in x0 minus 16", 40, 8))),
            "both_ways": (stated("size_of", "[{ at_ := .result 8 16, size := 40, align := 8 }]"), yes + lends(("the address in x0 plus 8 minus 16", 40, 8))),
            "behind_a_pointer": (stated("size_of", f"[{ITEM}, {{ at_ := .behind 0 8, size := 16, align := 8 }}]"), yes + lends(("the address in x0", 24, 8), ("the address that stands in the 8 bytes at byte 8 of piece 0", 16, 8))),
            "no_align": (stated("size_of", "[{ at_ := .result, size := 24 }]"), yes + lends(("the address in x0", 24, 1))),
            "reads_nothing": (stated("size_of", value="(fun _ _ _ => True)"), yes + lends(("the address in x0", 24, 8))),
            "with_system_calls": (stated("size_of", entry={"outside": ".system .none"}, find={"library": "true"}), yes + lends(("the address in x0", 24, 8))),
            "through_a_definition": (stated("size_of", value="(fun c _ _ => item_NAME c)", before="def item_NAME (c : header_NAME.Seen) : Prop := ∀ r ∈ c.replies, ∃ n, r.lent header_NAME 0 16 4 = some n\n"), yes + lends(("the address in x0", 24, 8))),
            "lends_nothing": (stated("size_of", "[]"), r"reads memory that a call has lent \(`Reply\.lent`\), and no function in `assumed` lends any"),
            "another_header": (stated("size_of", value=value("∃ n, r.lent other_NAME 0 16 4 = some n"), before="def other_NAME : Header := { header_NAME with blocks := [], assumed := [{ find_NAME with says := .described { find_says_NAME with blocks := [], allowed := fun _ _ => True } }] }\n"), form),
            "a_header_as_argument": (stated("size_of", value="(fun c _ _ => item_NAME header_NAME c.replies)", before="def item_NAME (H : Header) (c : List Reply) : Prop := ∀ r ∈ c, ∃ n, r.lent H 0 16 4 = some n\n"), form),
            "without_arguments": (stated("size_of", value=value("∃ f : Reply → Header → (j o n : Nat) → Option (BitVec (n * 8)), f = Reply.lent ∧ f r header_NAME 0 16 4 = none")), form),
            "reads_left": (stated("size_of", value=value("r.left.length = 2")), left),
            "reads_a_word": (stated("size_of", value=value("∃ n, r.word 1 16 4 = some n")), left),
            "reads_lent_and_left": (stated("size_of", value=value("∃ n, r.lent header_NAME 0 16 4 = some n ∧ r.word 1 16 4 = some n")), left),
            "by_a_contract": (stated("size_of", entry={"says": ".library .strlen"}, value="(fun _ _ _ => True)").replace("(fun _ => ((fun _ _ _ => True), ()))", "(fun _ => ((), ()))"), r"gives find a contract of the library|lends memory \(`lends`\)\. Only a function at a known address"),
            "not_listed": (stated("size_of", header={"listed": None}, value="(fun _ _ _ => True)"), r"find lends memory \(`lends`\), and `listed` in .* does not name it: number 0"),
        },
        "sum": {
            "two_calls": (stated("sum"), yes + lends(("the address in x0", 24, 8))),
            "two_entries": (two_entries, r"has two entries for find, and one of them lends memory \(`lends`\)"),
        },
        "copy_size": {
            "beside_an_allocator": (stated("copy_size"), yes + r"make at position 1 deals with blocks: takes \[\], new ones at multiples of 16.*" + lends(("the address in x0", 24, 8))),
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("--elf", "--dir"):
        parser.add_argument(name, required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    opts = parser.parse_args()
    folder, codes, sites, registers = opts.dir.resolve(), {}, {}, {}
    for fn, helpers in TRIED.items():
        outside = {}
        order, *_ = paths.reached(opts.elf, fn, [], [], outside=outside, described=helpers)
        assert not [*order], (fn, order)
        codes[fn] = {fn: check.function(opts.elf.read_bytes(), fn)}
        sites[fn], registers[fn] = {x["name"]: x for x in joint.far(codes[fn], outside, helpers)}, joint.registers(codes[fn])
    groups = cases(sites)
    tried = {name: x for group in groups.values() for name, x in group.items()}
    source = folder / "OpenDoor" / "trials.lean"
    source.write_text(HEAD + "\n".join(body.replace("NAME", "try_" + name) for name, (body, _) in tried.items()) + "\nend OpenDoor.trials\nend\n", encoding="utf-8")
    command = opts.lean.replace("{dir}", str(folder)).split()
    for part in (*(folder / "OpenDoor" / f"{fn}.lean" for fn in codes), source):
        status, said = check.run(command, folder, part, "-o", str(part.with_suffix(".olean")))
        if status:
            raise SystemExit(f"NOT TRIED: {part.name} does not compile:\n{said[:4000]}")
    answers = {}
    for fn, group in groups.items():
        status, said = tricks_common.ask(command, folder, "--joint-forms", [*(f"OpenDoor.{x}" for x in codes), "OpenDoor.trials"], f"OpenDoor.{fn}.code", "",
                                         joint.facts(None, False, {}, [*sites[fn].values()], False, registers[fn], codes=codes[fn]), *(f"OpenDoor.trials.try_{name}" for name in group))
        try:
            answers |= {x["name"].rsplit(".", 1)[1].removeprefix("try_"): " ".join(x["said"].split()) for x in json.loads(said.strip().splitlines()[-1])}
        except (ValueError, TypeError, IndexError):
            raise SystemExit(f"NOT TRIED: the judging program broke off at {fn}:\n" + said[-3000:])
    bad = 0
    for name, (body, wanted) in tried.items():
        got = answers.get(name, "no answer")
        right = bool(re.search(wanted if wanted.startswith("^") else "^refused: .*(?:" + wanted + ")", got))
        bad += not right
        print(f"{'ok' if right else 'BAD'} {name}: {got[:420]}")
    print(f"END: {len(tried)} trials, " + ("all as expected" if not bad else f"{bad} BAD"))
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
