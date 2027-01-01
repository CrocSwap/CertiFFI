# SPDX-License-Identifier: Apache-2.0
"""Trials for functions whose descriptions say which blocks they hand out and take back (`.dealing`, `.told` in the joint claim): right statements, and others that differ from one in ONE point and must be refused, each for its own reason. None is proved.
The theorems `Example.told_NAME` are tried in whole runs of `check`, for they need a certificate.

    python3 -B -m tools.open_door.tricks_told --elf FILE --forms FILE --moved FILE --dir DIR --lean "COMMAND {dir}"

The files are own examples, built from C. --elf, fixed addresses: `enlarge` calls grow two times, `reset` calls drop, then grow. --forms, fixed addresses: `last` ends with a jump to grow; `outer` calls `step`,
which ends with that jump; `wide` works with a vector register. --moved, loaded at any address: `moved` is as `enlarge`. DIR holds the files that `listing` has written for each of these functions, `step` too."""
import argparse
import json
import pathlib
import re
import sys

from . import check, joint, paths, shifted, tricks_common
from .tricks_joint import record

HEAD = """import CertiFFI.Card.Entry.CallSafety.JointHandedFrom
import OpenDoor.enlarge
import OpenDoor.reset
import OpenDoor.last
import OpenDoor.outer
import OpenDoor.step
import OpenDoor.wide
import OpenDoor.moved
noncomputable section
namespace OpenDoor.trials
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std
set_option autoImplicit false
abbrev box (use : Use) : Block := ⟨.reg 0, 24, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩, ⟨16, 8, 1, []⟩], use, false, false⟩
abbrev old : Place := .stored (.reg 0) 0
"""
USED, WHOLE = "⟨1, .stored (.reg 0) 0, .stored (.reg 0) 8 8, .read⟩", "⟨1, .stored (.reg 0) 0, .stored (.reg 0) 16 8, .read⟩"
GROW = {"blocks": "[box .update]", "arrays": f"[{USED}]", "library": "true", "inputs": "[⟨1, 0, 64, []⟩]", "answer": ".bits 0 0 32", "allowed": "fun _ _ => True"}
DROP = {"blocks": "[box .read]", "library": "true", "answer": ".void", "allowed": "fun _ _ => True"}
ONE = {"oneHeap": "true"}
# The functions that are tried: (which file, those that deal with blocks, compared functions that are called on the way)
TRIED = {"enlarge": ("elf", ["grow"], []), "reset": ("elf", ["drop", "grow"], []), "last": ("forms", ["grow"], []), "outer": ("forms", ["grow"], ["step"]), "wide": ("forms", ["grow"], []), "moved": ("moved", ["grow"], [])}


def cases(sites):
    """{(function, and perhaps a helper and the function of the C library for which the judge takes it): {trial: (its definitions, a pattern for the answer)}}. `sites`: {function: {helper: what joint.far has read}}."""
    def helper(name, x, says):
        ways = {k: "[" + ", ".join(map(hex, x[k])) + "]" for k in ("calls", "jumps", "inner") if x[k] or k == "calls"}
        fields = {"entry": f".at_ {x['start']:#x}", "room": "4096", **ways, "outside": ".system (.told [old] 16)", "says": f".dealing {name}_says_NAME [old]"}
        return f"def {name}_says_NAME : Described := {record(says)}\ndef {name}_NAME : Assumption := {record(fields)}"

    def stated(fn, grow={}, drop={}, header={}, handed=" (handed := handedFrom header_NAME [.computed { pointer := old, size := { each := some (1, .field ⟨.reg 0, 16, 8⟩) } }])"):
        """`grow`, `drop`: what is different in their descriptions; None takes a field away."""
        parts = {"drop": DROP | ONE | drop, "grow": GROW | ONE | grow} if fn == "reset" else {"grow": GROW | grow}
        text = [helper(n, sites[fn][n], {k: v for k, v in says.items() if v is not None}) for n, says in parts.items()]
        moved = TRIED[fn][0] == "moved"
        head = {"code": f"OpenDoor.{fn}.code" if moved else f"fun _ => OpenDoor.{fn}.code", "reaches": "fun _ => [" + ", ".join(f"OpenDoor.{x}.code" for x in TRIED[fn][2]) + "]", "blocks": "[box .update]", "arrays": f"[{WHOLE}]", "assumed": "[" + ", ".join(f"{n}_NAME" for n in parts) + "]", "free18": "true", "kept": "18", "answer": ".bits 0 0 32"} | header
        models = "(" + ", ".join([*("(fun _ _ _ _ => True)" for _ in parts), "()"]) + ")"
        return "\n".join(text) + (f"\ndef header_NAME : Header := {record(head)}\n"
                                  f"def NAME : Prop := CertifiedJoint header_NAME (Choice := Unit) {'.anywhere' if moved else '.fixed'} .back (fun _ => {models}) [] [] (fun _ _ => True) (fun _ _ => 4128) 4128 none (fun _ _ _ _ => True){handed}\n")

    deals = lambda n, k, align=16: rf"{n} at position {k} deals with blocks: takes [^;]*?, new ones at multiples of {align}"

    def swap(text, *pairs):
        """`text` with each old piece replaced where it stands first. A piece that isn't there would make a trial of nothing."""
        for a, b in pairs:
            assert a in text, a
            text = text.replace(a, b, 1)
        return text

    enlarge, twice_alone, reset, reset_alone = stated("enlarge"), stated("enlarge", handed=""), stated("reset"), stated("reset", handed="")
    system, model, plain = ".system (.told [old] 16)", "(fun _ _ _ _ => True)", "(fun _ _ _ => True)"
    nothing = ((system, ".system (.told [] 16)"), ("grow_says_NAME [old]", "grow_says_NAME []"))
    must = r"says what it does with blocks \(`\.dealing`\), so .* must be `\.system \(\.told may align\)`"
    first = sites["enlarge"]["grow"]["calls"][0]
    # In `reset`, drop stands first in the text: `swap` changes drop. For grow the text behind it is changed.
    second = lambda text, *pairs: text[:text.index("def grow_says")] + swap(text[text.index("def grow_says"):], *pairs)
    does = "(.gives (.reg 1) (.every 16))"

    def takers(drop={}, grow={}, **more):
        """`reset` with two functions that only take a block back: `.described` with `.system (.takes 0)`."""
        only = {"blocks": None, "arrays": None, "inputs": "[⟨0, 0, 64, []⟩]", "answer": ".void"}
        one = lambda name: ((system, ".system (.takes 0)"), (f".dealing {name}_says_NAME [old]", f".described {name}_says_NAME"), (model, plain))
        return second(swap(stated("reset", drop=only | drop, grow=only | grow, **more), *one("drop")), *one("grow"))

    def beside(numbers, drop={}):
        """`reset` in which drop deals with no blocks, grow does, and the list of calls names these positions."""
        return swap(stated("reset", drop={"oneHeap": None} | drop, grow={"oneHeap": None}, header={"listed": numbers}), (system, ".system .none"), (".dealing drop_says_NAME [old]", ".described drop_says_NAME"), (model, plain))

    free_listed = swap(stated("reset", header={"listed": "[0]"}), (system, ".system (.takes 0)"), (".dealing drop_says_NAME [old]", ".library .free"), (model, "()"))
    malloc_listed = swap(stated("reset", header={"listed": "[0]"}), (system, ".system (.gives (.reg 0))"), (".dealing drop_says_NAME [old]", ".library .malloc"), (model, "()"))
    last, outer, wide, moved = (stated(fn, header={"vectors": ".used", "arrays": f"[{WHOLE}, ⟨1, .reg 1, .fixed 16, .fill⟩]"} if fn == "wide" else {}) for fn in ("last", "outer", "wide", "moved"))
    two = sites["enlarge"]["grow"]["calls"]
    entries = swap(twice_alone, (f"calls := [{', '.join(map(hex, two))}]", f"calls := [{two[0]:#x}]"), ("\ndef header_NAME", f"\ndef other_NAME : Assumption := {{ grow_NAME with calls := [{two[1]:#x}] }}\ndef header_NAME"), ("assumed := [grow_NAME]", "assumed := [grow_NAME, other_NAME]"),
                   (f"({model}, ())", f"({model}, {model}, ())"))
    buffers = "[⟨⟨.reg 3, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩, .is (.reg 2), [], false, [⟨0, (8, 8), none⟩]⟩]"
    chain = "[⟨{ start := .reg 3, link := 8, back := 0 }, { place := .reg 3, size := 16, align := 8, parts := [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], use := .read, null := false, loose := false }⟩]"
    return {
        ("enlarge",): {
            "one": (enlarge, r"^accepted: .*" + deals("grow", 0)),
            "may_end": (stated("enlarge", grow={"mayEnd": "true"}), r"^accepted: (?=.*, may end the program \[grow\]).*" + deals("grow", 0)),
            "no_block_handed": (twice_alone, r"^accepted: .*" + deals("grow", 0)),
            "align_8": (swap(enlarge, (system, ".system (.told [old] 8)")), r"^accepted: .*" + deals("grow", 0, 8)),
            "takes_nothing": (swap(twice_alone, *nothing), r"^accepted: .*" + deals("grow", 0)),
            "handed_but_takes_nothing": (swap(enlarge, *nothing), r"hands over blocks, but no assumed function takes a block back"),
            "one_heap_alone": (stated("enlarge", grow=ONE), r"has a meaning only for a function that hands out or takes back blocks of memory, beside another one"),
            "told_but_described": (swap(twice_alone, (".dealing grow_says_NAME [old]", ".described grow_says_NAME"), (model, plain)), r"is `\.told`, so what grow does with blocks must stand in its description"),
            "dealing_but_none": (swap(twice_alone, (system, ".system .none")), must),
            "dealing_but_quiet": (swap(twice_alone, (system, ".quiet")), must),
            "dealing_but_takes": (swap(twice_alone, (system, ".system (.takes 0)")), must),
            "dealing_but_gives": (swap(twice_alone, (system, f".system {does}")), must),
            "other_places": (swap(twice_alone, (system, ".system (.told [.reg 0] 16)")), r"names other places for the blocks that grow may take back"),
            "align_3": (swap(enlarge, (system, ".system (.told [old] 3)")), r"each new block stands at a multiple of 3\. This claim knows only 1, 2, 4, 8 and 16"),
            "listed": (stated("enlarge", header={"listed": "[0]"}), r"grow deals with blocks of memory and is named in `listed` in .*: number 0\."),
            "two_entries": (entries, r"has two entries for grow\. That is supported only for a function that neither hands out nor takes back blocks"),
            "beside_buffers": (stated("enlarge", header={"structs": buffers}, handed=""), r"has buffers behind the fields \(`buffers`\), and the statement speaks of blocks of the heap, too\. Both together are not opened yet"),
            "beside_a_list": (stated("enlarge", header={"lists": chain}, handed=""), r"names a list, and grow deals with blocks of memory \(`\.dealing`\)\. This check doesn't support both together"),
            "another_call": (swap(enlarge, (f"calls := [{first:#x}", f"calls := [{first + 4:#x}")), r"gives grow the calls"),
        },
        ("last",): {
            "by_a_last_jump": (last, r"^accepted: .*" + deals("grow", 0)),
            "last_jump_as_a_call": (swap(last, ("calls := [], jumps := [", "calls := [")), r"gives grow the calls"),
            "last_jump_as_an_inner": (swap(last, ("jumps := [", "inner := [")), r"gives grow the (?:jumps|inner)"),
        },
        ("outer",): {
            "by_a_jump_of_a_helper": (outer, r"^accepted: .*" + deals("grow", 0)),
            "helpers_jump_as_the_last": (swap(outer, ("inner := [", "jumps := [")), r"gives grow the (?:jumps|inner)"),
            "helper_left_out": (stated("outer", header={"reaches": "fun _ => []"}), r"`reaches` in the header of \S+ leaves out OpenDoor\.step\.code"),
        },
        ("wide",): {"beside_vectors": (wide, r"^accepted: .*" + deals("grow", 0))},
        ("moved",): {
            "moved": (moved, r"^accepted: .*" + deals("grow", 0)),
            "moved_but_fixed": (swap(moved, (".anywhere .back", ".fixed .back")), r"must say `\.anywhere`: Linux may load this file at any address"),
        },
        ("reset",): {
            "two": (reset, r"^accepted: .*" + deals("drop", 0) + ".*" + deals("grow", 1)),
            "two_no_block_handed": (reset_alone, r"^accepted: .*" + deals("drop", 0) + ".*" + deals("grow", 1)),
            "different_aligns": (second(reset, (system, ".system (.told [old] 8)")), r"^accepted: .*" + deals("drop", 0) + ".*" + deals("grow", 1, 8)),
            "grow_silent": (stated("reset", grow={"oneHeap": None}), r"knows only one heap, .* The description of grow must say"),
            "drop_silent": (stated("reset", drop={"oneHeap": None}), r"knows only one heap, .* The description of drop must say"),
            "one_heap_beside": (swap(reset, (system, ".system .none"), (".dealing drop_says_NAME [old]", ".described drop_says_NAME"), (model, plain)), r"the description of drop in .* says `oneHeap := true`"),
            "listed_beside": (beside("[0]"), r"^accepted: .*not listed \[grow\].*" + deals("grow", 1)),
            "listed_may_end_beside": (beside("[0]", {"mayEnd": "true"}), r"^accepted: (?=.*, may end the program \[drop\]).*not listed \[grow\].*" + deals("grow", 1)),
            "listed_the_dealer": (beside("[1]"), r"grow deals with blocks of memory and is named in `listed` in .*: number 1\."),
            "listed_both": (beside("[0, 1]"), r"grow deals with blocks of memory and is named in `listed` in .*: number 1\."),
            "listed_one_of_two_dealers": (stated("reset", header={"listed": "[0]"}), r"drop deals with blocks of memory and is named in `listed` in .*: number 0\."),
            "listed_and_reads_dealt": (swap(beside("[0]"), (f"none {model}", "none (fun _ x _ _ => ∀ r ∈ x.replies, r.dealt.gone = [])")), r"reads which blocks a listed call has handed out or taken back \(`Reply\.dealt`\)"),
            "both_take": (takers(), r"^accepted: .*taken by \(some \(drop, 0\)\), and by \[\(grow, 0\)\]"),
            "both_take_drop_silent": (takers(drop={"oneHeap": None}), r"drop and grow both take blocks back\. .* The description of drop must say, too"),
            "both_take_grow_silent": (takers(grow={"oneHeap": None}), r"drop and grow both take blocks back\. .* The description of grow must say, too"),
            "both_take_silent": (takers(drop={"oneHeap": None}, grow={"oneHeap": None}), r"drop and grow both take blocks back.*Only one such function is supported"),
            "both_take_no_block": (takers(handed=""), r"drop takes back the block in x0, but \S+ hands over no block"),
            "both_take_one_is_none": (second(takers(), (".system (.takes 0)", ".system .none")), r"the description of drop in .* says `oneHeap := true`\. That has a meaning only"),
            "own_allocator_beside": (second(reset, (system, f".system {does}"), (".dealing grow_says_NAME [old]", f".library (.allocator {does} false)"), (f"{model}, ()", "(), ()")), r"drop is described with `\.dealing`, and grow with `\.allocator`"),
            "own_moves_beside": (second(reset, (system, ".system (.moves 0 (.reg 1) (.every 16))"), (".dealing grow_says_NAME [old]", ".library (.allocator (.moves 0 (.reg 1) (.every 16)) false)"), (f"{model}, ()", "(), ()")), r"drop is described with `\.dealing`, and grow with `\.allocator`"),
        },
        ("reset", "drop", "free"): {
            "free_and_a_taker": (swap(takers(), (".described drop_says_NAME", ".library .free"), (plain, "()")), r"^accepted: .*taken by \(some \(free, 0\)\), and by \[\(grow, 0\)\]"),
            "free_and_a_taker_silent": (swap(takers(grow={"oneHeap": None}), (".described drop_says_NAME", ".library .free"), (plain, "()")), r"free and grow both take blocks back.*Only one such function is supported"),
            "free_beside": (swap(reset, (system, ".system (.takes 0)"), (".dealing drop_says_NAME [old]", ".library .free"), (model, "()")), r"^accepted: .*" + deals("grow", 1)),
            "free_listed_beside": (free_listed, r"^accepted: .*not listed \[grow\].*" + deals("grow", 1)),
            "free_beside_silent": (swap(stated("reset", grow={"oneHeap": None}), (system, ".system (.takes 0)"), (".dealing drop_says_NAME [old]", ".library .free"), (model, "()")), r"knows only one heap, .* The description of grow must say"),
        },
        ("reset", "drop", "malloc"): {
            "malloc_listed_beside": (malloc_listed, r"^accepted: .*not listed \[grow\].*" + deals("grow", 1)),
            "malloc_listed_and_the_dealer": (swap(malloc_listed, ("listed := [0]", "listed := [0, 1]")), r"grow deals with blocks of memory and is named in `listed` in .*: number 1\."),
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("--elf", "--forms", "--moved", "--dir"):
        parser.add_argument(name, required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    opts = parser.parse_args()
    folder, codes, sites, registers = opts.dir.resolve(), {}, {}, {}
    for fn, (which, helpers, between) in TRIED.items():
        elf, outside = getattr(opts, which), {}
        order, *_ = paths.reached(elf, fn, between, [], outside=outside, described=helpers)
        assert [*order] == between, (fn, order)
        file = shifted.File(elf.read_bytes()) if which == "moved" else None
        if file:
            file.assumed = tuple(helpers)
        codes[fn] = {x: file.function(x, order, (), helpers, (), None, True) if file else check.function(elf.read_bytes(), x) for x in (fn, *order)}
        sites[fn], registers[fn] = {x["name"]: x for x in joint.far(codes[fn], outside, helpers)}, joint.registers(codes[fn])
    groups = cases(sites)
    tried = {name: x for group in groups.values() for name, x in group.items()}
    source = folder / "OpenDoor" / "trials.lean"
    source.write_text(HEAD + "\n".join(body.replace("NAME", "try_" + name) for name, (body, _) in tried.items()) + "\nend OpenDoor.trials\nend\n", encoding="utf-8")
    command = opts.lean.replace("{dir}", str(folder)).split()
    for part in (*(folder / "OpenDoor" / f"{x}.lean" for fn in codes for x in codes[fn]), source):
        status, said = check.run(command, folder, part, "-o", str(part.with_suffix(".olean")))
        if status:
            raise SystemExit(f"NOT TRIED: {part.name} does not compile:\n{said[:4000]}")
    answers = {}
    for (fn, *taken), group in groups.items():
        told = [x | ({"name": taken[1], "contract": taken[1]} if taken and x["name"] == taken[0] else {}) for x in sites[fn].values()]
        status, said = tricks_common.ask(command, folder, "--joint-forms", [*dict.fromkeys(f"OpenDoor.{x}" for one in codes.values() for x in one), "OpenDoor.trials"], f"OpenDoor.{fn}.code", ",".join(f"OpenDoor.{x}.code" for x in TRIED[fn][2]),
                                 joint.facts(None, False, {}, told, TRIED[fn][0] == "moved", registers[fn], codes=codes[fn]), *(f"OpenDoor.trials.try_{name}" for name in group))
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
