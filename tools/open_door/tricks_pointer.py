# SPDX-License-Identifier: Apache-2.0
"""Trials for functions behind pointers in the joint claim: right statements, and others that differ from one in ONE point and must be refused, each for its own reason. None is proved: `check` looks at the form first.

    python3 -B -m tools.open_door.tricks_pointer --elf FILE --dir DIR --lean "COMMAND {dir}" [--module MODULE]

FILE is the own example: `visit(ops, x)` calls ops->first (blr), then `helper`, which ends with a jump to ops->second (br), and ends itself with a jump to ops->third (br).
DIR holds the files that `listing` has written for both. All statements stand in one file, so Lean starts twice."""
import argparse
import json
import pathlib
import re
import sys

from . import check, joint, paths, shifted
from .tricks_common import ask
from .tricks_joint import record

HEAD = """import {module}
import OpenDoor.visit
import OpenDoor.helper
noncomputable section
namespace OpenDoor.trials
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std
set_option autoImplicit false
def ops : Block := ⟨.reg 0, 32, 8, [⟨8, 8, 1, []⟩, ⟨16, 8, 1, []⟩, ⟨24, 8, 1, []⟩], .read, false, false⟩
def cell : Block := ⟨.reg 0, 8, 8, [⟨0, 8, 1, []⟩], .update, false, false⟩
"""
FIELDS = {"first": 8, "second": 16, "third": 24}
KIND = {"first": "calls", "second": "inner", "third": "jumps"}
HOOKS = 0x9000


def cases(sites):
    """{name: (its definitions, a pattern for the answer)}. `sites`: the place of each of the three."""
    def stated(said={}, choice="Unit", models="fun _ => (any, any, any, ())", order=("first", "second", "third"), told={}, header={}):
        text = []
        for n in FIELDS:
            what = {"inputs": "[⟨0, 0, 64, []⟩]", "answer": ".bits 0 0 64", "allowed": "fun _ _ => True"} | told.get(n, {})
            entry = {"entry": f".behind (.stored (.reg 0) {FIELDS[n]})", "room": "64", "calls": "[]", KIND[n]: f"[{sites[n]:#x}]", "says": f".described says_{n}_NAME"} | said.get(n, {})
            text += [f"def says_{n}_NAME : Described := {record(what)}", f"def {n}_NAME : Assumption := {record(entry)}"]
        head = {"code": "OpenDoor.visit.code", "reaches": "fun base => [OpenDoor.helper.code base]", "blocks": "[ops]", "inputs": "[⟨1, 0, 64, []⟩]", "free18": "true", "kept": "18", "answer": ".bits 0 0 64",
                "assumed": "[" + ", ".join(f"{n}_NAME" for n in order) + "]"} | header
        models = models.replace("any", "(fun _ _ _ => True)")
        return "\n".join(text) + (f"\ndef header_NAME : Header := {record(head)}\ndef NAME : Prop := CertifiedJoint header_NAME (Choice := {choice}) .anywhere .back ({models}) [] [] "
                                  "(fun _ _ => True) (fun _ _ => 112) 112 none (fun _ _ _ _ => True)\n")

    one, two, three = (f"{sites[n]:#x}" for n in FIELDS)
    who = r"the function whose address stands at \[x0 \+ 8\]"
    others = r"the function whose address stands at \[x0 \+ 16\], the function whose address stands at \[x0 \+ 24\]"
    closed = lambda n: rf"`{n}` in the description of {who} in .* is not opened yet"
    return {
        "right": (stated(), r"^accepted: .*pointers \[\(" + who + r", 64, false, \[\d+\], \[\], \[\]\), .*any choice false$"),
        # `check` prints its line about x30 from exactly this: the last list is not empty (`last_jump_lines` in joint.py, `Header.endsByJump` in the library).
        "last_jump_is_told": (stated(order=("third",), models="fun _ => (any, ())"), r"^accepted: .*pointers \[\(the function whose address stands at \[x0 \+ 24\], 64, false, \[\], \[\], \[" + str(sites["third"]) + r"\]\)\], "),
        "library_may_change": (stated(told={"first": {"library": "true"}}), r"^accepted: .*pointers \[\(" + who + r", 64, true, "),
        "any_choice": (stated(choice="Bool"), r"^accepted: .*any choice true of Bool, the same for all of them \[" + who + ", " + others + r"\]$"),
        # The type of the models, as `check` prints it, and the functions whose model does not use it.
        "any_choice_used": (stated(choice="BitVec 64", models="fun c => ((fun _ _ out => out.result = c), any, any, ())"), r"^accepted: .*any choice true of BitVec 64, the same for all of them \[" + others + r"\]$"),
        "any_choice_with_a_condition": ("abbrev Even_NAME := { v : BitVec 64 // v &&& 1#64 = 0#64 }\n" + stated(choice="Even_NAME", models="fun c => ((fun _ _ out => out.result = c.1), any, any, ())"), r"^accepted: .*any choice true of \S*Even_\S+, that is \{ v : BitVec 64 \/\/ v &&& 1#64 = 0#64 \}, the same for all of them \[" + others + r"\]$"),
        "any_choice_narrowed_by_the_model": ("def odd_NAME (v : BitVec 64) : BitVec 64 := v ||| 1#64\n" + stated(choice="BitVec 64", models="fun c => ((fun _ _ out => out.result = odd_NAME c), any, any, ())"), r"^accepted: .*any choice true of BitVec 64, the same for all of them \[" + others + r"\]$"),
        "any_choice_hidden_and_not_used": ("def none_NAME (_ : BitVec 64) : BitVec 64 := 0#64\n" + stated(choice="BitVec 64", models="fun c => ((fun _ _ out => out.result = none_NAME c), any, any, ())"), r"^accepted: .*any choice true of BitVec 64, the same for all of them \[" + who + ", " + others + r"\]$"),
        "another_order": (stated(order=("third", "first", "second")), r"^accepted: "),
        "one_not_named": (stated(order=("first", "second"), models="fun _ => (any, any, ())"), r"^accepted: (?!.*\[x0 \+ 24\])"),       # The proof must then show where that jump leads, and x30 is as before.
        "listed": (stated(header={"listed": "[1]"}), r"^accepted: .*not listed \[" + who + r", the function whose address stands at \[x0 \+ 24\]\]"),
        "in_a_register": (stated(said={"first": {"entry": ".behind (.reg 2)"}}), r"^accepted: .*the function whose address stands in x2, "),
        "place_not_there": (stated(said={"first": {"calls": f"[{sites['first'] + 4:#x}]"}}), r"the compared code has not a call \(`blr`\) to an address in a register"),
        "call_as_a_jump": (stated(said={"first": {"calls": "[]", "jumps": f"[{one}]"}}), r"the compared code has not a last jump \(`br`\) of the function itself"),
        "jump_as_a_call": (stated(said={"third": {"calls": f"[{three}]", "jumps": "[]"}}), r"the compared code has not a call \(`blr`\)"),
        "inner_as_the_last": (stated(said={"second": {"inner": "[]", "jumps": f"[{two}]"}}), r"the compared code has not a last jump \(`br`\) of the function itself"),
        "last_as_an_inner": (stated(said={"third": {"jumps": "[]", "inner": f"[{three}]"}}), r"the compared code has not a jump \(`br`\) in a function that is called on the way"),
        "a_plain_call": (stated(said={"first": {"calls": f"[{one}, {sites['helper']:#x}]"}}), r"the compared code has not a call \(`blr`\)"),
        "same_pointer_twice": (stated(said={"second": {"entry": ".behind (.stored (.reg 0) 8)"}}), r"has two entries for " + who),
        "contract_of_the_library": (stated(said={"first": {"says": ".library .strlen"}}, models="fun _ => ((), any, any, ())"), r"Nobody knows which function stands there"),
        "known_place": (stated(said={"first": {"entry": f".at_ {sites['at_helper']:#x}"}}), r"No function given with --library"),
        "below_the_stack": (stated(said={"first": {"entry": ".behind (.belowSP 8)"}}), r"stands neither in a register nor in memory"),
        "keeps_a_register": (stated(said={"first": {"keeps": "[9]"}}), r"`keeps` in the entry of " + who),
        "system_calls": (stated(said={"first": {"outside": ".system .none"}}, told={"first": {"library": "true"}}), r"^accepted: .*system calls \[" + who + r"\]$"),
        "may_end": (stated(said={"first": {"outside": ".system .none"}}, told={"first": {"library": "true", "mayEnd": "true"}}), r"^accepted: .*, may end the program \[" + who + r"\]"),
        "may_end_quiet": (stated(told={"first": {"library": "true", "mayEnd": "true"}}), r"the description of " + who + r" in .* says `mayEnd`, and .* is `\.quiet`"),
        "system_calls_not_the_library": (stated(said={"first": {"outside": ".system .none"}}, told={"first": {"library": "false"}}), r"the description of " + who + r" in .* must say `library := true`"),
        "system_calls_and_blocks": (stated(said={"first": {"outside": ".system (.takes 0)"}}, told={"first": {"library": "true"}}), who + r" takes back the block in x0, but \S+ hands over no block"),
        "tells_errno": (stated(told={"first": {"library": "true", "errno": "true"}}, header={"errno": "true"}), r"^accepted: .*, errno \[\(" + who + r", told\), \(.*, same\), \(.*, same\)\]$"),
        "tells_errno_not_in_the_header": (stated(told={"first": {"library": "true", "errno": "true"}}), r"the description of " + who + r" in .* tells the value of `errno`, so the header must say `errno := true`, too"),
        "changes_a_block": (stated(told={"first": {"blocks": "[cell]", "inputs": "[]"}}), r"^accepted: "),
        "reads_an_array": (stated(told={"first": {"arrays": "[⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩]", "inputs": "[]"}}), r"^accepted: .*reads \[elements of 1 byte at x0, up to the first one that is 0, this one included\], double false\)"),
        "changes_an_array": (stated(told={"first": {"arrays": "[⟨1, .reg 0, .fixed 4, .update⟩]", "inputs": "[]"}}), r"^accepted: .*reads \[\], changes \[elements of 1 byte at x0, [^\]]+\], double false\)"),
        "changes_a_text": (stated(told={"first": {"arrays": "[⟨1, .reg 0, .upTo [(0, 0)] none, .update⟩]", "inputs": "[]"}}), r"`\.upTo` in the length of an array that the function may change"),
        "floating_point": (stated(told={"first": {"fpcr": "true"}}), closed("fpcr")),
        "float_argument": (stated(told={"first": {"floats": "[64]"}}), closed("floats")),
        "float_result": (stated(told={"first": {"float": "some 64"}}), r"^accepted: .*reads \[\], double true\)"),
        "float_result_32": (stated(told={"first": {"float": "some 32"}}), r"`float` in the description of .* is not opened yet for this size"),
        "exit": (stated(header={"exits": "[⟨0x6c0, .void⟩]"}), r"`exits` in the header of \S+ has 1 exits, and 0 are given with --exit"),
        # The library asks nothing about `entry` for such a description. Only the judge refuses it.
        "deals_with_blocks": (stated(said={"first": {"outside": ".system (.told [.reg 0] 16)", "says": ".dealing says_first_NAME [.reg 0]"}}, told={"first": {"library": "true"}}, models="fun _ => ((fun _ _ _ _ => True), any, any, ())"),
                              r"gives " + who + r" a description that deals with blocks \(`\.dealing`\)"),
    }


def behind_variables(sites):
    """The same for functions whose address stands in a variable of the program: `hooks`, three pointers that `visit` really has elsewhere. Only the form is asked, so that doesn't matter."""
    def stated(said={}, order=("first", "second", "third"), models="fun _ => ((), (), any, ())", written="false", header={}):
        text = [f"def hooks_NAME : Variable := ⟨\"hooks\", {HOOKS:#x}, 24, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩, ⟨16, 8, 1, []⟩], {written}⟩",
                "def says_NAME : Described := " + record({"inputs": "[⟨0, 0, 64, []⟩]", "answer": ".bits 0 0 64", "allowed": "fun _ _ => True", "library": "true"})]
        usual = {"first": {"entry": f".behindVar {HOOKS:#x}", "outside": ".system (.gives (.reg 0))", "says": ".library .malloc"}, "second": {"entry": f".behindVar {HOOKS + 8:#x}", "outside": ".system (.takes 0)", "says": ".library .free"},
                 "third": {"entry": ".behind (.stored (.reg 0) 24)", "says": ".described says_NAME"}}
        for n in FIELDS:
            text += [f"def {n}_NAME : Assumption := " + record({"room": "64", "calls": "[]", KIND[n]: f"[{sites[n]:#x}]"} | usual[n] | said.get(n, {}))]
        head = {"code": "OpenDoor.visit.code", "reaches": "fun base => [OpenDoor.helper.code base]", "blocks": "[ops]", "vars": "[hooks_NAME]", "inputs": "[⟨1, 0, 64, []⟩]", "free18": "true", "kept": "18", "answer": ".bits 0 0 64",
                "assumed": "[" + ", ".join(f"{n}_NAME" for n in order) + "]"} | header
        return "\n".join(text) + (f"\ndef header_NAME : Header := {record(head)}\ndef NAME : Prop := CertifiedJoint header_NAME (Choice := Unit) .anywhere .back ({models.replace('any', '(fun _ _ _ => True)')}) [] [] "
                                  "(fun _ _ => True) (fun _ _ => 112) 112 none (fun _ _ _ _ => True)\n")

    one, two = "the function whose address stands in the variable hooks", "the function whose address stands at byte 8 of the variable hooks"
    only = r"Behind a variable this check supports only a description of your own \(`\.described`\) and the contracts `\.malloc`, `\.calloc` and `\.free` of the library"
    own = {"outside": ".system (.gives (.reg 0) (.every 16))", "says": ".library (.allocator (.gives (.reg 0) (.every 16)) false)"}
    described = {"first": {"outside": ".quiet", "says": ".described says_NAME"}}
    usual_malloc = {"outside": ".system (.gives (.reg 0))", "says": ".library .malloc"}
    # `void drop(void *p) { do_free(p); }` ends with a jump to the function: the usual case for free.
    last = {"second": {"entry": ".behind (.stored (.reg 0) 16)", "outside": ".quiet", "says": ".described says_NAME"}, "third": {"entry": f".behindVar {HOOKS + 8:#x}", "outside": ".system (.takes 0)", "says": ".library .free"}}
    return {
        "right": (stated(), rf"^accepted: .*contracts \[\({one}, malloc\), \({two}, free\)\]"),
        "calloc": (stated({"first": {"outside": ".system (.gives (.times 0 1))", "says": ".library .calloc"}}), rf"^accepted: .*contracts \[\({one}, calloc\), "),
        "malloc_twice": (stated({"second": {"outside": ".system (.gives (.reg 0))", "says": ".library .malloc"}}), rf"^accepted: .*contracts \[\({one}, malloc\), \({two}, malloc\)\]"),
        "listed": (stated(header={"listed": "[0]"}), rf"^accepted: .*not listed \[{two}, "),
        "free_as_the_last": (stated(last, models="fun _ => ((), any, (), ())"), rf"^accepted: .*contracts \[\({one}, malloc\), \({two}, free\)\]"),
        "free_as_the_last_called": (stated(last | {"third": last["third"] | {"calls": f"[{sites['third']:#x}]", "jumps": "[]"}}, models="fun _ => ((), any, (), ())"), rf"gives {two} the calls .* the compared code has not a call \(`blr`\)"),
        "another_contract": (stated({"first": {"outside": ".quiet", "says": ".library .strlen"}}), rf"gives {one} another contract of the library\. {only}"),
        "realloc": (stated({"first": {"outside": ".system (.moves 0 (.reg 1))", "says": ".library .realloc"}}), rf"gives {one} another contract of the library\. {only}"),
        "described": (stated(described | {"second": usual_malloc}, models="fun _ => (any, (), any, ())"), rf"^accepted: .*contracts \[\({two}, malloc\)\], described behind a variable \[\({one}, hooks\)\]"),
        "both_described": (stated(described | {"second": described["first"]}, models="fun _ => (any, any, any, ())"), rf"^accepted: (?!.*contracts).*described behind a variable \[\({one}, hooks\), \({two}, hooks\)\]"),
        "described_with_system_calls": (stated({"first": described["first"] | {"outside": ".system .none"}, "second": usual_malloc}, models="fun _ => (any, (), any, ())"), rf"^accepted: .*system calls \[{one}, {two}\].*described behind a variable \[\({one}, hooks\)\]"),
        "described_and_no_variable_there": (stated(described | {"first": described["first"] | {"entry": f".behindVar {HOOKS + 24:#x}"}}, models="fun _ => (any, (), any, ())"), r"None of the variables given with --variable is there"),
        "described_and_the_variable_may_change": (stated(described, models="fun _ => (any, (), any, ())", written="true"), rf"says that the function may change hooks, and .* names {one}"),
        "described_and_the_place_is_not_there": (stated({"first": described["first"] | {"calls": f"[{sites['first'] + 4:#x}]"}}, models="fun _ => (any, (), any, ())"), rf"gives {one} the calls .* the compared code has not a call \(`blr`\)"),
        "described_twice": (stated(described | {"second": described["first"] | {"entry": f".behindVar {HOOKS:#x}"}}, models="fun _ => (any, any, any, ())"), rf"has two entries for {one}"),
        "described_beside_its_contract": (stated(described | {"second": usual_malloc | {"entry": f".behindVar {HOOKS:#x}"}}, models="fun _ => (any, (), any, ())"), rf"has two entries for {one}"),
        "described_keeps_a_register": (stated({"first": described["first"] | {"keeps": "[9]"}}, models="fun _ => (any, (), any, ())"), rf"`keeps` in the entry of {one}"),
        "described_free_behind_a_variable": (stated({"second": described["first"] | {"outside": ".system (.takes 0)"}}, models="fun _ => ((), any, any, ())"), rf"{one} hands out blocks and {two} takes some back"),
        "own_allocator": (stated({"first": own}), rf"says that {one} is an allocator of the program's own\. {only}"),
        "own_allocator_beside": (stated({"third": own}, models="fun _ => ((), (), (), ())"), rf"is an allocator of the program's own, and {one} belongs to the C library"),
        "described_free": (stated({"second": {"entry": ".behind (.stored (.reg 0) 16)", "says": ".described says_NAME"}}, models="fun _ => ((), any, any, ())"), rf"{one} hands out blocks and the function whose address stands at \[x0 \+ 16\] takes some back"),
        "no_variable_there": (stated({"first": {"entry": f".behindVar {HOOKS + 24:#x}"}}), r"None of the variables given with --variable is there"),
        "variable_may_change": (stated(written="true"), rf"says that the function may change hooks, and .* names {one}"),
        "quiet": (stated({"first": {"outside": ".quiet"}}), rf"`outside` of {one} in .* must be `\.system \(\.gives \(\.reg 0\)\)`"),
        "free_another_argument": (stated({"second": {"outside": ".system (.takes 1)"}}), rf"`outside` of {two} in .* must be `\.system \(\.takes 0\)`"),
        "same_place_twice": (stated({"second": {"entry": f".behindVar {HOOKS:#x}"}}), rf"has two entries for {one}"),
        "place_not_there": (stated({"first": {"calls": f"[{sites['first'] + 4:#x}]"}}), rf"gives {one} the calls .* the compared code has not a call \(`blr`\)"),
        "keeps_a_register": (stated({"first": {"keeps": "[9]"}}), rf"`keeps` in the entry of {one}"),
        "exits": (stated(header={"exits": "[⟨0x6c0, .void⟩]"}), r"`exits` in the header of \S+ has 1 exits, and 0 are given with --exit"),
        "exit_and_malloc": (stated(header={"exits": "[⟨0x6c0, .void⟩]", "listed": "[0]"}), rf"{one} hands out new blocks, {one} belongs to the C library, and the header names exits\. In a program that can be loaded at any address"),
        "deals_with_blocks": (stated({"second": {"outside": ".system (.told [.reg 0] 16)", "says": ".dealing says_NAME [.reg 0]"}}, models="fun _ => ((), (fun _ _ _ _ => True), any, ())"), rf"gives {two} a description that deals with blocks \(`\.dealing`\)\. {only}"),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("--elf", "--dir"):
        parser.add_argument(name, required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--module", default="CertiFFI.Card.Entry.CallSafety.JointClaim")
    opts = parser.parse_args()
    folder, data = opts.dir.resolve(), opts.elf.read_bytes()
    order, _, _ = paths.reached(opts.elf, "visit", ["helper"], [])
    file = shifted.File(data)
    codes = {fn: file.function(fn, order, (), (), (), None, True) for fn in ("visit", *order)}
    found = joint.registers(codes)
    start, words = codes["visit"]
    sites = {"first": found["calls"][0], "second": found["inner"][0], "third": found["jumps"][0], "helper": next(start + 4 * i for i, w in enumerate(words) if w >> 26 == 0b100101), "at_helper": codes["helper"][0]}
    tried = cases(sites)
    more = {f"variable_{name}": x for name, x in behind_variables(sites).items()} if "assumed.behindVar" in joint.opened() else {}
    source = folder / "OpenDoor" / "trials.lean"
    source.write_text(HEAD.format(module=opts.module) + "\n".join(body.replace("NAME", name) for name, (body, _) in (tried | more).items()) + "\nend OpenDoor.trials\nend\n", encoding="utf-8")
    command = opts.lean.replace("{dir}", str(folder)).split()
    for part in [*(folder / "OpenDoor" / f"{fn}.lean" for fn in codes), source]:
        status, said = check.run(command, folder, part, "-o", str(part.with_suffix(".olean")))
        if status:
            raise SystemExit(f"NOT TRIED: {part.name} does not compile:\n{said[:4000]}")
    answers = {}
    # The judge is told of an exit only for the trial that needs one.
    leaves = {name: x for name, x in more.items() if name == "variable_exit_and_malloc"}
    hooks = (f"variable:hooks:{HOOKS}:24:rw",)
    for group, variables, exits in ((tried, (), ()), ({name: x for name, x in more.items() if name not in leaves}, hooks, ()), (leaves, hooks, [{"name": "quit", "start": 0x6c0, "trap": False}])):
        if not group:
            continue
        status, said = ask(command, folder, "--joint-forms", ["OpenDoor.visit", "OpenDoor.helper", "OpenDoor.trials"], "OpenDoor.visit.code", "OpenDoor.helper.code",
                                 joint.facts(None, False, {}, [], True, found, exits=exits), *variables, *(f"OpenDoor.trials.{name}" for name in group))
        try:
            answers |= {x["name"].rsplit(".", 1)[1]: x["said"] for x in json.loads(said.strip().splitlines()[-1])}
        except (ValueError, TypeError, IndexError):
            raise SystemExit("NOT TRIED: the judging program broke off:\n" + said[-3000:])
    tried |= more
    bad = 0
    for name, (_, wanted) in tried.items():
        got = " ".join(answers.get(name, "no answer").split())
        right = bool(re.search(wanted if wanted.startswith("^") else "^refused: .*" + wanted, got))
        bad += not right
        print(f"{'ok' if right else 'BAD'} {name}: {got[:300]}")
    print(f"END: {len(tried)} trials, " + ("all as expected" if not bad else f"{bad} BAD"))
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
