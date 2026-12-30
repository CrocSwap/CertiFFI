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
    closed = lambda n: rf"`{n}` in the description of {who} in .* is not opened yet"
    return {
        "right": (stated(), r"^accepted: .*pointers \[\(" + who + r", 64, false, \[\d+\], \[\], \[\]\), .*any choice false$"),
        # `check` prints its line about x30 from exactly this: the last list is not empty (`last_jump_lines` in joint.py, `Header.endsByJump` in the library).
        "last_jump_is_told": (stated(order=("third",), models="fun _ => (any, ())"), r"^accepted: .*pointers \[\(the function whose address stands at \[x0 \+ 24\], 64, false, \[\], \[\], \[" + str(sites["third"]) + r"\]\)\], "),
        "library_may_change": (stated(told={"first": {"library": "true"}}), r"^accepted: .*pointers \[\(" + who + r", 64, true, "),
        "any_choice": (stated(choice="Bool"), r"^accepted: .*any choice true$"),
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
    source = folder / "OpenDoor" / "trials.lean"
    source.write_text(HEAD.format(module=opts.module) + "\n".join(body.replace("NAME", name) for name, (body, _) in tried.items()) + "\nend OpenDoor.trials\nend\n", encoding="utf-8")
    command = opts.lean.replace("{dir}", str(folder)).split()
    for part in [*(folder / "OpenDoor" / f"{fn}.lean" for fn in codes), source]:
        status, said = check.run(command, folder, part, "-o", str(part.with_suffix(".olean")))
        if status:
            raise SystemExit(f"NOT TRIED: {part.name} does not compile:\n{said[:4000]}")
    status, said = ask(command, folder, "--joint-forms", ["OpenDoor.visit", "OpenDoor.helper", "OpenDoor.trials"], "OpenDoor.visit.code", "OpenDoor.helper.code",
                             joint.facts(None, False, {}, [], True, found), *(f"OpenDoor.trials.{name}" for name in tried))
    try:
        answers = {x["name"].rsplit(".", 1)[1]: x["said"] for x in json.loads(said.strip().splitlines()[-1])}
    except (ValueError, TypeError, IndexError):
        raise SystemExit("NOT TRIED: the judging program broke off:\n" + said[-3000:])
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
