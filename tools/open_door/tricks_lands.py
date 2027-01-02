# SPDX-License-Identifier: Apache-2.0
"""Trials for `points` and `lands` in the joint claim: pointers that lead into the compared code. A right statement, and others that differ from it in ONE point and must be refused, each for its own reason.
None is proved: `check` looks at the form first.

    python3 -B -m tools.open_door.tricks_lands --elf FILE --dir DIR --lean "COMMAND {dir}" [--module MODULE]

FILE can be loaded at any address, has no mark for BTI, and has `given(x, f)`, which calls f through a register and never by its name, and `twice` and `thrice`, two functions that a caller could pass.
DIR holds what `listing` has written for `given` and `twice`. All statements stand in one file. The judge reads it four times: as the file is, with `thrice` as an exit, as if it had the mark, and as if no code called through a register."""
import argparse
import json
import pathlib
import re
import sys

from . import check, joint, paths, shifted
from .tricks_joint import record
from .tricks_common import ask

HEAD = """import {module}
import OpenDoor.given
import OpenDoor.twice
noncomputable section
namespace OpenDoor.trials
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std
set_option autoImplicit false
def ops : Block := ⟨.reg 0, 16, 8, [⟨8, 8, 1, []⟩], .read, false, false⟩
def says : Described := {{ inputs := [⟨0, 0, 64, []⟩], answer := .bits 0 0 64, allowed := fun _ _ => True }}
def loud : Described := {{ library := true, inputs := [⟨0, 0, 64, []⟩], answer := .bits 0 0 64, allowed := fun _ _ => True }}
"""


def cases(own, helper, other, call):
    """{name: (its definitions, a pattern for the answer)}. `own`, `helper`, `other`: where given, twice and thrice begin. `call`: the place of the call through a register."""
    def stated(header={}, assumed=None):
        head = {"code": "OpenDoor.given.code", "reaches": "fun base => [OpenDoor.twice.code base]", "points": f"[(.reg 1, {helper:#x})]", "lands": f"[{helper:#x}]", "inputs": "[⟨0, 0, 64, []⟩]",
                "free18": "true", "kept": "18", "answer": ".bits 0 0 64"} | ({"assumed": "[far_NAME]"} if assumed else {}) | header
        far = f"def far_NAME : Assumption := {record({'room': '64', 'calls': f'[{call:#x}]', 'says': '.described says'} | assumed)}\n" if assumed else ""
        models = "((fun _ _ _ => True), ())" if assumed else "()"
        return (far + f"def header_NAME : Header := {record(head)}\ndef NAME : Prop := CertifiedJoint header_NAME (Choice := Unit) .anywhere .back (fun _ => {models}) [] [] "
                "(fun _ _ => True) (fun _ _ => 80) 80 none (fun _ _ _ _ => True)\n")

    nothing = r"Nothing that this check has compared begins there"
    return {
        "right": (stated(), rf"^accepted: .*points \[\(x1, {helper}\)\], lands \[{helper}\]$"),
        "pointer_in_memory": (stated({"points": f"[(.stored (.reg 0) 8, {helper:#x})]", "blocks": "[ops]", "inputs": "[]"}), rf"^accepted: .*points \[\(\[x0 \+ 8\], {helper}\)\]"),
        "only_a_place_to_land": (stated({"points": "[]"}), rf"^accepted: .*lands \[{helper}\]$"),                     # The proof must then show itself where the pointer leads.
        "into_the_middle_too": (stated({"lands": f"[{helper:#x}, {own + 12:#x}]"}), rf"^accepted: .*lands \[{helper}, {own + 12}\]$"),
        "points_to_the_middle": (stated({"points": f"[(.reg 1, {helper + 4:#x})]"}), rf"x1 holds the address {helper + 4:#x} of the program file\. " + nothing),
        "points_to_another_function": (stated({"points": f"[(.reg 1, {other:#x})]"}), rf"x1 holds the address {other:#x} of the program file\. " + nothing),
        "one_pointer_twice": (stated({"points": f"[(.reg 1, {helper:#x}), (.reg 1, {own:#x})]"}), r"`points` in the header of \S+ names x1 twice"),
        "pointer_below_the_stack": (stated({"points": f"[(.belowSP 8, {helper:#x})]"}), r"stands neither in a register nor in memory"),
        "also_described": (stated(assumed={"entry": ".behind (.reg 1)"}), r"describes the function whose address stands in x1, and `points` in the header of \S+ says that it is the one at"),
        "lands_in_other_code": (stated({"lands": f"[{helper:#x}, {other:#x}]"}), rf"`lands` in the header of \S+ names {other:#x}\. No instruction of the compared code begins there"),
        "lands_in_an_instruction": (stated({"lands": f"[{helper:#x}, {helper + 2:#x}]"}), rf"`lands` in the header of \S+ names {helper + 2:#x}\. No instruction"),
        "one_place_twice": (stated({"lands": f"[{helper:#x}, {helper:#x}]"}), r"`lands` in the header of \S+ names a place twice"),
        "no_place_named": (stated({"lands": "[]"}), rf"`lands` in the header of \S+ must name {helper:#x}: a function given with --callee begins there"),
        "lands_behind_the_start": (stated({"lands": f"[{helper + 4:#x}]"}), rf"`lands` in the header of \S+ must name {helper:#x}"),
        "system_calls": (stated(assumed={"entry": ".behind (.reg 2)", "outside": ".system .none", "says": ".described loud"}), rf"^accepted: .*lands \[{helper}\]$"),
    } | {
        # Asked with `thrice` given as an exit.
        "with_an_exit": (stated({"exits": f"[⟨{other:#x}, .void⟩]"}), r"^accepted: .*exits \[\(thrice, \[\]\)\]"),
        "with_an_exit_and_system_calls": (stated({"exits": f"[⟨{other:#x}, .void⟩]"}, {"entry": ".behind (.reg 2)", "outside": ".system .none", "says": ".described loud"}),
                                          r"names places for a jump through a register, .* may make system calls, and the header names exits\. This check doesn't support all three together yet"),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("--elf", "--dir"):
        parser.add_argument(name, required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--module", default="CertiFFI.Card.Entry.CallSafety.JointClaim")
    opts = parser.parse_args()
    folder, data, loose = opts.dir.resolve(), opts.elf.read_bytes(), []
    order, _, _ = paths.reached(opts.elf, "given", ["twice"], [], edges={}, loose=loose)
    file = shifted.File(data)
    codes = {fn: file.function(fn, order, (), (), (), None, True) for fn in ("given", *order)}
    found = joint.registers(codes, loose)
    if loose != ["twice"] or shifted.bti(data) or len(found["calls"]) != 1:
        raise SystemExit("NOT TRIED: this is not the program that these trials are about")
    away = file.read_one("thrice")[0]
    tried = cases(codes["given"][0], codes["twice"][0], away, found["calls"][0])
    source = folder / "OpenDoor" / "trials.lean"
    source.write_text(HEAD.format(module=opts.module) + "\n".join(body.replace("NAME", name) for name, (body, _) in tried.items()) + "\nend OpenDoor.trials\nend\n", encoding="utf-8")
    command = opts.lean.replace("{dir}", str(folder)).split()
    for part in [*(folder / "OpenDoor" / f"{fn}.lean" for fn in codes), source]:
        status, said = check.run(command, folder, part, "-o", str(part.with_suffix(".olean")))
        if status:
            raise SystemExit(f"NOT TRIED: {part.name} does not compile:\n{said[:4000]}")
    none = {kind: [] for kind in found}
    leaves = {name: wanted for name, (_, wanted) in tried.items() if name.startswith("with_an_exit")}
    turns = [("", found, False, {name: wanted for name, (_, wanted) in tried.items() if name not in leaves}),
             ("", found, False, leaves),
             ("built_for_bti.", found, True, {"right": r"this file asks Linux to guard its code pages", "only_a_place_to_land": r"this file asks Linux to guard its code pages"}),
             ("no_call_through_a_register.", none, False, {"right": r"no compared code has such a jump or call"})]
    bad = count = 0
    for turn, places, guarded, wanted in turns:
        status, said = ask(command, folder, "--joint-forms", ["OpenDoor.given", "OpenDoor.twice", "OpenDoor.trials"], "OpenDoor.given.code", "OpenDoor.twice.code",
                                 joint.facts(slot=None, signs=False, links={}, functions=[], moved=True, places=places, exits=[dict(name="thrice", start=away, trap=False)] if wanted is leaves else [], codes=codes, loose=loose, guarded=guarded), *(f"OpenDoor.trials.{name}" for name in wanted))
        try:
            answers = {x["name"].rsplit(".", 1)[1]: x["said"] for x in json.loads(said.strip().splitlines()[-1])}
        except (ValueError, TypeError, IndexError):
            raise SystemExit("NOT TRIED: the judging program broke off:\n" + said[-3000:])
        for name, one in wanted.items():
            got = " ".join(answers.get(name, "no answer").split())
            right = bool(re.search(one if one.startswith("^") else "^refused: .*" + one, got))
            bad, count = bad + (not right), count + 1
            print(f"{'ok' if right else 'BAD'} {turn}{name}: {got[:300]}")
    print(f"END: {count} trials, " + ("all as expected" if not bad else f"{bad} BAD"))
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
