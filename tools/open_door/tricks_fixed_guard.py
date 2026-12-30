# SPDX-License-Identifier: Apache-2.0
"""Trials for `guard` in the joint claim for a program with FIXED addresses: one right statement, and wrong ones that differ from it in ONE point. None of them is proved: the judge looks at the
form first. Then the same program built or asked for in another way, so that the place of the guard is not certain: `check` must refuse it before Lean starts.

    python3 -B -m tools.open_door.tricks_fixed_guard --dir DIR --lean "COMMAND {dir}"

DIR is a new folder. The programs are built here with gcc. `summed` has an array on its stack and reads the guard, `plain` reads none."""
import argparse
import json
import pathlib
import re
import subprocess
import sys

from . import check, constants, joint, listing, stack_guard
from .tricks_common import ask

SOURCE = """long summed(long x) { volatile char b[8]; long s = 0; for (int i = 0; i < 8; i++) b[i] = x >> 8 * i; for (int i = 0; i < 8; i++) s += b[i]; return s; }
long plain(long x) { return x + 1; }
int main(int n, char **v) { return summed(n) + plain(n); }
"""
# A second place with the guard's address: a constant pointer to it, in the part that is closed after the start.
SECOND = "extern long __stack_chk_guard;\nlong *const volatile other __attribute__((section(\".data.rel.ro\"))) = &__stack_chk_guard;\n"
HEAD = """import CertiFFI.Card.Entry.CallSafety.JointClaim
import OpenDoor.summed
import OpenDoor.plain
noncomputable section
namespace OpenDoor.trials
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std
set_option autoImplicit false
"""


def cases(slot, guard):
    """{function: {name: (the text of its definition, a pattern for the answer)}}. `slot`: the place that holds the address of the guard, `guard`: this address."""
    def stated(fn, said):
        return (f"def header_NAME : Header := {{ code := fun _ => OpenDoor.{fn}.code, kept := 18, answer := .bits 0 0 64{said} }}\n"
                "def NAME : Prop := CertifiedJoint header_NAME (Choice := Unit) .fixed .back (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 0) 0 none (fun _ _ _ _ => True)\n")
    must = rf"must be `some {slot:#x}`, the place that the program file names for the address of the stack guard"
    return {
        "summed": {
            "right": (stated("summed", f", guard := some {slot:#x}"), r"^accepted: "),
            "behind_a_name": (f"def place_NAME : Nat := {slot:#x}\n" + stated("summed", ", guard := some place_NAME"), r"^accepted: "),
            "eight_further": (stated("summed", f", guard := some {slot + 8:#x}"), must),
            "the_guard_itself": (stated("summed", f", guard := some {guard:#x}"), must),
            "left_out": (stated("summed", ""), must)},
        "plain": {
            "without": (stated("plain", ""), r"^accepted: "),
            "nobody_reads_it": (stated("plain", f", guard := some {slot:#x}"), r"must be `none`: no compared code reads the stack guard")}}


def files(folder, build):
    """{name: (whether `check` takes it, the program file, the function, what else the statement names, a pattern for the refusal)}"""
    right = build("right", [])
    file = constants.Fixed(right)
    (guard, _), = constants.places(file, stack_guard.GUARD)
    slot, *_ = stack_guard.fixed(right, {"summed": check.function(right, "summed")}, [stack_guard.FAIL])
    subprocess.run(["strip", "--strip-all", "--keep-symbol=summed", "-o", folder / "stripped", folder / "right"], check=True)
    return {
        "as it is": (True, right, "summed", (), ""),
        "the neighbours of both places": (True, right, "summed", [("--variable a", slot - 8, 8), ("--constant b", slot + 8, 8), ("--variable c", guard - 8, 8), ("--constant d", guard + 8, 8)], ""),
        "no function reads it": (False, right, "plain", (), "no compared code loads the address of the stack guard"),
        "no name of the guard": (False, (folder / "stripped").read_bytes(), "summed", (), "no symbol __stack_chk_guard"),
        "two places": (False, build("two", [], SOURCE + SECOND), "summed", (), "2 places with the address of __stack_chk_guard"),
        "a place that stays open": (False, build("open", ["-Wl,-z,norelro"]), "summed", (), "does not lie in the part that is closed for writing after the start"),
        "shared libraries": (False, build("shared", [], static=False), "summed", (), "uses shared libraries is not supported yet"),
        "no place in the table (-fno-pie)": (False, build("direct", ["-fno-pie"]), "summed", (), "no place with the address|without the place that holds its address|no compared code loads"),
        "a variable over the guard": (False, right, "summed", [("--variable count", guard, 8)], "--variable count shares bytes with the stack guard"),
        "a variable over the place": (False, right, "summed", [("--variable count", slot + 7, 1)], "--variable count shares bytes with the address of the stack guard"),
        "a constant over the guard": (False, right, "summed", [("--constant tab", guard - 1, 2)], "--constant tab shares bytes with the stack guard"),
        "a constant over the place": (False, right, "summed", [("--constant tab", slot - 8, 16)], "--constant tab shares bytes with the address of the stack guard"),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    opts = parser.parse_args()
    folder = opts.dir.resolve()
    (folder / "OpenDoor").mkdir(parents=True)

    def build(name, more, text=SOURCE, static=True):
        (folder / f"{name}.c").write_text(text)
        subprocess.run(["gcc", "-O2", "-fpie", "-fstack-protector-strong", *(["-static"] if static else []), "-no-pie", *more, "-o", folder / name, folder / f"{name}.c"], check=True)
        return (folder / name).read_bytes()

    bad = total = 0

    def told(name, right, got):
        nonlocal bad, total
        bad, total = bad + (not right), total + 1
        print(f"{'ok' if right else 'BAD'} {name}: {' '.join(got.split())[:330]}", flush=True)

    for name, (good, data, fn, taken, wanted) in files(folder, build).items():
        try:
            slot, reading, guard, closed = stack_guard.fixed(data, {fn: check.function(data, fn)}, [stack_guard.FAIL], taken)
            told(name, good, f"accepted: the place {slot:#x} with the address {guard:#x}, read by {', '.join(reading)}, the guard {'closed' if closed else 'open'} after the start")
        except ValueError as why:
            told(name, not good and re.search(wanted, str(why)), f"refused: {why}")

    data, elf = (folder / "right").read_bytes(), folder / "right"
    slot, _, guard, _ = stack_guard.fixed(data, {"summed": check.function(data, "summed")}, [stack_guard.FAIL])
    tried = cases(slot, guard)
    for fn in tried:
        (folder / f"OpenDoor/{fn}.lean").write_text(listing.describe(elf, fn)[1], encoding="utf-8")
    source = folder / "OpenDoor/trials.lean"
    source.write_text(HEAD + "\n".join(body.replace("NAME", name) for some in tried.values() for name, (body, _) in some.items()) + "\nend OpenDoor.trials\nend\n", encoding="utf-8")
    command = opts.lean.replace("{dir}", str(folder)).split()
    for part in (*(folder / f"OpenDoor/{fn}.lean" for fn in tried), source):
        status, said = check.run(command, folder, part, "-o", str(part.with_suffix(".olean")))
        if status:
            raise SystemExit(f"NOT TRIED: {part.name} does not compile:\n{said[:4000]}")
    for fn, some in tried.items():
        status, said = ask(command, folder, "--joint-forms", [*(f"OpenDoor.{x}" for x in tried), "OpenDoor.trials"], f"OpenDoor.{fn}.code", "",
                           joint.facts(slot=slot if fn == "summed" else None, signs=False, links={}, functions=[], moved=False), *(f"OpenDoor.trials.{name}" for name in some))
        try:
            answers = {x["name"].rsplit(".", 1)[1]: x["said"] for x in json.loads(said.strip().splitlines()[-1])}
        except (ValueError, TypeError, IndexError):
            raise SystemExit("NOT TRIED: the judging program broke off:\n" + said[-3000:]) from None
        for name, (_, wanted) in some.items():
            got = " ".join(answers.get(name, "no answer").split())
            told(f"{fn}, {name}", re.search(wanted if wanted.startswith("^") else "^refused: .*" + wanted, got), got)
    print(f"END: {total} trials, " + ("all as expected" if not bad else f"{bad} BAD"))
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
