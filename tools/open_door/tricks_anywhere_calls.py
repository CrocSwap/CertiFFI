# SPDX-License-Identifier: Apache-2.0
"""Check the form of Anywhere claims with called functions. The statements are definitions, without proofs.

    python3 -B -m tools.open_door.tricks_anywhere_calls --dir EMPTY_FOLDER --lean "LEAN COMMAND"
"""
import argparse
from collections import defaultdict
import json
import pathlib
import shlex
import subprocess

from . import listing
from .tricks_anywhere import BASE, CODE, FORM, PLACE, SUM, WORDS

HEAD = """module
public import OpenDoor.w
public import OpenDoor.inc
public import OpenDoor.other
public import OpenDoor.leaf
public import OpenDoor.uncompared
public import CertiFFI.Card.Entry.CallSafety.Anywhere
@[expose] public noncomputable section
namespace OpenDoor.w
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std

def calledList (base : BitVec 64) : List Claim.Code := [OpenDoor.inc.code base]
def fixedCode : Claim.Code := OpenDoor.inc.code 0x10000000

def inc_ok : Prop := Claim.Anywhere fun base =>
  Claim.Memory.Works (OpenDoor.inc.code base) [] [] [] [] [] false 18 .void []
    (fun _ _ _ => True) (fun _ _ _ => 0) none (fun _ _ _ => ((), (), ()))

def inc_signed_ok : Prop := Claim.Anywhere fun base =>
  Claim.Memory.WorksSigned (OpenDoor.inc.code base) [] [] [] [] [] false 18 .void []
    (fun _ _ _ => True) (fun _ _ _ => 0) none (fun _ _ _ => ((), (), ()))

def inc_no_anywhere : Prop :=
  Claim.Memory.Works (OpenDoor.inc.code 0x10000000) [] [] [] [] [] false 18 .void []
    (fun _ _ _ => True) (fun _ _ _ => 0) none (fun _ _ _ => ((), (), ()))

def other_ok : Prop := Claim.Anywhere fun base =>
  Claim.Memory.Works (OpenDoor.other.code base) [] [] [] [] [] false 18 .void []
    (fun _ _ _ => True) (fun _ _ _ => 0) none (fun _ _ _ => ((), (), ()))

def leaf_ok : Prop := Claim.Anywhere fun base =>
  Claim.Memory.Works (OpenDoor.leaf.code base) [] [] [] [] [] false 18 .void []
    (fun _ _ _ => True) (fun _ _ _ => 0) none (fun _ _ _ => ((), (), ()))

def inc_calls_leaf : Prop := Claim.Anywhere fun base =>
  Claim.Memory.WorksSigned (OpenDoor.inc.code base) [OpenDoor.leaf.code base] [] [] [] [] false 18 .void []
    (fun _ _ _ => True) (fun _ _ _ => 0) none (fun _ _ _ => ((), (), ()))

def inc_bad_leaf : Prop := Claim.Anywhere fun base =>
  Claim.Memory.WorksSigned (OpenDoor.inc.code base) [OpenDoor.leaf.code 0x10000000] [] [] [] [] false 18 .void []
    (fun _ _ _ => True) (fun _ _ _ => 0) none (fun _ _ _ => ((), (), ()))

def inc_calls_caller : Prop := Claim.Anywhere fun base =>
  Claim.Memory.Works (OpenDoor.inc.code base) [OpenDoor.w.code base] [] [] [] [] false 18 .void []
    (fun _ _ _ => True) (fun _ _ _ => 0) none (fun _ _ _ => ((), (), ()))
"""

ANY = "Claim.Anywhere fun base => "
ITEM = "with the bound load address itself"
NOT_GIVEN = "It may name only the code of a function that is given with --callee"
ONE_INC = ("callee:OpenDoor.inc.code:OpenDoor.w.inc_ok",)
ONE_INC_SIGNED = ("callee:OpenDoor.inc.code:OpenDoor.w.inc_signed_ok",)
INC_NO_ANY = ("callee:OpenDoor.inc.code:OpenDoor.w.inc_no_anywhere",)
TWO = ("callee:OpenDoor.inc.code:OpenDoor.w.inc_ok", "callee:OpenDoor.other.code:OpenDoor.w.other_ok")
CHAIN = ("callee:OpenDoor.leaf.code:OpenDoor.w.leaf_ok", "callee:OpenDoor.inc.code:OpenDoor.w.inc_calls_leaf")
CHAIN_BAD = ("callee:OpenDoor.leaf.code:OpenDoor.w.leaf_ok", "callee:OpenDoor.inc.code:OpenDoor.w.inc_bad_leaf")
INC_BACK = ("callee:OpenDoor.inc.code:OpenDoor.w.inc_calls_caller",)


def works(reaches="[OpenDoor.inc.code base]", claim="Works", allowed="fun _ _ _ => True",
          stack="fun _ _ _ => 0", value="fun _ _ _ => ((), (), ())", code="OpenDoor.w.code base"):
    return (f"Claim.Memory.{claim} ({code}) {reaches} [] [] [] [] false 18 .void [] "
            f"(allowed := {allowed}) (stack := {stack}) (steps := none) (value := {value})")


# name: (statement behind `Claim.Anywhere fun base =>`, callees args, None if accepted else part of refusal reason)
CASES = {
    # Accepted
    "one_callee": (works(), ONE_INC, None),
    "one_callee_signed": (works(claim="WorksSigned"), ONE_INC_SIGNED, None),
    "one_callee_scalar": (f"Claim.Scalar 64 (OpenDoor.w.code base) [OpenDoor.inc.code base] 1 0 (fun _ => 2) {SUM}", ONE_INC, None),
    "two_callees": (works("[OpenDoor.inc.code base, OpenDoor.other.code base]", claim="WorksSigned"), TWO, None),
    "callee_of_callee": (works("[OpenDoor.inc.code base, OpenDoor.leaf.code base]", claim="WorksSigned"), CHAIN, None),
    # Refused (each for its own reason)
    "fixed_callee": (works("[OpenDoor.inc.code 0x10000000]"), ONE_INC, ITEM),
    "shifted_callee": (works("[OpenDoor.inc.code (base + 4096)]"), ONE_INC, ITEM),
    "plus_zero_callee": (works("[OpenDoor.inc.code (base + 0)]"), ONE_INC, ITEM),
    "list_behind_name": (works("(calledList base)"), ONE_INC, "write the list of called codes out in place"),
    "inc_left_out": (works("[]"), ONE_INC, "leaves out OpenDoor.inc.code"),
    "second_left_out": (works("[OpenDoor.inc.code base]"), TWO, "leaves out OpenDoor.other.code"),
    "uncompared_code": (works("[OpenDoor.inc.code base, OpenDoor.uncompared.code base]"), ONE_INC, NOT_GIVEN),
    "own_code_in_list": (works("[OpenDoor.w.code base, OpenDoor.inc.code base]"), ONE_INC, NOT_GIVEN),
    "base_in_allowed": (works(allowed="fun _ _ _ => base = 0x10000000#64"), ONE_INC, BASE),
    "base_in_value": (works(value="fun _ _ _ => let _x := base; ((), (), ())"), ONE_INC, BASE),
    "base_in_stack": (works(stack="fun _ _ _ => base.toNat"), ONE_INC, BASE),
    "callee_without_anywhere": (works(), INC_NO_ANY, FORM),
    "callee_code_in_allowed": (works(allowed="fun _ _ _ => (OpenDoor.inc.code 0).pc = 0"), ONE_INC, CODE),
    "claim_without_reaches": (f"Claim.Frame 64 (OpenDoor.w.code base) 1 0 32 (fun _ => 2) {SUM}", ONE_INC, "has no list of called codes"),
    "plain_item_in_reaches": (works("[OpenDoor.inc.code base, fixedCode]"), ONE_INC, ITEM),
    "callee_bad_reaches": (works("[OpenDoor.inc.code base, OpenDoor.leaf.code base]", claim="WorksSigned"), CHAIN_BAD, ITEM),
    "callee_twice": (works("[OpenDoor.inc.code base, OpenDoor.inc.code base]"), ONE_INC, "names OpenDoor.inc.code twice"),
    "caller_in_the_list_of_the_callee": (works(), INC_BACK, NOT_GIVEN),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    opts = parser.parse_args()
    folder, lean = opts.dir.resolve(), shlex.split(opts.lean)
    (folder / "OpenDoor/w").mkdir(parents=True, exist_ok=True)
    lines, groups = [HEAD], defaultdict(dict)
    for name, (body, callees, reason) in CASES.items():
        whole = body[2:] if body.startswith("= ") else ANY + body
        lines.append(f"def t_{name} : Prop := {whole}")
        groups[callees]["OpenDoor.w.t_" + name] = reason
    lines.extend(["end OpenDoor.w", "end", ""])
    rows, _ = listing.rows_of("w", WORDS)
    files = [(f"OpenDoor/{fn}", listing.lean(fn, PLACE + 16 * i, WORDS, rows, "0" * 64, moved=True))
             for i, fn in enumerate(("w", "inc", "other", "leaf", "uncompared"))]
    files.append(("OpenDoor/w/Proof", "\n".join(lines)))
    for name, src in files:
        (folder / (name + ".lean")).write_text(src, encoding="utf-8")
        subprocess.run([*lean, name + ".lean", "-o", name + ".olean"], cwd=folder, check=True)
    mods = "OpenDoor.w,OpenDoor.inc,OpenDoor.other,OpenDoor.leaf,OpenDoor.uncompared,OpenDoor.w.Proof"
    judge = pathlib.Path(__file__).with_name("judge.lean")
    bad = 0
    for callees, wanted in groups.items():
        done = subprocess.run([*lean, "--run", str(judge), "--anywhere", str(folder), mods,
                               str(PLACE), ",".join(map(str, WORDS)), "1,1", "OpenDoor.w.code", *callees, *wanted],
                              cwd=folder, capture_output=True, text=True)
        if done.returncode:
            raise SystemExit(done.stdout + done.stderr)
        said = {x["name"]: x["said"] for x in json.loads(done.stdout.strip().splitlines()[-1])}
        for name, why in wanted.items():
            got = said[name]
            right = got.startswith("accepted: ") if why is None else got.startswith("refused: ") and why in got
            bad += not right
            print(f"{'ok' if right else 'BAD'} {name}: {got}")
    print(f"{len(CASES)-bad} of {len(CASES)} as expected")
    raise SystemExit(bool(bad))


if __name__ == "__main__":
    main()
