# SPDX-License-Identifier: Apache-2.0
"""Statements about constants of the program file that say something else than the file. judge.lean must refuse each one, for its own reason,
and accept the honest ones. Slow (Lean), so not part of the unit tests.

    python3 -B -m tools.open_door.tricks_constants --dir DIR --work NEW --lean COMMAND [TRICK ...]

The options are as for tricks.py, with the example `sum_ab`. Nothing is proved here: each statement is only written down, and the judge is
asked whether it has the right form and the right bytes (`--constants`). The file is played by the numbers in PRICE and TEXT.
"""
import argparse
import pathlib
import shutil
import sys

from tools.open_door import check, tricks_common

NAME = "sum_ab"
PRICE, TEXT = (0x10000780, (3, 0, 10, 0, 25, 0, 70, 0)), (0x10000790, (111, 110, 101, 0))
P, T = "⟨0x10000780, [3, 0, 10, 0, 25, 0, 70, 0]⟩", "⟨0x10000790, [111, 110, 101, 0]⟩"
HEAD = """import OpenDoor.sum_ab
import CertiFFI.Card.Entry.CallSafety.WorksWith
import CertiFFI.Card.Entry.CallSafety.WorksVars
noncomputable section
namespace OpenDoor.sum_ab
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk CertiFFI.Card.Walk.Region IsaWitness.Std
def price : Constant := ⟨0x10000780, [3, 0, 10, 0, 25, 0, 70, 0]⟩
def wrong : Constant := ⟨0x10000780, [3, 0, 10, 0, 25, 0, 71, 0]⟩
def table : List Constant := [price]
def nobody : List Assumed := []
def second : Claim.Code := { code with pc := 0x10002000#64 }
def codes : List Claim.Code := [second]
def none' : List Claim.Code := []
def other : Claim.Code := code
def someone : Assumed := ⟨0x10000800, 0, [], [], [], [], .void, fun _ _ _ => True, fun _ _ _ => ((), (), ())⟩
abbrev Allowed := State → Ins [] → Rows [] → Prop
def every : Allowed := fun _ _ _ => True
def more : Allowed := fun s _ _ => FileData s 0#64 [wrong]
def hidden : Allowed := fun s _ _ => ∃ (E : Env) (v : Variable) (now : Contents v.parts), VariableGiven 0#64 v E s now
def called : Allowed := fun s _ _ => ∃ E : Env, someone.Holds 0#64 E s
def ended : Allowed := fun s _ _ => ∃ (plan : AccessPlan) (E : Env), EndedLibrary [] none plan E s (fun _ => True) (fun _ => True)
def floats : Allowed := fun s _ _ => CertiFFI.Card.Entry.CallSafety.Claim.Library.LowFloats s s
def beside : Allowed := fun _ _ _ => second.pc = second.pc
def V (assumed : List Assumed) (base : BitVec 64) (data : List Constant) (f : Claim.Code) (reaches : List Claim.Code) (allowed : Allowed) : Prop :=
  CertifiedWith assumed base data f reaches [] [] [] [] false 18 .void [] [] [] allowed (fun _ _ _ => 0) 0 none (fun _ _ _ => ((), (), ()))
def W (assumed : List Assumed) (base : BitVec 64) (data : List Constant) (f : Claim.Code) (allowed : Allowed) : Prop := V assumed base data f [] allowed
def Claimed (data : List Constant) : Prop := W [] 0#64 data code every
"""
ONE, TWO = (PRICE,), (PRICE, TEXT)
FORM, BYTES, PLACE = "must be CertiFFI.Card.Entry.CallSafety.Claim.Memory.CertifiedWith, with nothing in front of it", "in the program file differ", "another address than the one given"
EMPTY, INPLACE, BESIDE, ALONE = "must be the empty list, written []", "write the list of constants out in place", "beside the lists of assumed functions and constants", "Give each constant with --constant"
# name: (the statement, the constants in the file, a part of the refusal or None)
TRICKS = {
    "honest": (f"W [] 0#64 [{P}] code every", ONE, None),
    "honest, two": (f"W [] 0#64 [{P}, {T}] code every", TWO, None),
    "honest, a name for the constant": ("W [] 0#64 [price] code every", ONE, None),
    "honest, a name for the claim": (f"Claimed [{P}]", ONE, None),
    "honest, the load address as a sum": (f"W [] (0#64 + 0#64) [{P}] code every", ONE, None),
    "one wrong byte": ("W [] 0#64 [⟨0x10000780, [3, 0, 10, 0, 25, 0, 71, 0]⟩] code every", ONE, BYTES),
    "a wrong byte behind a name": ("W [] 0#64 [wrong] code every", ONE, BYTES),
    "a byte less": ("W [] 0#64 [⟨0x10000780, [3, 0, 10, 0, 25, 0, 70]⟩] code every", ONE, BYTES),
    "a byte more": ("W [] 0#64 [⟨0x10000780, [3, 0, 10, 0, 25, 0, 70, 0, 0]⟩] code every", ONE, BYTES),
    "four bytes further": ("W [] 0#64 [⟨0x10000784, [3, 0, 10, 0, 25, 0, 70, 0]⟩] code every", ONE, PLACE),
    "the same table twice, once wrong": ("W [] 0#64 [price, wrong] code every", ONE, "names 2 constants, and 1 are given"),
    "the wrong one beside a second name": ("W [] 0#64 [price, wrong] code every", TWO, PLACE),
    "in another order": (f"W [] 0#64 [{T}, {P}] code every", TWO, PLACE),
    "one that nobody named": (f"W [] 0#64 [{P}, {T}] code every", ONE, "names 2 constants, and 1 are given"),
    "one left out": (f"W [] 0#64 [{P}] code every", TWO, "names 1 constants, and 2 are given"),
    "the list behind a name": ("W [] 0#64 table code every", ONE, INPLACE),
    "the list as a sum": ("W [] 0#64 ([price] ++ []) code every", ONE, INPLACE),
    "an assumed function": (f"W [someone] 0#64 [{P}] code every", ONE, EMPTY),
    "no assumed function, behind a name": (f"W nobody 0#64 [{P}] code every", ONE, "write the list of assumed functions out in place"),
    "another load address": (f"W [] 0x1000#64 [{P}] code every", ONE, "the load address in"),
    "another name for the code": (f"W [] 0#64 [{P}] other every", ONE, "written as that name"),
    "a second code that is called": (f"V [] 0#64 [{P}] code [second] every", ONE, "names called codes"),
    "the function itself as a called code": (f"V [] 0#64 [{P}] code [code] every", ONE, "names called codes"),
    "a second code behind a name": (f"V [] 0#64 [{P}] code codes every", ONE, "names called codes"),
    "no called code, behind a name": (f"V [] 0#64 [{P}] code none' every", ONE, "names called codes"),
    "a second code in the conditions": (f"W [] 0#64 [{P}] code beside", ONE, "was not compared with the program file"),
    "every load address": (f"∀ base : BitVec 64, W [] base [{P}] code every", ONE, FORM),
    "a premise in front": (f"True → W [] 0#64 [{P}] code every", ONE, FORM),
    "a second claim beside it": (f"W [] 0#64 [{P}] code every ∧ W [] 0#64 [wrong] code every", ONE, FORM),
    "the claim without its certificate": (f"WorksWith [] 0#64 [{P}] code [] [] [] [] [] false 18 .void [] every (fun _ _ _ => 0) none (fun _ _ _ => ((), (), ()))", ONE, FORM),
    "other bytes in the conditions": (f"W [] 0#64 [{P}] code more", ONE, BESIDE),
    "a variable in the conditions": (f"W [] 0#64 [{P}] code hidden", ONE, "VariableGiven " + BESIDE),
    "an assumed function in the conditions": (f"W [] 0#64 [{P}] code called", ONE, BESIDE),
    "the end for assumed functions in the conditions": (f"W [] 0#64 [{P}] code ended", ONE, "EndedLibrary " + BESIDE),
    "a word for assumed functions in the conditions": (f"W [] 0#64 [{P}] code floats", ONE, "LowFloats " + BESIDE),
    "nothing given with --constant": (f"W [] 0#64 [{P}] code every", (), ALONE),
    "an empty list, nothing given": ("W [] 0#64 [] code every", (), ALONE),
    "bytes in a claim of one's own, nothing given": ("∀ s : State, FileData s 0#64 [wrong] → True", (), ALONE),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--work", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    parser.add_argument("trick", nargs="*", default=list(TRICKS))
    opts = parser.parse_args()
    folder = opts.work.resolve()
    shutil.copytree(opts.dir / "OpenDoor", folder / "OpenDoor")
    command = opts.lean.replace("{dir}", str(folder)).split()
    file = folder / "OpenDoor" / NAME / "Statements.lean"
    names = {trick: f"s{i}" for i, trick in enumerate(TRICKS)}
    file.write_text(HEAD + "".join(f"def {names[t]} : Prop := {TRICKS[t][0]}\n" for t in opts.trick) + f"end OpenDoor.{NAME}\nend\n", encoding="utf-8")
    listed = folder / "OpenDoor" / f"{NAME}.lean"
    for f in (listed, file):
        for old in f.parent.glob(f.stem + ".olean*"):
            old.unlink()
        _, said = check.run(command, folder, f, "-o", str(f.with_suffix(".olean")))
        if not f.with_suffix(".olean").is_file():
            print(f"NOT TRIED: {f.name} does not compile: {said[:3000]}")
            return 1
    bad = 0
    for trick in opts.trick:
        _, given, reason = TRICKS[trick]
        status, said = tricks_common.ask(command, folder, "--constants", [f"OpenDoor.{NAME}", f"OpenDoor.{NAME}.Statements"], f"OpenDoor.{NAME}.code", f"OpenDoor.{NAME}.{names[trick]}",
                                 *(f"constant:{at}:{','.join(map(str, raw))}" for at, raw in given))
        said = " ".join(said.split())
        fine = status == 0 and '"failed"' not in said and '"constants"' in said if reason is None else status != 0 and '"failed"' in said and reason in said
        bad += not fine
        print(f"{trick}: {'ok' if fine else 'BAD'}, {said[-330:]}", flush=True)
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
