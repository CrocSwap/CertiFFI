# SPDX-License-Identifier: Apache-2.0
"""Statements about variables of the program that say something else than the file. judge.lean must refuse each one, for its own reason,
and accept the honest ones. Slow (Lean), so not part of the unit tests.

    python3 -B -m tools.open_door.tricks_variables --dir DIR --work NEW --lean COMMAND [TRICK ...]

The options are as for tricks.py, with a function `tick` that `listing` has read. Nothing is proved here: each statement is only written down, and the judge is
asked whether it has the right form and names the right places (`--constants`). The file is played by COUNT, LAST and FIXED.
"""
import argparse
import pathlib
import shutil
import sys

from tools.open_door import check, tricks_common

NAME = "tick"
COUNT, LAST, FIXED = ("count", 0x60491988, 8, "rw"), ("last", 0x60491990, 4, "rw"), ("fixed", 0x604540f0, 4, "ro")
PRICE = (0x604540e8, (3, 0, 5, 0))
C, L, F, P = "⟨\"count\", 0x60491988, 8, [⟨0, 8, 1, []⟩], true⟩", "⟨\"last\", 0x60491990, 4, [⟨0, 4, 1, []⟩], true⟩", "⟨\"fixed\", 0x604540f0, 4, [⟨0, 4, 1, []⟩], false⟩", "⟨0x604540e8, [3, 0, 5, 0]⟩"
HEAD = """import OpenDoor.tick
import CertiFFI.Card.Entry.CallSafety.WorksVars
noncomputable section
namespace OpenDoor.tick
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk CertiFFI.Card.Walk.Region IsaWitness.Std
def count_ : Variable := ⟨"count", 0x60491988, 8, [⟨0, 8, 1, []⟩], true⟩
def all : List Variable := [count_]
def second : Claim.Code := { code with pc := 0x10002000#64 }
def none' : List Claim.Code := []
def other : Claim.Code := code
abbrev Allowed (vs : List Variable) := Args → Ins [] → Rows [] → Before vs → Prop
def every (vs : List Variable) : Allowed vs := fun _ _ _ _ => True
def bytes (vs : List Variable) : Allowed vs := fun _ _ _ _ => ∀ s : State, FileData s 0#64 [⟨0x604540e8, [3, 0, 6, 0]⟩]
def hidden (vs : List Variable) : Allowed vs := fun _ _ _ _ => ∀ (E : Env) (s : State) z, VariableGiven 0#64 ⟨"other", 0x60491988, 8, [⟨0, 8, 1, []⟩], true⟩ E s z
def floats (vs : List Variable) : Allowed vs := fun _ _ _ _ => ∀ s : State, CertiFFI.Card.Entry.CallSafety.Claim.Library.LowFloats s s
def beside (vs : List Variable) : Allowed vs := fun _ _ _ _ => second.pc = second.pc
def after : (vs : List Variable) → Before vs → After vs
  | [], _ => ()
  | ⟨_, _, _, _, true⟩ :: vs, z => (z.1, after vs z.2)
  | ⟨_, _, _, _, false⟩ :: vs, z => ((), after vs z.2)
def V (signs : Bool) (base : BitVec 64) (data : List Constant) (vs : List Variable) (f : Claim.Code) (reaches : List Claim.Code) (allowed : (vs : List Variable) → Allowed vs)
    (after : (vs : List Variable) → Before vs → After vs) : Prop :=
  CertifiedVars signs base data vs f reaches [] [] [] [] false 18 .void [] [] [] (allowed vs) (fun _ _ _ _ => 0) 0 none (fun _ _ _ z => ((), (), (), after vs z))
def W (vs : List Variable) : Prop := V false 0#64 [] vs code [] every after
def D (data : List Constant) (vs : List Variable) : Prop := V false 0#64 data vs code [] every after
def A (allowed : (vs : List Variable) → Allowed vs) (vs : List Variable) : Prop := V false 0#64 [] vs code [] allowed after
"""
ONE, TWO = (COUNT,), (COUNT, LAST)
FORM, PLACE, SIZE, NAMED, INPLACE, BESIDE = ("must be CertiFFI.Card.Entry.CallSafety.Claim.Memory.CertifiedVars, with nothing in front of it", "has another address than in the program file",
    "has another size than in the program file", "has another name than", "write the list of variables out in place", "beside the lists of constants and variables")
def one(name="count", at="0x60491988", size="8", parts="[⟨0, 8, 1, []⟩]", written="true"):
    return f"⟨\"{name}\", {at}, {size}, {parts}, {written}⟩"
# name: (the statement, the variables in the file, the constants in the file, a part of the refusal or None)
TRICKS = {
    "honest": (f"W [{C}]", ONE, (), None),
    "honest, two": (f"W [{C}, {L}]", TWO, (), None),
    "honest, a name for the variable": ("W [count_]", ONE, (), None),
    "honest, only read": (f"W [{one(written='false')}]", ONE, (), None),
    "honest, only read and not writable": (f"W [{F}]", (FIXED,), (), None),
    "honest, two halves": (f"W [{one(parts='[⟨0, 4, 1, []⟩, ⟨4, 4, 1, []⟩]')}]", ONE, (), None),
    "honest, beside a table": (f"D [{P}] [{C}]", ONE, (PRICE,), None),
    "four bytes further": (f"W [{one(at='0x6049198c')}]", ONE, (), PLACE),
    "half as long": (f"W [{one(size='4', parts='[⟨0, 4, 1, []⟩]')}]", ONE, (), SIZE),
    "twice as long": (f"W [{one(size='16')}]", ONE, (), SIZE),
    "4 bytes declared as 8": (f"W [{C}, ⟨\"last\", 0x60491990, 8, [⟨0, 8, 1, []⟩], true⟩]", TWO, (), SIZE),
    "another name": (f"W [{one(name='counter')}]", ONE, (), NAMED),
    "in another order": (f"W [{L}, {C}]", TWO, (), NAMED),
    "one left out": (f"W [{C}]", TWO, (), "names 1 variables, and 2 are given"),
    "one that nobody named": (f"W [{C}, {L}]", ONE, (), "names 2 variables, and 1 are given"),
    "the same twice": (f"W [{C}, {C}]", ONE, (), "names 2 variables, and 1 are given"),
    "it may change, and the file forbids it": (f"W [{F.replace('false', 'true')}]", (FIXED,), (), "lies in memory that can't be written"),
    "the list behind a name": ("W all", ONE, (), INPLACE),
    "the list as a sum": (f"W ([{C}] ++ [])", ONE, (), INPLACE),
    "it signs its return address": (f"V true 0#64 [] [{C}] code [] every after", ONE, (), "signs its return address"),
    "another load address": (f"V false 0x1000#64 [] [{C}] code [] every after", ONE, (), "the load address in"),
    "another name for the code": (f"V false 0#64 [] [{C}] other [] every after", ONE, (), "written as that name"),
    "a second code that is called": (f"V false 0#64 [] [{C}] code [second] every after", ONE, (), "names called codes"),
    "no called code, behind a name": (f"V false 0#64 [] [{C}] code none' every after", ONE, (), "names called codes"),
    "a second code in the conditions": (f"A beside [{C}]", ONE, (), "was not compared with the program file"),
    "bytes of the file in the conditions": (f"A bytes [{C}]", ONE, (), "FileData " + BESIDE),
    "a second variable in the conditions": (f"A hidden [{C}]", ONE, (), "VariableGiven " + BESIDE),
    "a word for assumed functions in the conditions": (f"A floats [{C}]", ONE, (), "LowFloats " + BESIDE),
    "a table that nobody named": (f"D [{P}] [{C}]", ONE, (), "names 1 constants, and 0 are given"),
    "a table with a wrong byte": (f"D [⟨0x604540e8, [3, 0, 6, 0]⟩] [{C}]", ONE, (PRICE,), "is not the one given with --constant"),
    "a table left out": (f"W [{C}]", ONE, (PRICE,), "names 0 constants, and 1 are given"),
    "a premise in front": (f"True → W [{C}]", ONE, (), FORM),
    "a second claim beside it": (f"W [{C}] ∧ W [{L}]", ONE, (), FORM),
    "the claim without its certificate": (f"WorksVars false 0#64 [] [{C}] code [] [] [] [] [] false 18 .void [] (every _) (fun _ _ _ _ => 0) none (fun _ _ _ z => ((), (), (), after _ z))", ONE, (), FORM),
    "nothing given with --variable": (f"W [{C}]", (), (), "Give each one with --variable"),
    "an empty list, nothing given": ("W []", (), (), "Give each one with --variable"),
    "only the table given": (f"D [{P}] [{C}]", (), (PRICE,), "must be CertiFFI.Card.Entry.CallSafety.Claim.Memory.CertifiedWith"),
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
        _, places, given, reason = TRICKS[trick]
        status, said = tricks_common.ask(command, folder, "--constants", [f"OpenDoor.{NAME}", f"OpenDoor.{NAME}.Statements"], f"OpenDoor.{NAME}.code", f"OpenDoor.{NAME}.{names[trick]}",
                                 *(f"constant:{at}:{','.join(map(str, raw))}" for at, raw in given), *(f"variable:{n}:{at}:{size}:{mode}" for n, at, size, mode in places))
        said = " ".join(said.split())
        fine = status == 0 and '"failed"' not in said and '"variables"' in said if reason is None else status != 0 and '"failed"' in said and reason in said
        bad += not fine
        print(f"{trick}: {'ok' if fine else 'BAD'}, {said[-330:]}", flush=True)
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
