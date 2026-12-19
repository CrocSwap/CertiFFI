#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Exercise the card's imported compiler provenance checks against real Lean modules."""
from pathlib import Path
import runpy
import tempfile

ROOT = Path(__file__).resolve().parent.parent
helpers = runpy.run_path(str(ROOT / "tools/test-card-selector.py"))
compile_module = helpers["compile_module"]
run = helpers["run"]


def test(work):
    compile_module(work, "Owner", """module
@[expose] public section
def bounded (n : Nat) : Fin (n+1) := ⟨n, by omega⟩
theorem boundedFact (n : Nat) : (⟨n, by omega⟩ : Fin (n+5)).val = n := rfl
theorem forged._proof_1 (n : Nat) : n < n + 1 := Nat.lt_succ_self n
def forged (n : Nat) : Fin (n+1) := ⟨n, forged._proof_1 n⟩
def myFn (n : Nat) : Nat := n + 1
""")
    compile_module(work, "Caller", """module
public import Owner
import Lean
public section
theorem bounded._proof_42 : True := True.intro
theorem myFn.else_eq : True := True.intro
theorem useEq (n : Nat) : myFn n = n + 1 := myFn.eq_1 n
open Lean
run_cmd Lean.Elab.Command.liftTermElabM do
  for n in [`bounded._proof_43, `myFn.eq_43] do
    addDecl (.thmDecl { name := n, levelParams := [], type := mkConst `True,
                         value := mkConst `True.intro })
""")
    compile_module(work, "CertiFFI.A.Interface.Client", """module
@[expose] public section
namespace CertiFFI.A
inductive Run : Nat → Prop where
  | zero : Run 0
  | step : Run n → Run (n+1)
theorem realProof : True := True.intro
theorem Run.ofNat_ctorIdx : True := True.intro
instance : Inhabited (Fin 97) := ⟨0⟩
def left : Prop := ∃ n, Run 35 ∧ n = (0 : Nat)
def right : Prop := ∃ n, Run 1 ∧ n = (0 : Nat)
def aliasLeft : Prop := ∃ n, Run (34+1) ∧ n = (0 : Nat)
end CertiFFI.A
theorem CertiFFI.B.escaped : True := True.intro
""")
    body = (ROOT / "tools/semantic.lean.in").read_text()
    checks = """
run_cmd liftTermElabM do
  let env ← getEnv
  let names : NameSet := ({} : NameSet).insert `bounded |>.insert `forged |>.insert `myFn
  let ok := phasecAuxAdmission? {} env names {}
  let delayed := phasecDelayedParent? env names
  let some ci := env.find? `bounded | throwError "missing parent"
  let refs := ({} : PhasecDeps).valOf ci
  let some child := refs.find? (fun n => n.getPrefix == `bounded && n.isInternal)
    | throwError "no generated proof {refs}"
  unless (← ok child) == some `bounded do throwError "real proof rejected"
  unless (← phasecAuxAdmission? {} env {} {} child).isNone do throwError "unapproved parent"
  let some th := env.find? `boundedFact | throwError "missing proof parent"
  let some fact := th.type.getUsedConstants.find? (fun n => n.getPrefix == `boundedFact && n.isInternal)
    | throwError "no generated proof in theorem type"
  let grants := names.insert `boundedFact
  unless (← phasecAuxAdmission? {} env grants grants fact) == some `boundedFact do
    throwError "approved proof parent rejected"
  unless (← phasecAuxAdmission? {} env grants {} fact).isNone do throwError "vocabulary only"
  unless (← phasecAuxAdmission? {} env {} grants fact).isNone do throwError "proof permission only"
  for n in [`forged._proof_1, `bounded._proof_42, `bounded._proof_43] do
    unless (env.find? n).isSome && (← ok n).isNone do throwError "false provenance {n}"
  unless (← delayed `myFn.eq_1) == some `myFn do throwError "generated equation rejected"
  unless (← phasecDelayedParent? env {} `myFn.eq_1).isNone do throwError "unapproved generator"
  for n in [`myFn.else_eq, `myFn.eq_43] do
    unless (env.find? n).isSome && (← delayed n).isNone do throwError "false equation {n}"
  unless ← phasecEquationOwner env `Caller `myFn.eq_1 do throwError "lost equation owner"
  for n in [`myFn.else_eq, `myFn.eq_43] do
    if ← phasecEquationOwner env `Caller n then throwError "false owner {n}"
  let val := fun (n : Name) => ((env.find? n).get!.value? (allowOpaque := true)).get!
  let lhs := val `CertiFFI.A.left
  unless ← phasecRigidIndexMismatch lhs (val `CertiFFI.A.right) do throwError "missed mismatch"
  if ← phasecRigidIndexMismatch lhs (val `CertiFFI.A.aliasLeft) then throwError "defeq index"
  if ← phasecRigidIndexMismatch lhs lhs then throwError "same index"
  logInfo "auxiliary controls passed"
#phasec_semantic
"""
    (work / "Check.lean").write_text("import Lean\nimport Caller\nimport CertiFFI.A.Interface.Client\n" + body + checks)
    log = run(work, "-EhasSorry", "Check.lean")
    bad = [line for line in log.splitlines() if " BAD " in line]
    expected = [("C-generic", "CertiFFI.B.escaped"),
                ("C-thin", "instance CertiFFI.A."),
                *((gate, name) for gate in ("C-thin", "C-split")
                  for name in ("CertiFFI.A.realProof", "CertiFFI.A.Run.ofNat_ctorIdx", "CertiFFI.B.escaped"))]
    if ("auxiliary controls passed" not in log or "SEM DONE" not in log
            or len(bad) != len(expected)
            or any(not any(gate in line and name in line for line in bad)
                   for gate, name in expected)):
        raise SystemExit(log)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        test(Path(tmp))
    print("Compiler auxiliary provenance controls passed")
