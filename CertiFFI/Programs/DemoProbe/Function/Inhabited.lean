/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.DemoProbe.Function.Fixture
public import CertiFFI.Card.Entry.CallSafety.Platform

@[expose] public noncomputable section
namespace CertiFFI.Programs.DemoProbe.Function.Fixture
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000

theorem scalarRun :
    let E := Platform.env scalar 2 0x3000
    let s := Platform.state scalar
    ∃ dst, Run E 2 s dst ∧ Recorded scalarPlan E (fun _ => False) 2 s dst ∧
      dst.regs._PC = 0x3000 ∧ atSnap s (Demo.bump.result s 129) dst := by
  exact Demo.bump.certified.2 scalarPlan (Platform.env scalar 2 0x3000)
    (Platform.state scalar) scalarLoaded (Platform.safe (by decide) (by decide))
    (Platform.det (by decide)) (Platform.initial (d := scalar) rfl (by decide) (by decide) scalarStatic)
    (by decide +kernel) rfl

theorem arrayEntry (n : BitVec 64) :
    At (Platform.env (array n) 8 0x3000) image.totalPC (Platform.state (array n)) ∧
      (Platform.state (array n)).regs.gpr[0] = 128 ∧
      (Platform.state (array n)).regs.gpr[1] = n ∧
      (Platform.state (array n)).regs.gpr[30] = 0x3000 :=
  ⟨Platform.initial (d := array n) rfl (by decide) (by decide) (arrayStatic n), rfl, rfl, rfl⟩

end CertiFFI.Programs.DemoProbe.Function.Fixture
end
