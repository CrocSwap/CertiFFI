/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.DemoProbe.Function.Total
public import CertiFFI.Programs.DemoProbe.Function.TotalInputs

@[expose] public noncomputable section
namespace CertiFFI.Programs.DemoProbe.Function.Fixture
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open Demo.total
set_option autoImplicit false
set_option maxRecDepth 16000

theorem emptyRun :
    let E := Platform.env (array 0) 8 0x3000
    let s := Platform.state (array 0)
    ∃ dst, Run E 4 s dst ∧ Recorded arrayPlan E (dataScope s []) 4 s dst ∧
      dst.regs._PC = 0x3000 ∧ Done s 0 dst := by
  exact Demo.total.certified.2 arrayPlan (Platform.env (array 0) 8 0x3000)
    (Platform.state (array 0)) [] (arrayLoaded 0) (Platform.safe (by decide) (by decide))
    (Platform.det (by decide)) (arrayEntry 0).1 emptyInput (by decide +kernel) rfl

theorem oneRun :
    let E := Platform.env (array 1) 8 0x3000
    let s := Platform.state (array 1)
    ∃ dst, Run E 8 s dst ∧ Recorded arrayPlan E (dataScope s [7]) 8 s dst ∧
      dst.regs._PC = 0x3000 ∧ Done s 7 dst := by
  exact Demo.total.certified.2 arrayPlan (Platform.env (array 1) 8 0x3000)
    (Platform.state (array 1)) [7] (arrayLoaded 1) (Platform.safe (by decide) (by decide))
    (Platform.det (by decide)) (arrayEntry 1).1 oneInput (by decide +kernel) rfl

end CertiFFI.Programs.DemoProbe.Function.Fixture
end
