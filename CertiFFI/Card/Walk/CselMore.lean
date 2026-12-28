/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Csel

/-! `CSINV` and `CSNEG` as walker steps (the twins of `Csel.csel` and `Csel.csinc`). -/
open IsaWitness.Release.Export.KitL1 (selShape_cases selectU userNZCV)
open IsaWitness.Release.Export.Walk (Ready)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open Sail ArmFull ArmFull.Functions OSWitness.Machine IsaWitness.Forms.Impl
open Forms.Conditional KitL1
open KitL1
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

theorem csinv {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Csinv.Fields)
    (cf : classifyForm w = some Csinv.form) (enc : Csinv.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w (Csinv.operands x).Rd.toNat
        (selectU false true (Csinv.operands x) (projRegs s)) (userNZCV (projRegs s)) :=
  selectForm r g _ Csinv.data rfl x cf enc _ _ _ _ _
    (selShape_cases false true Csinv.operands Csinv.form.seeIndex [] x Rat)

theorem csneg {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Csneg.Fields)
    (cf : classifyForm w = some Csneg.form) (enc : Csneg.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w (Csneg.operands x).Rd.toNat
        (selectU true true (Csneg.operands x) (projRegs s)) (userNZCV (projRegs s)) :=
  selectForm r g _ Csneg.data rfl x cf enc _ _ _ _ _
    (selShape_cases true true Csneg.operands Csneg.form.seeIndex [] x Rat)

end CertiFFI.Card.Walk
end
