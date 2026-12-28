/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Shift

/-! `SUB` with a shifted register operand, as a walker step (the twin of `addShift`). -/
open IsaWitness.Release.Export.KitL1 (addSub_hWf_keep addSub_hWgA addSub_hWx flagWrite_hW flagWrite_kept gprVec hWg_of_gpr onGpr userNZCV)
open IsaWitness.Release.Export.SvebM1b (addSub_prog btiCases_shape)
open IsaWitness.Release.Export.Walk (Ready)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open Sail ArmFull ArmFull.Functions OSWitness.Machine IsaWitness.Forms.Impl
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

open KitL1

theorem subShift {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)
    (cf : classifyForm w = some IsaWitness.Forms.Impl.Forms.AddSubShift.Sub.form)
    (enc : IsaWitness.Forms.Impl.Forms.AddSubShift.Sub.data.encode x = w)
    (good : IsaWitness.Forms.Impl.Forms.AddSubShift.bad x = false) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (IsaWitness.Forms.Impl.Forms.AddSubShift.result false true x (onGpr (gprVec (projRegs s)))).1
        (userNZCV (projRegs s)) :=
  regForm r g _ IsaWitness.Forms.Impl.Forms.AddSubShift.Sub.data rfl cf _ _ _
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false true x)
    (IsaWitness.Forms.Impl.Forms.AddSubShift.resultFootprint false x) x enc
    (btiCases_shape _ _ _ x _ _ _ (addSub_prog false true x good) Rat)
    (fun r => flagWrite_hW _ _ _ _ r) x.Rd.toNat
    (fun u => (IsaWitness.Forms.Impl.Forms.AddSubShift.result false true x (onGpr (gprVec u))).1)
    (hWg_of_gpr _ _ (fun g => (IsaWitness.Forms.Impl.Forms.AddSubShift.result false true x (onGpr g)).1)
      (addSub_hWgA false true x))
    userNZCV (addSub_hWf_keep true x)
    (fun r => flagWrite_kept _ _ _ _ r) (addSub_hWx false true x)

end CertiFFI.Card.Walk
end
