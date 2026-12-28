/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Reg
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame

/-! `ADDS` immediate and shifted-register as walker steps (twins of `Subs.subsImm` and
`Shift.subsShift`). -/
open IsaWitness.Release.Export.KitL1 (addSubImmU addSubImm_hK addSubImm_hW addSubImm_hWf addSubImm_hWg addSubImm_hWx addSubImm_prog addSub_hWf addSub_hWgA addSub_hWx flagWrite_hW flagWrite_kept gprVec hWg_of_gpr onGpr)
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

theorem addsImm {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields)
    (cf : classifyForm w = some IsaWitness.Forms.Impl.Forms.AddSubImm.Adds.form)
    (enc : IsaWitness.Forms.Impl.Forms.AddSubImm.Adds.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat (addSubImmU false x (projRegs s)).1
        (addSubImmU false x (projRegs s)).2 :=
  regForm r g _ IsaWitness.Forms.Impl.Forms.AddSubImm.Adds.data rfl cf _ _ _
    (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult true false x)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint true x) x enc
    (btiCases_shape _ _ _ x _ _ _ (addSubImm_prog true false x) Rat)
    (addSubImm_hW true false x) x.Rd.toNat (fun u => (addSubImmU false x u).1)
    (addSubImm_hWg true false x) (fun u => (addSubImmU false x u).2)
    (addSubImm_hWf false x) (addSubImm_hK true false x (Or.inr rfl)) (addSubImm_hWx true false x)

theorem addsShift {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)
    (cf : classifyForm w = some IsaWitness.Forms.Impl.Forms.AddSubShift.Adds.form)
    (enc : IsaWitness.Forms.Impl.Forms.AddSubShift.Adds.data.encode x = w)
    (good : IsaWitness.Forms.Impl.Forms.AddSubShift.bad x = false) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (IsaWitness.Forms.Impl.Forms.AddSubShift.result true false x (onGpr (gprVec (projRegs s)))).1
        (IsaWitness.Forms.Impl.Forms.AddSubShift.result true false x (onGpr (gprVec (projRegs s)))).2 :=
  regForm r g _ IsaWitness.Forms.Impl.Forms.AddSubShift.Adds.data rfl cf _ _ _
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult true false x)
    (IsaWitness.Forms.Impl.Forms.AddSubShift.resultFootprint true x) x enc
    (btiCases_shape _ _ _ x _ _ _ (addSub_prog true false x good) Rat)
    (fun r => flagWrite_hW _ _ _ _ r) x.Rd.toNat
    (fun u => (IsaWitness.Forms.Impl.Forms.AddSubShift.result true false x (onGpr (gprVec u))).1)
    (hWg_of_gpr _ _ (fun g => (IsaWitness.Forms.Impl.Forms.AddSubShift.result true false x (onGpr g)).1)
      (addSub_hWgA true false x))
    (fun u => (IsaWitness.Forms.Impl.Forms.AddSubShift.result true false x (onGpr (gprVec u))).2)
    (addSub_hWf false x)
    (fun r => flagWrite_kept _ _ _ _ r) (addSub_hWx true false x)

end CertiFFI.Card.Walk
end
