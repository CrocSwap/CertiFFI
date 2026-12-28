/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Reg
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame

open IsaWitness.Release.Export.KitL1 (gprVec hWf_keep hWg_of_gpr logicalImmG logicalImm_hW logicalImm_hWf logicalImm_hWg logicalImm_hWx logicalImm_kept logicalImm_prog userNZCV writeDst_hW)
open IsaWitness.Release.Export.SvebM1b (guardedCases_shape)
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
open IsaWitness.Forms.Impl.Forms.LogicalImm

theorem andImm {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : IsaWitness.Forms.Impl.Forms.MaskImmediate.Fields)
    (cf : classifyForm w = some IsaWitness.Forms.Impl.Forms.LogicalImm.And.form)
    (enc : IsaWitness.Forms.Impl.Forms.LogicalImm.And.data.encode x = w)
    (noReject : rejectsBeforeBti x = false) (hw : wrongWidth x = false)
    (hm : (masks x).isSome = true) (dst : x.Rd.toNat < 31) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (Sail.BitVec.zeroExtend (logicalImmG .LogicalOp_AND x.Rn ((masks x).get hm).1 (gprVec (projRegs s))) 64)
        (userNZCV (projRegs s)) :=
  regForm r g _ IsaWitness.Forms.Impl.Forms.LogicalImm.And.data rfl cf _ _ _
    (resultRegs .LogicalOp_AND false x.Rd x.Rn ((masks x).get hm).1)
    (resultFootprint false x.Rd) x enc
    (guardedCases_shape _ _ _ _ x noReject _ _ _ (logicalImm_prog .LogicalOp_AND false x hw hm) Rat)
    (logicalImm_hW _ _ _ _ _) x.Rd.toNat
    (fun u => Sail.BitVec.zeroExtend (logicalImmG .LogicalOp_AND x.Rn ((masks x).get hm).1 (gprVec u)) 64)
    (hWg_of_gpr _ _ (fun g => Sail.BitVec.zeroExtend (logicalImmG .LogicalOp_AND x.Rn ((masks x).get hm).1 g) 64)
      (logicalImm_hWg _ _ _ _ _))
    userNZCV (hWf_keep _ (fun r => by
      unfold resultRegs
      rw [(writeDst_hW _ _ _ _).2.2]
      rfl))
    (logicalImm_kept _ _ _ _ _ (.inl dst)) (logicalImm_hWx _ _ _ _ _)

theorem andsImm {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : IsaWitness.Forms.Impl.Forms.MaskImmediate.Fields)
    (cf : classifyForm w = some IsaWitness.Forms.Impl.Forms.LogicalImm.Ands.form)
    (enc : IsaWitness.Forms.Impl.Forms.LogicalImm.Ands.data.encode x = w)
    (noReject : rejectsBeforeBti x = false) (hw : wrongWidth x = false)
    (hm : (masks x).isSome = true) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (Sail.BitVec.zeroExtend (logicalImmG .LogicalOp_AND x.Rn ((masks x).get hm).1 (gprVec (projRegs s))) 64)
        (flags (logicalImmG .LogicalOp_AND x.Rn ((masks x).get hm).1 (gprVec (projRegs s)))) :=
  regForm r g _ IsaWitness.Forms.Impl.Forms.LogicalImm.Ands.data rfl cf _ _ _
    (resultRegs .LogicalOp_AND true x.Rd x.Rn ((masks x).get hm).1)
    (resultFootprint true x.Rd) x enc
    (guardedCases_shape _ _ _ _ x noReject _ _ _ (logicalImm_prog .LogicalOp_AND true x hw hm) Rat)
    (logicalImm_hW _ _ _ _ _) x.Rd.toNat
    (fun u => Sail.BitVec.zeroExtend (logicalImmG .LogicalOp_AND x.Rn ((masks x).get hm).1 (gprVec u)) 64)
    (hWg_of_gpr _ _ (fun g => Sail.BitVec.zeroExtend (logicalImmG .LogicalOp_AND x.Rn ((masks x).get hm).1 g) 64)
      (logicalImm_hWg _ _ _ _ _))
    (fun u => flags (logicalImmG .LogicalOp_AND x.Rn ((masks x).get hm).1 (gprVec u))) (logicalImm_hWf _ _ _ _)
    (logicalImm_kept _ _ _ _ _ (.inr rfl)) (logicalImm_hWx _ _ _ _ _)
end CertiFFI.Card.Walk
end
