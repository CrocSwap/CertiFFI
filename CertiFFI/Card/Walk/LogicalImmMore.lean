/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Reg
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame

/-! `ORR` and `EOR` immediate as walker steps (the twins of `LogicalImm.andImm`). -/
open IsaWitness.Release.Export.KitL1 (gprVec hWf_keep hWg_of_gpr logicalImmG logicalImm_hW logicalImm_hWg logicalImm_hWx logicalImm_kept logicalImm_prog userNZCV writeDst_hW)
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

theorem orrImm {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : IsaWitness.Forms.Impl.Forms.MaskImmediate.Fields)
    (cf : classifyForm w = some IsaWitness.Forms.Impl.Forms.LogicalImm.Orr.form)
    (enc : IsaWitness.Forms.Impl.Forms.LogicalImm.Orr.data.encode x = w)
    (noReject : rejectsBeforeBti x = false) (hw : wrongWidth x = false)
    (hm : (masks x).isSome = true) (dst : x.Rd.toNat < 31) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (Sail.BitVec.zeroExtend (logicalImmG .LogicalOp_ORR x.Rn ((masks x).get hm).1 (gprVec (projRegs s))) 64)
        (userNZCV (projRegs s)) :=
  regForm r g _ IsaWitness.Forms.Impl.Forms.LogicalImm.Orr.data rfl cf _ _ _
    (resultRegs .LogicalOp_ORR false x.Rd x.Rn ((masks x).get hm).1)
    (resultFootprint false x.Rd) x enc
    (guardedCases_shape _ _ _ _ x noReject _ _ _ (logicalImm_prog .LogicalOp_ORR false x hw hm) Rat)
    (logicalImm_hW _ _ _ _ _) x.Rd.toNat
    (fun u => Sail.BitVec.zeroExtend (logicalImmG .LogicalOp_ORR x.Rn ((masks x).get hm).1 (gprVec u)) 64)
    (hWg_of_gpr _ _ (fun g => Sail.BitVec.zeroExtend (logicalImmG .LogicalOp_ORR x.Rn ((masks x).get hm).1 g) 64)
      (logicalImm_hWg _ _ _ _ _))
    userNZCV (hWf_keep _ (fun r => by
      unfold resultRegs
      rw [(writeDst_hW _ _ _ _).2.2]
      rfl))
    (logicalImm_kept _ _ _ _ _ (.inl dst)) (logicalImm_hWx _ _ _ _ _)

theorem eorImm {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : IsaWitness.Forms.Impl.Forms.MaskImmediate.Fields)
    (cf : classifyForm w = some IsaWitness.Forms.Impl.Forms.LogicalImm.Eor.form)
    (enc : IsaWitness.Forms.Impl.Forms.LogicalImm.Eor.data.encode x = w)
    (noReject : rejectsBeforeBti x = false) (hw : wrongWidth x = false)
    (hm : (masks x).isSome = true) (dst : x.Rd.toNat < 31) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat
        (Sail.BitVec.zeroExtend (logicalImmG .LogicalOp_EOR x.Rn ((masks x).get hm).1 (gprVec (projRegs s))) 64)
        (userNZCV (projRegs s)) :=
  regForm r g _ IsaWitness.Forms.Impl.Forms.LogicalImm.Eor.data rfl cf _ _ _
    (resultRegs .LogicalOp_EOR false x.Rd x.Rn ((masks x).get hm).1)
    (resultFootprint false x.Rd) x enc
    (guardedCases_shape _ _ _ _ x noReject _ _ _ (logicalImm_prog .LogicalOp_EOR false x hw hm) Rat)
    (logicalImm_hW _ _ _ _ _) x.Rd.toNat
    (fun u => Sail.BitVec.zeroExtend (logicalImmG .LogicalOp_EOR x.Rn ((masks x).get hm).1 (gprVec u)) 64)
    (hWg_of_gpr _ _ (fun g => Sail.BitVec.zeroExtend (logicalImmG .LogicalOp_EOR x.Rn ((masks x).get hm).1 g) 64)
      (logicalImm_hWg _ _ _ _ _))
    userNZCV (hWf_keep _ (fun r => by
      unfold resultRegs
      rw [(writeDst_hW _ _ _ _).2.2]
      rfl))
    (logicalImm_kept _ _ _ _ _ (.inl dst)) (logicalImm_hWx _ _ _ _ _)

end CertiFFI.Card.Walk
end
