/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignEnvelopeBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.InnerContract

/-! The envelope scrubs 4096 bytes, one pair of zero words per iteration. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Envelope
open CertiFFI.Card Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaSignEnvelopeBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes)

attribute [local simp] block1_out b1_g_10 b1_g_11 b1_sp_9
  block2_out b2_g_12 b2_g_13 b2_V_12

theorem allocate :
    let t := block1_out base g sp fl V
    t.sp = sp - 4096#64 ∧ t.g[1] = t.sp ∧ t.g[2] = 4096#64 := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64]
  refine ⟨rfl,?_,?_⟩
  · change sp - 4096#64 + 0#64 = _
    exact BitVec.add_zero _
  generalize Vector.setIfInBounds _ _ _ = r
  have val (u : Vector (BitVec 64) 31) : Sail.BitVec.zeroExtend
      (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_ORR 31#5
        ((LogicalImm.masks (⟨1,1,52,0,31,2⟩)).get (by decide +kernel)).1 u) 64 = 4096#64 := by
    change Sail.BitVec.zeroExtend (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_ORR 31#5
      ((LogicalImm.masks (⟨1,1,52,0,31,2⟩)).get (by decide +kernel)).1
      (Vector.replicate 31 0)) 64 = _
    decide +kernel
  exact val _

theorem allocateRegs (i : Fin 31) (a : i.val ≠ 1) (b : i.val ≠ 2) :
    (block1_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

theorem wipeRegs (i : Fin 31) (a : i.val ≠ 1) (b : i.val ≠ 2) :
    (block2_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

theorem cursor : (block2_out base g sp fl V).g[1] = g[1] + 16#64 := by
  simp (disch := decide) [baseOf,read64]
  <;> rfl

theorem pair :
    (block2_out base g sp fl V).V = Walk.patch V g[1] 16 (fun _ => 0#8) := by
  simp (disch := decide) [baseOf,read64]
  apply congrArg (Walk.patch V g[1] 16)
  funext j
  have zero : IsaWitness.Forms.Impl.LdstKit.storeData 64 31#5 (IsaWitness.Release.Export.KitL1.onGpr g) = 0#64 := rfl
  rw [zero,show IsaWitness.Release.Export.KitStp.stpLE 0#64 0#64 = 0 by decide +kernel]
  simp

theorem count (k : Nat) (hk : k < 256) (h : g[2] = BitVec.ofNat 64 (16*(k+1))) :
    (block2_out base g sp fl V).g[2] = BitVec.ofNat 64 (16*k) ∧
    condHolds 1#4 (b2_fl_13 base g sp fl V) = (k != 0) := by
  have read (pc : BitVec 64) : IsaWitness.Release.Export.KitL1.op64U 2#5
      (snapRegs pc (b2_g_12 base g sp fl V) sp 0#4) = g[2] := by
    change (b2_g_12 base g sp fl V)[2] = _
    simp
  constructor
  · simp (disch := decide) only [block2_out,b2_g_13,Vector.getElem_setIfInBounds,
      IsaWitness.Release.Export.KitL1.addSubImmU_val64,ite_true]
    change IsaWitness.Release.Export.KitL1.op64U 2#5 _ - 16#64 = _
    rw [read,h]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · unfold condHolds
    apply IsaWitness.Release.Export.Walk.Counter.branch_ne
    change Sail.BitVec.extractLsb (b2_fl_13 base g sp fl V) 2 2 = _
    rw [b2_fl_13,IsaWitness.Release.Export.Walk.Counter.subsImm64 _ _ rfl]
    change BitVec.ofBool (IsaWitness.Release.Export.KitL1.op64U 2#5 _ == 16#64) = _
    rw [read,h]
    by_cases z : k = 0
    · subst k; rfl
    · have ne : BitVec.ofNat 64 (16*(k+1)) ≠ 16#64 := by
        intro eq
        have e := congrArg BitVec.toNat eq
        simp only [BitVec.toNat_ofNat] at e
        omega
      rw [beq_eq_false_iff_ne.mpr ne,beq_eq_false_iff_ne.mpr z]

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Envelope
end
