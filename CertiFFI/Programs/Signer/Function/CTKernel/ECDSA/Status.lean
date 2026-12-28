/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Stable

/-! Branch on exactly byte value 1 at the attempt status location, and
decrement the remaining count only on a retry. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes)

theorem statusBit (d : BitVec 8) :
    condHolds 0#4 (b7_fl_38 base g sp fl V d) = (d == 1#8) := by
  have eq := IsaWitness.Release.Export.Walk.Counter.subsImm32 ⟨0,31,8,1,0⟩
    (snapRegs (pcAt base 37) (b7_g_37 base g sp fl V d) sp 0#4) (by decide)
  change (Sail.BitVec.extractLsb (b7_fl_38 base g sp fl V d) 2 2 == 1#1) = _
  unfold b7_fl_38
  rw [eq]
  have rd (r : Vector (BitVec 64) 31) (p : BitVec 64) :
      IsaWitness.Release.Export.KitL1.op64U 8#5 (snapRegs p r sp 0#4) = r[8] := rfl
  simp (disch := decide) [b7_g_37,rd]
  change (BitVec.ofBool ((IsaWitness.Forms.Impl.LdstKit.loadVal 8 32 false d).setWidth 32
    == 1#32) == 1#1) = _
  have val : (IsaWitness.Forms.Impl.LdstKit.loadVal 8 32 false d).setWidth 32 =
      d.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, IsaWitness.Release.Export.KitLoad.loadVal_w_zx (by decide), BitVec.toNat_setWidth]
  rw [val]
  have iff : d.setWidth 32 = 1#32 ↔ d = 1#8 := by
    constructor
    · intro hd
      have e := congrArg BitVec.toNat hd
      rw [BitVec.toNat_setWidth] at e
      apply BitVec.eq_of_toNat_eq
      change d.toNat % 2^32 = 1 at e
      change d.toNat = 1
      omega
    · intro hd; rw [hd]; rfl
  by_cases h : d = 1#8
  · rw [h]; rfl
  · rw [beq_eq_false_iff_ne.mpr (mt iff.mp h),beq_eq_false_iff_ne.mpr h]
    rfl

theorem statusRegs (d : BitVec 8) (i : Fin 31) (lo : 19 ≤ i.val) :
    (block7_out base g sp fl V d).g[i.val] = g[i.val] := by
  simp (disch := omega) [block7_out,b7_g_38,b7_g_37]

theorem countdown (k : Nat) (count : (g[22].setWidth 32).toNat = k+1) :
    (block8_out base g sp fl V).g[22] = BitVec.ofNat 64 k ∧
    condHolds 1#4 (b8_fl_40 base g sp fl V) = (k != 0) := by
  have h := IsaWitness.Release.Export.Walk.Counter.countdown ⟨0,22,22,1,0⟩
    (snapRegs (pcAt base 39) g sp 0#4) k (by decide) rfl count
  constructor
  · simp [block8_out,b8_g_40]
    exact h.1
  · unfold condHolds
    exact IsaWitness.Release.Export.Walk.Counter.branch_ne _ k h.2

theorem countRegs (i : Fin 31) (ne : i.val ≠ 22) :
    (block8_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega) [block8_out,b8_g_40]

variable {c : Call} {t : StateSnap} {E : Env}

theorem statusStable (d : BitVec 8) (h : Stable c t) :
    Stable c (block7_out base t.g t.sp t.fl t.V d) := by
  have rd := statusRegs base t.g t.sp t.fl t.V d
  exact ⟨h.sp,(rd 19 (by decide)).trans h.dst,(rd 20 (by decide)).trans h.msg,
    (rd 21 (by decide)).trans h.key,(rd 29 (by decide)).trans h.fp,
    fun j lo hi => (rd j (by omega)).trans (h.regs j lo hi),h.saved,h.frame⟩

theorem countStable (h : Stable c t) :
    Stable c (block8_out base t.g t.sp t.fl t.V) := by
  have rd := countRegs base t.g t.sp t.fl t.V
  exact ⟨h.sp,(rd 19 (by decide)).trans h.dst,(rd 20 (by decide)).trans h.msg,
    (rd 21 (by decide)).trans h.key,(rd 29 (by decide)).trans h.fp,
    fun j lo hi => (rd j (by omega)).trans (h.regs j lo hi),h.saved,h.frame⟩

theorem statusRead (a : Start E c) (h : Stable c t) {res : Bytes 66}
    (data : SHA.Buffer t.V (c.sp + 4#64) res) :
    Block7Ok E c.s₀ base t.g t.sp t.fl t.V (res.val.get! 0).toBitVec := by
  constructor
  · simp [baseOf,h.sp]
    change ReadOK c.s₀ t.V (c.sp + 4#64) 1 (res.val.get! 0).toBitVec
    constructor
    · intro j hj
      obtain rfl : j = 0 := by omega
      simpa using status data
    · intro j hj
      obtain rfl : j = 0 := by omega
      simpa using a.slots.normal 4 (by decide)
    · have := a.slots.bound
      rw [BitVec.toNat_add,show (4#64).toNat = 4 from rfl]
      omega
  · rw [h.sp]; exact a.slots.stack

theorem statusEq (b : UInt8) :
    condHolds 0#4 (b7_fl_38 base g sp fl V b.toBitVec) = true ↔ b = 1 := by
  rw [statusBit,beq_iff_eq]
  exact ⟨fun h => UInt8.toBitVec_inj.mp h,fun h => by rw [h]; rfl⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
end
