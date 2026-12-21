/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Front
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Return

/-! The sign_inner frame partitions the 4096-byte budget into 3808 bytes
below SP and 288 bytes of local storage. The saved pairs begin at byte
208. All intermediate call destinations end at or before that boundary. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Start (E : Env) (c : Call) : Prop where
  slots : Slots E c.s₀ c.sp
  aligned : c.sp.toNat % 16 = 0
  key : SHA.Buffer c.init.V c.init.g[1] c.a.sk
  msg : SHA.Buffer c.init.V c.init.g[2] c.a.msg
  data : ∀ d, c.a.nd = some d → SHA.Buffer c.init.V c.init.g[3] d
  flag : low c.init.g[4] ≠ 0#32 ↔ c.a.nd.isSome
  keySep : ∀ i, i < 32 → c.outside (c.init.g[1] + BitVec.ofNat 64 i)
  msgSep : ∀ i, i < 32 → c.outside (c.init.g[2] + BitVec.ofNat 64 i)
  dataSep : c.a.nd.isSome → ∀ i, i < 32 → c.outside (c.init.g[3] + BitVec.ofNat 64 i)
  dstSep : ∀ i, i < 65 → c.outside (c.dst + BitVec.ofNat 64 i)
  write : ∀ i, i < 65 → WriteOK E c.s₀ (c.dst + BitVec.ofNat 64 i) 1

structure Stable (c : Call) (t : StateSnap) : Prop where
  sp : t.sp = c.sp
  dst : t.g[19] = c.dst
  msg : t.g[20] = c.init.g[2]
  key : t.g[21] = c.init.g[1]
  fp : t.g[29] = c.sp + 208#64
  regs : ∀ j : Fin 31, 26 ≤ j.val → j.val < 28 → t.g[j.val] = c.init.g[j.val]
  saved : Saved c.s₀ t.V c.sp c.init.g
  frame : ∀ q, c.outside q → t.V q = c.init.V q

variable {E : Env} {c : Call} {t u : StateSnap}

theorem localByte {j : Nat} (hj : j < 288) :
    ¬ c.outside (c.sp + BitVec.ofNat 64 j) := by
  unfold Call.outside Call.sp
  simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem localBeyond {j : Nat} (hj : j < 288) :
    beyond c.sp (c.sp + BitVec.ofNat 64 j) := by
  unfold beyond
  simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem outsideBeyond {q : BitVec 64} (h : c.outside q) : beyond c.sp q := by
  unfold beyond Call.sp
  rw [show c.init.sp - 288#64 - 3808#64 = c.init.sp - 4096#64 by bv_omega]
  exact Nat.le_trans (by decide : 3808 ≤ 4096) h

theorem outsideAway {q : BitVec 64} (h : c.outside q) {i n : Nat} (endAt : i + n ≤ 288) :
    n ≤ (q - (c.sp + BitVec.ofNat 64 i)).toNat := by
  unfold Call.outside at h
  unfold Call.sp
  simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat] at h ⊢
  omega

theorem Start.destAway (a : Start E c) {j : Nat} (hj : j < 288) :
    65 ≤ (c.sp + BitVec.ofNat 64 j - c.dst).toNat := by
  apply Classical.byContradiction
  intro bad
  have sep := a.dstSep _ (Nat.lt_of_not_ge bad)
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,show c.dst + (c.sp + BitVec.ofNat 64 j - c.dst) =
    c.sp + BitVec.ofNat 64 j by bv_omega] at sep
  exact localByte hj sep

theorem Stable.after (h : Stable c t) (r : Restored t u)
    (mem : ∀ q, beyond t.sp q → 208 ≤ (q - t.sp).toNat → u.V q = t.V q) :
    Stable c u := by
  refine ⟨r.sp.trans h.sp,(r.regs 19 (by decide) (by decide)).trans h.dst,
    (r.regs 20 (by decide) (by decide)).trans h.msg,
    (r.regs 21 (by decide) (by decide)).trans h.key,
    (r.regs 29 (by decide) (by decide)).trans h.fp,?_,?_,?_⟩
  · intro j lo hi
    exact (r.regs j (by omega) (by omega)).trans (h.regs j lo hi)
  · apply h.saved.transfer
    intro j lo hi
    apply mem
    · rw [h.sp]; exact localBeyond hi
    · rw [h.sp,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat]
      omega
  · intro q hq
    refine (mem q ?_ ?_).trans (h.frame q hq)
    · rw [h.sp]; exact outsideBeyond hq
    · rw [h.sp]
      simpa only [BitVec.add_zero] using outsideAway hq (i := 0) (n := 208) (by decide)

theorem Stable.finish (h : Stable c t) (a : Start E c) (v : Verified c.es c.a t u) :
    Exit c u := by
  refine ⟨v.sp.trans h.sp,fun j lo hi => (v.regs j lo hi).trans (h.regs j lo hi),?_,?_,?_⟩
  · apply h.saved.transfer
    intro j _ hi
    exact v.frame _ (by rw [h.sp]; exact localBeyond hi) (by rw [h.dst]; exact a.destAway hi)
  · intro q hq hd
    exact (v.frame q (by rw [h.sp]; exact outsideBeyond hq)
      (by rw [h.dst]; exact hd)).trans (h.frame q hq)
  · obtain ⟨b,buf,done'⟩ := v.output
    exact ⟨b,Eq.mp (congrArg (fun p => SHA.Buffer u.V p b) h.dst) buf,done'⟩

theorem entry (base : BitVec 64) (a : Start E c) :
    Stable c (block0_out base c.init.g c.init.sp c.init.fl c.init.V) := by
  obtain ⟨sp,dst,msg,key,_,_,_,_,fp⟩ :=
    arguments base c.init.g c.init.sp c.init.fl c.init.V
  refine ⟨sp,dst,msg,key,fp,savedReg _ _ _ _ _,saved _ _ _ _ _ a.slots,?_⟩
  intro q hq
  exact frame _ _ _ _ _ q (outsideAway hq (i := 208) (n := 80) (by decide))

theorem Stable.keyBytes (h : Stable c t) (a : Start E c) :
    SHA.Buffer t.V t.g[21] c.a.sk := by
  rw [h.key]
  intro j
  rw [h.frame _ (a.keySep _ j.isLt)]
  exact a.key j

theorem Stable.msgBytes (h : Stable c t) (a : Start E c) :
    SHA.Buffer t.V t.g[20] c.a.msg := by
  rw [h.msg]
  intro j
  rw [h.frame _ (a.msgSep _ j.isLt)]
  exact a.msg j

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
end
