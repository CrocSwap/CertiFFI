/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.EnvelopePre
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.EnvelopeLoop
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.EnvelopeAccess

/-! The only call in the envelope. On return, preserve the outer
slots and output bytes through the generated stack scrub. -/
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

structure Program (E : Env) (base ec scalar : BitVec 64) (tab : Inner.Table) (c : Call) : Prop where
  image : Image E base
  link : ∃ imm, Link E (pcAt base 7) (Gen.CtEcdsaSignInnerBlocks.pcAt ec 0) imm
  inner : Inner.Program E ec scalar (c.inner base) tab
  ret : E.code (pcAt base 40) (Gen.CtEcdsaSignEnvelope.words 40)

variable {E : Env} {base ec scalar : BitVec 64} {tab : Inner.Table} {c : Call}
  {t u : StateSnap}

theorem invoke (pr : Program E base ec scalar tab c) (a : Start E c)
    (valid : Inner.Key.Valid (c.inner base)) (bodies : Inner.Bodies E ec (c.inner base)) :
    Contract E (pcAt base 7) (pcAt base 8) (atSnap c.s₀ (c.plain base))
      (holds c.s₀ (Inner.Post (c.inner base))) := by
  have lr : (c.inner base).init.g[30] = pcAt base 8 := by
    simp [Call.inner,linked,pcAt]; bv_omega
  have resume := pr.image.code.1 8 (by decide +kernel)
  have low := pr.image.low 8 (by decide)
  rw [← lr] at resume low
  have run := Inner.returns pr.inner (innerStart base a) (permissions base a)
    valid bodies resume low
  obtain ⟨imm,bl⟩ := pr.link
  have eq : pcAt base 8 = pcAt base 7 + 4#64 := by unfold pcAt; bv_omega
  rw [lr,eq] at run
  rw [eq]
  exact Walk.OpStep.call pr.image.good pr.image.det bl
    (pr.inner.image.code.1 0 (by decide +kernel)) (pr.inner.image.low 0 (by decide)) run

structure Clean (c : Call) (u : StateSnap) : Prop where
  sp : u.sp = c.bottom
  regs : ∀ j : Fin 31, 19 ≤ j.val → j.val ≤ 28 → u.g[j.val] = c.init.g[j.val]
  saved : Saved c.sp c.init.g[29] c.init.g[30] c.init.dit u.V
  clear : ∀ i, i < 4096 → u.V (c.bottom + BitVec.ofNat 64 i) = some 0#8
  frame : ∀ q, c.outside q → 65 ≤ (q - c.init.g[0]).toNat → u.V q = c.init.V q
  output : ∃ b : CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Bytes 65,
    SHA.Buffer u.V c.init.g[0] b ∧ Finish c.es c.a u.g[0] b

theorem savedAway (a : Start E c) {i : Nat} (hi : i < 24) :
    65 ≤ (c.sp + BitVec.ofNat 64 i - c.init.g[0]).toNat := by
  apply Classical.byContradiction
  intro bad
  have sep := a.dstSep _ (Nat.lt_of_not_ge bad)
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,show c.init.g[0] + (c.sp + BitVec.ofNat 64 i -
    c.init.g[0]) = c.sp + BitVec.ofNat 64 i by bv_omega] at sep
  have hp := outsideTop sep
  rw [BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at hp
  omega

theorem clean (a : Start E c) (h : Inner.Post (c.inner base) t) (l : Loop t 256 u) :
    Clean c u := by
  have sp : bot t = c.bottom := congrArg (· - 4096#64) (h.sp.trans (innerSp base c))
  have dst : (c.inner base).dst = c.init.g[0] := innerArg base c 0 (by decide) (by decide) (by decide)
  refine ⟨l.stack.trans sp,?_,?_,?_,?_,?_⟩
  · intro j low hi
    exact (l.saved j (by omega) (by omega)).trans
      ((h.regs j low).trans (innerArg base c j (by omega) (by omega) (by omega)))
  · refine ⟨c.init.V,?_⟩
    intro j hj
    have far : 4096 ≤ (c.sp + BitVec.ofNat 64 j - c.bottom).toNat := by
      unfold Call.bottom
      simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
      omega
    rw [l.frame _ (by rw [sp]; exact far),h.frame _ _ _,innerFrame]
    · unfold Inner.Call.outside; rw [innerSp]; exact far
    · rw [dst]; exact savedAway a hj
  · rw [← sp]; exact l.clear
  · intro q far away
    rw [l.frame _ (by rw [sp]; exact Nat.le_trans (by decide : 4096 ≤ 4128) far),
      h.frame _ (outsideInner base far) (by rw [dst]; exact away)]
    exact innerSame base far
  · obtain ⟨b,buf,res⟩ := h.output
    rw [dst] at buf
    refine ⟨b,?_,?_⟩
    · intro j
      rw [l.frame _ (by rw [sp]; exact Nat.le_trans (by decide : 4096 ≤ 4128) (a.dstSep j.val j.isLt))]
      exact buf j
    · rw [show u.g[0] = t.g[0] from l.saved 0 (by decide) (by decide)]
      exact res

theorem body (pr : Program E base ec scalar tab c) (a : Start E c)
    (valid : Inner.Key.Valid (c.inner base)) (bodies : Inner.Bodies E ec (c.inner base)) :
    Contract E (pcAt base 7) (pcAt base 14) (atSnap c.s₀ (c.plain base))
      (holds c.s₀ (Clean c)) := by
  refine Contract.seq (invoke pr a valid bodies) ?_
  apply fromHolds
  intro v h
  have budget : Walk.CalleeFrame.ByteBudget E c.s₀ (bot v) 4096 := by
    unfold bot
    rw [h.sp,innerSp]
    change Walk.CalleeFrame.ByteBudget E c.s₀ c.bottom 4096
    simpa only [Nat.mul_zero,BitVec.add_zero] using a.stack.slice 0 4096 (by decide)
  refine Contract.conseq (fun _ p => p) (scrub pr.image budget) ?_
  rintro z ⟨w,l,hw⟩
  exact ⟨w,clean a h l,hw⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Envelope
end
