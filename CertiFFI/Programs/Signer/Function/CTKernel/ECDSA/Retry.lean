/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Status
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Zero

/-! The loop counter includes the current attempt. After failure we
either carry the updated DRBG state to the next index or produce the
same zero result as the invalid-key exit. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

structure Round (c : Call) (i : Nat) (t : StateSnap) : Prop extends Stable c t where
  keyOK : c.es.secretValid c.a.sk = true
  count : (t.g[22].setWidth 32).toNat = 256 - i
  state : SHA.Buffer t.V (c.sp + 140#64) (Drbg.pack (c.a.state i))

structure Tried (c : Call) (i : Nat) (t : StateSnap) : Prop extends Stable c t where
  keyOK : c.es.secretValid c.a.sk = true
  count : (t.g[22].setWidth 32).toNat = 256 - i
  state : SHA.Buffer t.V (c.sp + 140#64) (Drbg.pack (c.a.state (i+1)))
  result : ∃ res : Bytes 66, SHA.Buffer t.V (c.sp + 4#64) res ∧
    (res.val.get! 0 = 1 → c.es.attemptValid c.a.ctx c.a.sk c.a.msg (c.a.nonce i)
      (payload65Of66 res))

variable {E : Env} {base : BitVec 64} {c : Call} {i : Nat} {t : StateSnap}

theorem branchLow (im : Image E base) (j : Nat) (hj : j < Gen.CtEcdsaSignInner.count)
    {x : Nat} {imm : BitVec 19}
    (off : Walk.Table.destination (BitVec.ofNat 64 (4 * x)) imm =
      BitVec.ofNat 64 (4 * j)) :
    (Walk.Table.destination (pcAt base x) imm).toNat < 2 ^ 55 := by
  unfold pcAt
  rw [bcond_taken_eq _ _ _ j _ off]
  exact im.low j hj

theorem fail (im : Image E base) (a : Start E c) (h : Stable c t) :
    Contract E (pcAt base 41) (pcAt base 122) (atSnap c.s₀ t) (holds c.s₀ (Exit c)) := by
  have run := Zero.failure base im c.es c.a t (by rw [h.dst]; exact a.write)
  refine Contract.conseq (fun _ p => p) run ?_
  rintro z ⟨u,v,hu⟩
  exact ⟨u,h.finish a v,hu⟩

theorem retry (im : Image E base) (a : Start E c) (hi : i < 256) (h : Tried c i t)
    (more : i+1 < 256 → Contract E (pcAt base 28) (pcAt base 122)
      (holds c.s₀ (Round c (i+1))) (holds c.s₀ (Exit c))) :
    Contract E (pcAt base 39) (pcAt base 122) (atSnap c.s₀ t) (holds c.s₀ (Exit c)) := by
  obtain ⟨cnt,flag⟩ := countdown base t.g t.sp t.fl t.V (255 - i) (by have := h.count; omega)
  have st := countStable base h.toStable
  by_cases yes : i+1 < 256
  · have post : Round c (i+1) (block8_out base t.g t.sp t.fl t.V) := by
      refine ⟨st,h.keyOK,?_,h.state⟩
      rw [cnt,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
      omega
    refine Contract.seq (establish (block8_taken E im.good im.det c.s₀ base t.g t.sp t.fl t.V
      im.code ⟨trivial⟩ (branchLow im 28 (by decide) (by decide +kernel)) ?_) post) (more yes)
    exact flag.trans (by simp; omega)
  · refine Contract.seq (block8_fall E im.good im.det c.s₀ base t.g t.sp t.fl t.V
      im.code ⟨trivial⟩ (branchLow im 28 (by decide) (by decide +kernel)) ?_) (fail im a st)
    exact flag.trans (by rw [show 255 - i = 0 by omega]; rfl)

/-- The taken edge retains the same candidate and the exact state at
word 108. On the fall-through edge the counter has not yet changed. -/
theorem checkStatus (im : Image E base) (a : Start E c) (hi : i < 256)
    (accepted : ∀ u : StateSnap, Stable c u → c.es.secretValid c.a.sk = true →
      ∀ b : Bytes 65, SHA.Buffer u.V (c.sp + 5#64) b →
        c.es.attemptValid c.a.ctx c.a.sk c.a.msg (c.a.nonce i) b →
        Contract E (pcAt base 108) (pcAt base 122) (atSnap c.s₀ u) (holds c.s₀ (Exit c)))
    (more : i+1 < 256 → Contract E (pcAt base 28) (pcAt base 122)
      (holds c.s₀ (Round c (i+1))) (holds c.s₀ (Exit c))) :
    Contract E (pcAt base 36) (pcAt base 122)
      (holds c.s₀ (Tried c i)) (holds c.s₀ (Exit c)) := by
  apply fromHolds
  intro v h
  obtain ⟨res,buf,sound⟩ := h.result
  let d := (res.val.get! 0).toBitVec
  have rd := statusRead base a h.toStable buf
  have iff := statusEq base v.g v.sp v.fl v.V (res.val.get! 0)
  have st := statusStable base d h.toStable
  by_cases yes : res.val.get! 0 = 1
  · have out := payload buf
    rw [BitVec.add_assoc,show 4#64 + 1#64 = 5#64 by decide] at out
    exact Contract.seq (block7_taken E im.good im.det c.s₀ base v.g v.sp v.fl v.V d
      im.code rd (branchLow im 108 (by decide) (by decide +kernel)) (iff.mpr yes))
      (accepted _ st h.keyOK _ out (sound yes))
  · have post : Tried c i (block7_out base v.g v.sp v.fl v.V d) := by
      refine ⟨st,h.keyOK,?_,h.state,h.result⟩
      rw [show (block7_out base v.g v.sp v.fl v.V d).g[22] = v.g[22] from
        statusRegs base v.g v.sp v.fl v.V d 22 (by decide)]
      exact h.count
    exact Contract.seq (block7_fall E im.good im.det c.s₀ base v.g v.sp v.fl v.V d
      im.code rd (branchLow im 108 (by decide) (by decide +kernel))
      (Bool.eq_false_iff.mpr (mt iff.mp yes))) (retry im a hi post more)

/-- A successful status exits before the counter latch. Induct over the
remaining attempts to compose the two different exits without replay. -/
theorem rounds (im : Image E base) (a : Start E c)
    (body : ∀ i, i < 256 → Contract E (pcAt base 28) (pcAt base 36)
      (holds c.s₀ (Round c i)) (holds c.s₀ (Tried c i)))
    (accepted : ∀ i, i < 256 → ∀ u : StateSnap, Stable c u → c.es.secretValid c.a.sk = true →
      ∀ b : Bytes 65, SHA.Buffer u.V (c.sp + 5#64) b →
        c.es.attemptValid c.a.ctx c.a.sk c.a.msg (c.a.nonce i) b →
        Contract E (pcAt base 108) (pcAt base 122) (atSnap c.s₀ u) (holds c.s₀ (Exit c))) :
    Contract E (pcAt base 28) (pcAt base 122)
      (holds c.s₀ (Round c 0)) (holds c.s₀ (Exit c)) := by
  suffices aux : ∀ n i : Nat, i + n = 256 → i < 256 →
      Contract E (pcAt base 28) (pcAt base 122)
        (holds c.s₀ (Round c i)) (holds c.s₀ (Exit c)) from aux 256 0 rfl (by decide)
  intro n
  induction n with
  | zero => intro i e hi; omega
  | succ n ih =>
    intro i e hi
    exact Contract.seq (body i hi) (checkStatus im a hi (accepted i hi) (ih (i+1) (by omega)))

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
end
