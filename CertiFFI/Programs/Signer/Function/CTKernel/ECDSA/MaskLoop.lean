/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Mask
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Slices
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignInnerRegion
public import CertiFFI.Card.Walk.Snapshot

/-! Loop invariant for the 65-byte write after verification. The read
precedes the store, so only later source bytes must survive each store. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Mask
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

structure Loop (init : StateSnap) (b : Bytes 65) (ok : Bool) (i : Nat) (t : StateSnap) : Prop where
  stack : t.sp = init.sp
  saved : ∀ j : Fin 31, j.val ≠ 22 → j.val ≠ 19 → j.val ≠ 8 → j.val ≠ 10 →
    t.g[j.val] = init.g[j.val]
  src : t.g[22] = init.g[22] + BitVec.ofNat 64 i
  dst : t.g[19] = init.g[19] + BitVec.ofNat 64 i
  count : (t.g[8].setWidth 32).toNat = 65 - i
  unread : ∀ j : Fin 65, i ≤ j.val →
    t.V (init.g[22] + BitVec.ofNat 64 j.val) = some (byte b j).toBitVec
  written : ∀ j : Fin 65, j.val < i →
    t.V (init.g[19] + BitVec.ofNat 64 j.val) = some (byte (maskBytes ok b) j).toBitVec
  frame : ∀ q, 65 ≤ (q - init.g[19]).toNat → t.V q = init.V q

variable {E : Env} {s₀ : State} {init t : StateSnap} {b : Bytes 65} {ok : Bool} {i : Nat}

theorem start (buf : SHA.Buffer init.V init.g[22] b)
    (count : (init.g[8].setWidth 32).toNat = 65) :
    Loop init b ok 0 init :=
  ⟨rfl, fun _ _ _ _ _ => rfl, (BitVec.add_zero _).symm, (BitVec.add_zero _).symm,
    count, fun j _ => buf j, fun _ h => by omega, fun _ _ => rfl⟩

theorem advance (base : BitVec 64) (hi : i < 65) (h : Loop init b ok i t)
    (a : SHA.Copy.Access E s₀ init.g[22] init.g[19] 65)
    (m : lowByte (low init.g[9]) = if ok then 255#8 else 0#8) :
    let d := (byte b ⟨i,hi⟩).toBitVec
    Block12Ok E s₀ base t.g t.sp t.fl t.V d ∧
    Loop init b ok (i+1) (block12_out base t.g t.sp t.fl t.V d) ∧
    condHolds 1#4 (b12_fl_117 base t.g t.sp t.fl t.V d) = ((64 - i) != 0) := by
  let d := (byte b ⟨i,hi⟩).toBitVec
  have rd : ReadOK s₀ t.V t.g[22] 1 d := by
    rw [h.src]
    refine ⟨?_,?_,?_⟩
    · intro j hj
      obtain rfl : j = 0 := by omega
      simpa [d] using h.unread ⟨i,hi⟩ (Nat.le_refl _)
    · intro j hj
      obtain rfl : j = 0 := by omega
      simpa using a.normal i hi
    · have := a.low
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  obtain ⟨cnt,flag⟩ := counter base t.g t.sp t.fl t.V d (64 - i) (by have := h.count; omega)
  have pos := cursors base t.g t.sp t.fl t.V d
  have st := store base t.g t.sp t.fl t.V d
  rw [h.dst, show t.g[9] = init.g[9] from h.saved 9 (by decide) (by decide)
    (by decide) (by decide), m, show d = (byte b ⟨i,hi⟩).toBitVec from rfl, ← mask_byte] at st
  refine ⟨access _ _ _ _ _ _ rd (by rw [h.dst]; exact a.write i hi), ?_, flag⟩
  refine ⟨h.stack, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j p q r s
    exact (preserved base t.g t.sp t.fl t.V d j p q r s).trans (h.saved j p q r s)
  · rw [pos.1,h.src,BitVec.add_assoc,← BitVec.ofNat_add]
  · rw [pos.2,h.dst,BitVec.add_assoc,← BitVec.ofNat_add]
  · rw [cnt,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  · intro j hj
    rw [st,SHA.Copy.put_other _ _ (a.safe ⟨i,hi⟩ j hj)]
    exact h.unread j (by omega)
  · intro j hj
    rw [st]
    by_cases e : j.val = i
    · subst i
      exact SHA.Copy.put_same _ _ _
    · have ne : init.g[19] + BitVec.ofNat 64 j.val ≠ init.g[19] + BitVec.ofNat 64 i := by
        intro eq
        have val := congrArg BitVec.toNat eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at val
        omega
      rw [SHA.Copy.put_other _ _ ne]
      exact h.written j (by omega)
  · intro q hq
    have ne : q ≠ init.g[19] + BitVec.ofNat 64 i := by
      intro eq
      rw [eq,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at hq
      omega
    rw [st,SHA.Copy.put_other _ _ ne]
    exact h.frame q hq

theorem copy {base : BitVec 64} (good : E.Safe) (det : CodeDet E.code)
    (code : CodeAt E base) (small : (pcAt base 116).toNat < 2 ^ 55)
    (a : SHA.Copy.Access E s₀ init.g[22] init.g[19] 65)
    (m : lowByte (low init.g[9]) = if ok then 255#8 else 0#8) :
    Contract E (pcAt base 116) (pcAt base 122)
      (holds s₀ (Loop init b ok 0)) (holds s₀ (Loop init b ok 65)) := by
  refine Gen.CtEcdsaSignInnerRegion.loop1_dowhile E base 64
    (fun k => holds s₀ (Loop init b ok (64 - k))) _ ?_ ?_
  · intro k hk
    apply fromHolds
    rintro ⟨g,sp,fl,V⟩ h
    let j : Fin 65 := ⟨64 - (k+1),by omega⟩
    obtain ⟨valid,post,flag⟩ := advance base j.isLt h a m
    rw [show 64 - k = j.val+1 by dsimp [j]; omega]
    refine establish (block12_taken E good det s₀ base g sp fl V (byte b j).toBitVec
      code valid ?_ ?_) post
    · unfold pcAt
      rw [bcond_taken_eq _ _ _ 116 _ (by decide +kernel)]
      exact small
    · exact flag.trans (by simp [j]; omega)
  · apply fromHolds
    rintro ⟨g,sp,fl,V⟩ h
    obtain ⟨valid,post,flag⟩ := advance base (by decide : 64 < 65) h a m
    refine establish (block12_fall E good det s₀ base g sp fl V (byte b 64).toBitVec
      code valid ?_ flag) post
    unfold pcAt
    rw [bcond_taken_eq _ _ _ 116 _ (by decide +kernel)]
    exact small

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Mask
end
