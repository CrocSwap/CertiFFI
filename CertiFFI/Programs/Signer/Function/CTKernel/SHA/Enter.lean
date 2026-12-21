/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.MaskRegion
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Front

/-! The HMAC prologue and the first 32 bytes of the inner pad. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtHmacSha256Blocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {E : Env} {s₀ : State} {base : BitVec 64}

theorem Front.Saved.transfer {v w : Walk.Bytes} {p : BitVec 64} {g : Vector (BitVec 64) 31}
    (saved : Front.Saved s₀ v p g)
    (frame : ∀ j, 208 ≤ j → j < 304 → w (p + BitVec.ofNat 64 j) = v (p + BitVec.ofNat 64 j)) :
    Front.Saved s₀ w p g := by
  have read (i : Nat) (lo : 208 ≤ i) (hi : i ≤ 288) (d : BitVec 128)
      (h : ReadOK s₀ v (p + BitVec.ofNat 64 i) 16 d) :
      ReadOK s₀ w (p + BitVec.ofNat 64 i) 16 d := by
    refine ⟨?_, h.normal, h.low⟩
    intro j hj
    refine Eq.trans ?_ (h.bytes j hj)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact frame _ (by omega) (by omega)
  exact ⟨read 208 (by decide) (by decide) _ saved.pair29,
    read 224 (by decide) (by decide) _ saved.pair28,
    read 240 (by decide) (by decide) _ saved.pair26,
    read 256 (by decide) (by decide) _ saved.pair24,
    read 272 (by decide) (by decide) _ saved.pair22,
    read 288 (by decide) (by decide) _ saved.pair20⟩

def stack (init : StateSnap) := init.sp - 304#64

structure Entered (s₀ : State) (init : StateSnap) (key : Bytes 32) (t : StateSnap) : Prop where
  sp : t.sp = stack init
  fp : t.g[29] = stack init + 208#64
  dst : t.g[19] = init.g[0]
  keyPtr : t.g[20] = init.g[1]
  len : low t.g[21] = low init.g[3]
  msg : t.g[22] = init.g[2]
  cursor : Copy.Cursor init.g[1] (stack init + 72#64) key 0x36 32 t.V t.g[11] t.g[8] t.g[9]
  saved : Front.Saved s₀ t.V (stack init) init.g
  frame : ∀ q : BitVec 64, 304 ≤ (q - stack init).toNat → t.V q = init.V q

def front (base : BitVec 64) (init : StateSnap) :=
  block0_out base init.g init.sp init.fl init.V

variable {init : StateSnap} {key : Bytes 32}

theorem entered (slots : Front.Slots E s₀ (stack init)) {t : StateSnap}
    (h : Mask.Progress false (front base init) key 32 t) : Entered s₀ init key t := by
  obtain ⟨sp,src,dst,k,n,msg⟩ := Front.arguments base init.g init.sp init.fl init.V
  obtain ⟨buf,_,_,fp⟩ := Front.setup base init.g init.sp init.fl init.V
  rw [sp] at buf fp
  change (front base init).g[8] = stack init + 72#64 at buf
  refine ⟨h.stack.trans sp, (h.saved 29 (by decide) (by simp)).trans fp,
    (h.saved 19 (by decide) (by simp)).trans dst, (h.saved 20 (by decide) (by simp)).trans k,
    (congrArg low (h.saved 21 (by decide) (by simp))).trans n,
    (h.saved 22 (by decide) (by simp)).trans msg, ?_, ?_, ?_⟩
  · rw [← buf, ← src]
    exact h.cursor
  · apply (Front.saved base init.g init.sp init.fl init.V slots).transfer
    intro j lo hi
    apply h.memory
    intro i
    rw [buf]
    intro e
    have eq := congrArg BitVec.toNat e
    simp only [stack, BitVec.toNat_add, BitVec.toNat_ofNat] at eq
    omega
  · intro q outside
    refine (h.memory q ?_).trans (Front.frame base init.g init.sp init.fl init.V q ?_)
    · intro i
      rw [buf]
      intro e
      rw [e] at outside
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at outside
      omega
    · unfold stack at outside
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at outside ⊢
      omega

theorem enter (im : Image E base) (slots : Front.Slots E s₀ (stack init))
    (input : Buffer init.V init.g[1] key)
    (sep : ∀ i : Fin 32, 304 ≤ (init.g[1] + BitVec.ofNat 64 i.val - stack init).toNat)
    (a : Copy.Access E s₀ init.g[1] (stack init + 72#64) 32) :
    Contract E (pcAt base 0) (pcAt base 21)
      (atSnap s₀ init) (holds s₀ (Entered s₀ init key)) := by
  obtain ⟨sp,src,_⟩ := Front.arguments base init.g init.sp init.fl init.V
  obtain ⟨buf,count,m,_⟩ := Front.setup base init.g init.sp init.fl init.V
  rw [sp] at buf
  have src' : Mask.source false (front base init).g = init.g[1] := src
  change (front base init).g[8] = stack init + 72#64 at buf
  rw [← src', ← buf] at a
  refine Contract.seq (establish (block0 E im.good im.det s₀ base _ _ _ _ im.code
    (Front.access base init.g init.sp init.fl init.V slots)) ?_)
    (Contract.conseq (fun _ h => h) (Mask.innerLoop im a key) ?_)
  · apply Mask.start
    · rw [src']
      intro i
      refine (Front.frame base init.g init.sp init.fl init.V _ ?_).trans (input i)
      have outside := sep i
      unfold stack at outside
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at outside ⊢
      omega
    · unfold front
      rw [m]
      rfl
    · unfold front
      rw [count]
      rfl
  · intro s h
    obtain ⟨t,post,snap⟩ := h
    exact ⟨t, entered slots post, snap⟩

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
end
