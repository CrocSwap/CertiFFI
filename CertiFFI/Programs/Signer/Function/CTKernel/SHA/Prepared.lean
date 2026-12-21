/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Enter
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitPad

/-! HMAC from entry up to the first compression call. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtHmacSha256Blocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

structure Live (s₀ : State) (init t : StateSnap) : Prop where
  sp : t.sp = stack init
  fp : t.g[29] = stack init + 208#64
  dst : t.g[19] = init.g[0]
  saved : Front.Saved s₀ t.V (stack init) init.g
  outside : ∀ q : BitVec 64, 304 ≤ (q - stack init).toNat → t.V q = init.V q

structure Prepared (s₀ : State) (init : StateSnap) (key : Bytes 32) (t : StateSnap)
    : Prop extends Live s₀ init t where
  keyPtr : t.g[20] = init.g[1]
  len : low t.g[21] = low init.g[3]
  msg : t.g[22] = init.g[2]
  statePtr : t.g[0] = stack init + 8#64
  blockPtr : t.g[1] = stack init + 72#64
  initial : Buffer t.V t.g[0] (Sha.nativeState Sha.initial)
  pad : Buffer t.V t.g[1] (keyBlock key 0x36)

structure Start (E : Env) (s₀ : State) (init : StateSnap) (key : Bytes 32) : Prop where
  slots : Front.Slots E s₀ (stack init)
  input : Buffer init.V init.g[1] key
  sep : ∀ i : Fin 32, 304 ≤ (init.g[1] + BitVec.ofNat 64 i.val - stack init).toNat
  copy : Copy.Access E s₀ init.g[1] (stack init + 72#64) 32
  write : ∀ i : Nat, i = 8 ∨ i = 24 ∨ i = 104 ∨ i = 120 →
    WriteNormalOK E s₀ (stack init + BitVec.ofNat 64 i) 16 ∧
    Mem.Store.isAligned (stack init + BitVec.ofNat 64 i) 8 = true

variable {E : Env} {s₀ : State} {base : BitVec 64} {init : StateSnap} {key : Bytes 32}

private theorem combine {t u : StateSnap} (h : Entered s₀ init key t)
    (sp : u.sp = t.sp)
    (reg : ∀ i : Fin 31, 10 ≤ i.val → u.g[i.val] = t.g[i.val])
    (args : u.g[0] = t.sp + 8#64 ∧ u.g[1] = t.sp + 72#64)
    (same : ∀ q : BitVec 64, 32 ≤ (q - (t.sp + 8#64)).toNat →
      32 ≤ (q - (t.sp + 104#64)).toNat → u.V q = t.V q)
    (iv : Buffer u.V (t.sp + 8#64) (Sha.nativeState Sha.initial))
    (buf : Buffer u.V (t.sp + 72#64) (keyBlock key 0x36)) :
    Prepared s₀ init key u := by
  obtain ⟨state,block⟩ := args
  refine ⟨⟨sp.trans h.sp, (reg 29 (by decide)).trans h.fp, (reg 19 (by decide)).trans h.dst, ?_, ?_⟩,
    (reg 20 (by decide)).trans h.keyPtr, (congrArg low (reg 21 (by decide))).trans h.len,
    (reg 22 (by decide)).trans h.msg, state.trans (by rw [h.sp]), block.trans (by rw [h.sp]), ?_, ?_⟩
  · apply h.saved.transfer
    intro j lo hi
    apply same
    all_goals
      rw [h.sp]
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
  · intro q outside
    refine (same q ?_ ?_).trans (h.frame q outside)
    all_goals
      rw [h.sp]
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at outside ⊢
      omega
  · rw [state]
    exact iv
  · rw [block]
    exact buf

theorem prepare (base : BitVec 64) {t : StateSnap} (h : Entered s₀ init key t) :
    Prepared s₀ init key (block2_out base t.g t.sp t.fl t.V) := by
  have cur := h.cursor.progress
  rw [← h.sp] at cur
  exact combine (u := block2_out base t.g t.sp t.fl t.V) h
    (InitPad.sp_eq base t.g t.sp t.fl t.V) (InitPad.untouched base t.g t.sp t.fl t.V)
    (InitPad.args base t.g t.sp t.fl t.V) (InitPad.frame base t.g t.sp t.fl t.V)
    (InitPad.initial base t.g t.sp t.fl t.V) (InitPad.pad base t.g t.sp t.fl t.V cur)

theorem prepared (im : Image E base) (h : Start E s₀ init key) :
    Contract E (pcAt base 0) (pcAt base 45)
      (atSnap s₀ init) (holds s₀ (Prepared s₀ init key)) := by
  refine Contract.seq (enter im h.slots h.input h.sep h.copy) ?_
  apply fromHolds
  intro t post
  refine establish (block2 E im.good im.det s₀ base t.g t.sp t.fl t.V im.code
    (InitPad.access _ _ _ _ _ ?_ ?_)) (prepare base post)
  · rw [post.sp]
    exact h.slots.stack
  · rw [post.sp]
    exact h.write

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
end
