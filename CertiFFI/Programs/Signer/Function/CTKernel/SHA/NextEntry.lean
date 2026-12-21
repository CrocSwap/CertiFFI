/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.NextFront
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.NextCopy
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.HmacSite
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtRfc6979NextRegion

/-! Carry the RFC6979 state and saved caller frame across either retry edge. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Next
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtRfc6979NextBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

structure Image (E : Env) (base : BitVec 64) : Prop where
  good : E.Safe
  det : CodeDet E.code
  code : CodeAt E base
  low : ∀ i, i < Gen.CtRfc6979Next.count → (pcAt base i).toNat < 2 ^ 55

variable {E : Env} {base : BitVec 64}

theorem Image.target (im : Image E base) (j : Nat) (hj : j < Gen.CtRfc6979Next.count)
    {i : Nat} {imm : BitVec 19}
    (off : Walk.Table.destination (BitVec.ofNat 64 (4 * i)) imm =
      BitVec.ofNat 64 (4 * j)) :
    (Walk.Table.destination (pcAt base i) imm).toNat < 2 ^ 55 := by
  unfold pcAt
  rw [bcond_taken_eq _ _ _ _ _ off]
  exact im.low j hj

structure Call where
  s₀ : State
  init : StateSnap
  state : Rfc6979State
  ptr : BitVec 64
  keys : View

def Call.sp (c : Call) := c.init.sp - 96#64
def Call.ref (c : Call) : StateSnap := { c.init with sp := c.sp }
def Call.src (c : Call) := c.init.g[1]
def Call.dst (c : Call) := c.init.g[0]
def Call.beyond (c : Call) (q : BitVec 64) := 704 ≤ (q - (c.sp - 608#64)).toNat

structure Start (E : Env) (c : Call) : Prop where
  slots : Slots E c.s₀ c.sp
  input : Buffer c.init.V c.src (Drbg.pack c.state)
  sep : ∀ i, i < 68 → c.beyond (c.src + BitVec.ofNat 64 i)
  flag : Compression.Normal c.s₀ (c.src + 64#64) 4
  bound : (c.src + 64#64).toNat + 4 ≤ 2 ^ 55
  align : Mem.Store.isAligned (c.src + 64#64) 4 = true

structure Stable (c : Call) (t : StateSnap) : Prop where
  sp : t.sp = c.sp
  src : t.g[19] = c.src
  regs : ∀ i : Fin 31, 22 ≤ i.val → i.val < 29 → t.g[i.val] = c.init.g[i.val]
  saved : Saved c.s₀ t.V c.sp c.init.g
  frame : ∀ q, c.beyond q → 64 ≤ (q - c.src).toNat → 32 ≤ (q - c.dst).toNat →
    t.V q = c.init.V q

structure Live (c : Call) (t : StateSnap) : Prop extends Stable c t where
  dst : t.g[20] = c.dst
  outside : ∀ q, c.beyond q → 64 ≤ (q - c.src).toNat → t.V q = c.init.V q

structure Pair (c : Call) (key val : Bytes 32) (t : StateSnap) : Prop extends Live c t where
  v : Buffer t.V c.src val
  k : Buffer t.V (c.src + 32#64) key

variable {c : Call}

theorem entered (base : BitVec 64) (h : Start E c) :
    Pair c c.state.k c.state.v
      (out base c.init.g c.init.sp c.init.fl c.init.V c.state.retry) := by
  obtain ⟨sp,src,dst⟩ := arguments base c.init.g c.init.sp c.init.fl c.init.V c.state.retry
  have mem (q : BitVec 64) (far : c.beyond q) :
      (out base c.init.g c.init.sp c.init.fl c.init.V c.state.retry).V q = c.init.V q := by
    apply frame
    unfold Call.beyond Call.sp at far
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at far ⊢
    omega
  obtain ⟨v,k,_⟩ := Retry.split_state.mp h.input
  refine ⟨⟨⟨sp,src,savedReg base c.init.g c.init.sp c.init.fl c.init.V c.state.retry,
    saved base c.init.g c.init.sp c.init.fl c.init.V c.state.retry h.slots,
    fun q out _ _ => mem q out⟩,dst,fun q out _ => mem q out⟩,?_,?_⟩
  · intro i
    exact (mem _ (h.sep i.val (by omega))).trans (v i)
  · intro i
    refine (mem _ ?_).trans (k i)
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact h.sep _ (by omega)

theorem enter (im : Image E base) (h : Start E c) :
    Contract E (pcAt base 0) (pcAt base (if c.state.retry then 9 else 27))
      (atSnap c.s₀ c.init) (holds c.s₀ (Pair c c.state.k c.state.v)) := by
  have ok := access base c.init.g c.init.sp c.init.fl c.init.V c.state.retry h.slots
    (Retry.split_state.mp h.input).2.2 h.flag h.bound h.align
  have cond := skip base c.init.g c.init.sp c.init.fl c.init.V c.state.retry
  cases e : c.state.retry
  · exact establish (block0_taken E im.good im.det c.s₀ base _ _ _ _ _ im.code ok
      (im.target 27 (by decide) (by decide +kernel)) (cond.trans (by rw [e]; rfl))) (entered base h)
  · exact establish (block0_fall E im.good im.det c.s₀ base _ _ _ _ _ im.code ok
      (im.target 27 (by decide) (by decide +kernel)) (cond.trans (by rw [e]; rfl))) (entered base h)

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Next
end
