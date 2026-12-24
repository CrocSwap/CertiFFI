/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.WindowFacts

/-! Derive the child's stack and data windows at the live call. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
open CertiFFI.Card.Walk CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Function.CTKernel Shared Shared.FunctionEntry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine OpStep Region
set_option autoImplicit false
set_option maxRecDepth 40000

variable {P : VA → Prop} {E : Env} {s t : State} {p q : VA} {a b n m : Nat}

theorem rodata [Load] (off n a : Nat) (fit : off+n ≤ Load.layout.rodataLen)
    (low : (Load.layout.rodataBase + BitVec.ofNat 64 off).toNat + n ≤ 2^55)
    (aligned : (Load.layout.rodataBase + BitVec.ofNat 64 off).toNat % a = 0) :
    SpanAt scope (Load.layout.rodataBase + BitVec.ofNat 64 off) n a := by
  refine ⟨low,aligned,?_⟩
  intro j hj
  refine .inr ⟨off+j,by omega,?_⟩
  rw [BitVec.add_assoc,← BitVec.ofNat_add]

theorem withinNat (h : SpanAt P p n a) (i : Nat) (fit : i ≤ n) :
    (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by
  have := h.low
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Apart.subwindows (sep : Apart p n q m) (l : SpanAt P p n a) (r : SpanAt P q m b)
    (i j : Nat) {u v : Nat} (left : i + u ≤ n) (right : j + v ≤ m) :
    Apart (p + BitVec.ofNat 64 i) u (q + BitVec.ofNat 64 j) v := by
  unfold Apart at *
  rw [withinNat l i (by omega),withinNat r j (by omega)]
  omega

theorem Apart.localSlots (l : SpanAt P p n a) (i j : Nat) {u v : Nat}
    (left : i + u ≤ n) (right : j + v ≤ n) (sep : i + u ≤ j ∨ j + v ≤ i) :
    Apart (p + BitVec.ofNat 64 i) u (p + BitVec.ofNat 64 j) v := by
  unfold Apart
  rw [withinNat l i (by omega),withinNat l j (by omega)]
  omega

theorem Apart.swap (sep : Apart p n q m) : Apart q m p n := Or.symm sep

theorem Apart.shrink (sep : Apart p n q m) {u v : Nat} (left : u ≤ n) (right : v ≤ m) :
    Apart p u q v := by
  unfold Apart at *
  omega

theorem forwardWrite (write : ∀ j k, j + k ≤ n →
    WriteNormalOK E s (p + BitVec.ofNat 64 j) k)
    (w : Walks (seeReset s) (seeReset t)) (off : Nat) (fit : off + m ≤ n) :
    ∀ j k, j + k ≤ m → WriteNormalOK E t (p + BitVec.ofNat 64 off + BitVec.ofNat 64 j) k := by
  intro j k sub
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact carryWrite (write _ _ (by omega)) w

theorem scalarAt {imm : BitVec 26} (bp : BlPost s t imm) (i : Nat)
    (hi : i < 30) {x : BitVec n} (h : s.regs.gpr[i].extractLsb' 0 n = x) :
    t.regs.gpr[i].extractLsb' 0 n = x := by
  rw [bp.gpr,Vector.getElem_set_ne (by omega),h] <;> omega

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
end
