/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.TableBudget

/-! Slice nested byte budgets, derive concrete Jacobian pointer permissions,
and discharge the two Jacobian calls shared by both addition bodies. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine KitMem
set_option autoImplicit false

variable {E : Env} {s t : State} {p sp a : BitVec 64} {n m d f k : Nat}

theorem pointSlot (h : ByteBudget E s p n) (fit : 8*k + m ≤ n) :
    PointRead s (p + BitVec.ofNat 64 (8*k)) m ∧ PointWrite E s (p + BitVec.ofNat 64 (8*k)) m := by
  have low : (p + BitVec.ofNat 64 (8*k)).toNat + m ≤ 2^55 := by
    have := h.low
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  refine ⟨⟨low,?_⟩,⟨low,?_,?_⟩⟩
  · intro i hi
    rw [BitVec.add_assoc,← BitVec.ofNat_add,show 8*k + 32 * i = 8*(k+4 * i) by omega]
    exact (fieldSlot h _ (by omega)).1
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact h.write _ _ (by omega)
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add,show 8*k + 16*j = 8*(k+2*j) by omega]
    exact h.align8_at _

theorem PointRead.carry (h : PointRead s p n) (w : Walks (seeReset s) (seeReset t)) :
    PointRead t p n := ⟨h.low,fun i hi => (h.field i hi).carry w⟩

theorem pointMove (h : ByteBudget E s p n) (fit : 8*k+96 ≤ n)
    (rd : PointRead s a 96) (sep : DisjointRange (p + BitVec.ofNat 64 (8*k)) 96 a 96) :
    MoveBuffers E s (p + BitVec.ofNat 64 (8*k)) a 96 := by
  refine ⟨(pointSlot h fit).1.low,rd.low,Or.inl sep,?_,?_⟩
  · rintro i hi ⟨j,rfl⟩
    rw [BitVec.add_assoc,← BitVec.ofNat_add,show 8*k + 32*j = 8*(k+4*j) by omega]
    exact fieldSlot h _ (by omega)
  · rintro i hi ⟨j,rfl⟩
    exact rd.field j hi

theorem separateSlots (p : BitVec 64) {i j : Nat}
    (ord : j + 96 ≤ i) (fit : i + 96 ≤ 2^64) :
    DisjointRange (p + BitVec.ofNat 64 i) 96 (p + BitVec.ofNat 64 j) 96 := by
  rintro q ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add] at eq
  have hh := congrArg (fun v => (v - p).toNat) eq
  have cancel (x : BitVec 64) : p + x - p = x := by bv_omega
  simp only [cancel,BitVec.toNat_ofNat] at hh
  omega

theorem localOutside (win : StackWindow E s sp f d)
    (fit : k + m ≤ f) {sub : Nat} (le : sub ≤ d) :
    DisjointRange (sp - BitVec.ofNat 64 f + BitVec.ofNat 64 k) m
      (sp - BitVec.ofNat 64 f - BitVec.ofNat 64 sub) sub :=
  fun q hq => win.separate le q (inRange_sub fit hq)

theorem upperBudget (h : ByteBudget E s (sp - BitVec.ofNat 64 n) n)
    (fit : 16*k + m = n) : ByteBudget E s (sp - BitVec.ofNat 64 m) m := by
  subst n
  have sl := h.slice k m (by omega)
  rw [BitVec.ofNat_add,BitVec.add_comm (BitVec.ofNat 64 (16*k)),← BitVec.sub_sub,
    BitVec.sub_add_cancel] at sl
  exact sl

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
