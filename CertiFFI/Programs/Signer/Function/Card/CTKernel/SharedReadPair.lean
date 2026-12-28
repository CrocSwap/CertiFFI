/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Retired
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedFacts

open IsaWitness.Release.Export.SvebM1b (pair16)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
open CertiFFI.Card.Walk.OpStep CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
set_option autoImplicit false

/-- The entry has readable, normal memory throughout each data interval,
including the stack. Read the actual bytes without assuming their values. -/
theorem readPair (i : Fin 2) (b : BitVec 64)
    (inside : ∀ j < 16, ctDataScope layout args (b + BitVec.ofNat 64 j)) :
    ∃ lo hi, ReadOK (state i) (el0ReadByte? (seeReset (state i))) b 16 (pair16 lo hi) := by
  have rd (j : Nat) (hj : j < 16) :
      (el0ReadByte? (seeReset (state i)) (b + BitVec.ofNat 64 j)).isSome := by
    rw [reset]
    exact (resident i).read _ (.inr (inside j hj))
  obtain ⟨lo,hi,h⟩ := CT0Decode.pairBytes (f := fun j =>
    el0ReadByte? (seeReset (state i)) (b + BitVec.ofNat 64 j)) rd
  refine ⟨lo,hi,h,fun j hj => (system i).normalData _ (inside j hj) (rd j hj),?_⟩
  have low := (system i).disjoint.low_half _ (.inr (inside 0 (by decide)))
  simp at low
  omega

open CertiFFI.Card.Walk

theorem readStackPair (i : Fin 2) {s : State}
    (walk : Walks (seeReset (state i)) (seeReset s))
    (mem : (seeReset s).mem = (seeReset (state i)).mem)
    (k : Nat) (hk : k < 2) :
    let p := args.sp0 - 4128#64 + BitVec.ofNat 64 (16 * 253)
    ∃ lo hi, ReadOK s (el0ReadByte? (seeReset s)) (p + BitVec.ofNat 64 (16 * k)) 16
      (pair16 lo hi) := by
  let b := args.sp0 - 4128#64 + BitVec.ofNat 64 (16 * 253) + BitVec.ofNat 64 (16 * k)
  have inside (j : Nat) (hj : j < 16) : ctDataScope layout args (b + BitVec.ofNat 64 j) := by
    refine .inr (.inl ⟨16 * 253 + 16 * k + j,by omega,?_⟩)
    unfold b
    simp only [Nat.add_assoc, BitVec.ofNat_add, BitVec.add_assoc]
  obtain ⟨lo,hi,read⟩ := readPair i b inside
  refine ⟨lo,hi,?_,fun j hj => walk.normal (read.normal j hj),read.low⟩
  have cfg {u v : State} (w : Walks u v) (q : BitVec 64) : cfgAt v q = cfgAt u q := by
    induction w with
    | refl => rfl
    | snoc _ hop ih => exact (hop.2 q).trans ih
  intro j hj
  rw [← read.bytes j hj]
  unfold el0ReadByte? memOf
  rw [cfg walk,mem]

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
end
