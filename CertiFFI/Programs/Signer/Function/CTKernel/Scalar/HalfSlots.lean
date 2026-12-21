/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.HalfOutput
public import CertiFFI.Card.Walk.ByteBudget

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open IsaWitness.Std (State)
set_option autoImplicit false

variable {E : Env} {s : State} {sp : BitVec 64} {size : Nat}

/-- Each pair store is aligned to one limb. The two stores need not be
aligned to a pair boundary in the caller's frame. -/
theorem HalfOutput.ofBudget (b : CalleeFrame.ByteBudget E s sp size)
    (i : Nat) (fit : 8 * i + 32 ≤ size) :
    HalfOutput E s (sp + BitVec.ofNat 64 (8 * i)) := by
  have lo := b.write (8 * i) 16 (by omega)
  have hi := b.write (8 * (i + 2)) 16 (by omega)
  have al := b.toStackBudget.align8_at (i + 2)
  have eq : sp + BitVec.ofNat 64 (8 * (i + 2)) = sp + BitVec.ofNat 64 (8 * i) + 16#64 := by
    rw [show 8 * (i + 2) = 8 * i + 16 by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
  rw [eq] at hi al
  exact ⟨lo.access,hi.access,lo.normal,hi.normal,b.toStackBudget.align8_at i,al,lo.inW,hi.inW⟩

/-- The two output pointers of the signing attempt's negation and
conditional move, respectively, in the 496-byte local frame. -/
theorem attemptHalfOutputs (b : CalleeFrame.ByteBudget E s sp 496) :
    HalfOutput E s (sp + 200#64) ∧ HalfOutput E s (sp + 232#64) :=
  ⟨HalfOutput.ofBudget b 25 (by decide), HalfOutput.ofBudget b 29 (by decide)⟩

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar
end
