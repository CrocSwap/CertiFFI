/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LocalValues
public import CertiFFI.Card.Walk.ByteBudget
public import CertiFFI.Card.Interrupt.SpanAt

/-! An indexed stack access needs a live frame and a byte grant. The grant
alone supplies no data. Reads use the prefix built by the actual writes. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.LocalArray
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Interrupt
open IsaWitness.Std
open Saved (Word)
set_option autoImplicit false

variable {E : Env} {s : State} {sp : Word} {depth cap k : Nat}
  {P : Word → Prop} {V : Bytes} {f : Nat → Word}

theorem scaledSlot (sp r : Word) (depth : Nat) :
    base sp depth + (r <<< (3 : Nat)) = slot sp depth r.toNat := by
  unfold slot
  apply congrArg (fun x => base sp depth + x)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mul_comm]

theorem slotGrant (grant : ByteBudget E s (base sp depth) depth)
    (cover : ∀ j < depth, P (base sp depth + BitVec.ofNat 64 j))
    (fit : 8 * k + 8 ≤ depth) :
    SpanAt P (slot sp depth k) 8 8 ∧ WriteNormalOK E s (slot sp depth k) 8 := by
  have wr := grant.write (8 * k) 8 fit
  refine ⟨⟨wr.access.low, ?_, ?_⟩, wr⟩
  · exact beq_iff_eq.mp (grant.toStackBudget.align8_at k)
  · intro j hj
    rw [slot, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact cover _ (by omega)

theorem Live.readGrant (live : Live V sp depth depth cap (prefixValues f k))
    (grant : ByteBudget E s (base sp depth) depth)
    (cover : ∀ j < depth, P (base sp depth + BitVec.ofNat 64 j))
    (r : Word) (hi : r.toNat < k) :
    SpanAt P (base sp depth + (r <<< (3 : Nat))) 8 8 ∧
    ReadOK s V (base sp depth + (r <<< (3 : Nat))) 8 (f r.toNat) := by
  have bound := live.bound
  rw [prefixLength] at bound
  have fits := live.fits
  have facts := slotGrant (k := r.toNat) grant cover (by omega)
  rw [← scaledSlot] at facts
  exact ⟨facts.1, live.readPrefix r hi, facts.2.normal, facts.2.access.low⟩

end CertiFFI.Card.Entry.CallSafety.LocalArray
end
