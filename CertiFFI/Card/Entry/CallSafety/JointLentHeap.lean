/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointLentRules
import CertiFFI.Card.Entry.CallSafety.JointToldRules
/-! Lent memory beside a helper that deals with blocks: what was lent can still be read, and is unchanged, after a later call that changes only the library's own memory and its stack. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false

/-- A later call changes only library bytes and its stack. Read the original word
at return, using the separation promised when the piece was lent. -/
theorem LentWell.loadAfter {own : Own} {h : History} {writes changes : BitVec 64 → Prop}
    {t u : State} {b : BitVec 64 × Nat × Nat} {out w : StateSnap} {room : Nat}
    (well : LentWell own h writes t b) (same : out.V = memory t)
    (after : AfterHeap room out changes w)
    (changed : ∀ q, changes q → own.bytes h q)
    (stack : ∀ q, Library.Lent room out q → writes q)
    (stays : StaysFor (fun q => ¬ own.bytes h q ∨ Claim.bytes own.errno 4 q) t u)
    (off n : Nat) (fit : off + n ≤ b.2.1) :
    ∃ z : BitVec (n * 8), Versions.wordView (memory t) (b.1 + BitVec.ofNat 64 off) n z ∧
      ReadOK u w.V (b.1 + BitVec.ofNat 64 off) n z := by
  obtain ⟨z, word, _⟩ := well.load (V := memory t) (fun _ _ => rfl) off n fit
  have part := well.part off n fit
  have sep (j : Nat) (hj : j < n) := well.apart (b.1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j)
    ⟨off + j, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
  refine ⟨z, word, fun j hj => ?_, fun j hj => stays.normal _ (.inl (sep j hj).1) (part.normal j hj), part.low⟩
  refine (after.same _ (Library.untagged_at part.low hj) (by rw [same]; exact part.present j hj)
    (fun c => (sep j hj).1 (changed _ c)) (fun l => (sep j hj).2 (stack _ l))).trans ?_
  rw [same]
  exact word j hj

end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end

