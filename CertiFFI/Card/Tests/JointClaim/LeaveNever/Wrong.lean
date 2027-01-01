/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.LeaveNever.Example
/-! What the field `returns` and `leaves` of the claim shut out for a function that never comes back. Each theorem says: there is NO certificate for this wrong statement, whatever proof somebody tries. -/

noncomputable section
namespace CertiFFI.Card.Tests.LeaveNever
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000

abbrev Says (returning : Returning) (value : Unit → header.Seen → header.Held → End header → Prop) : Prop :=
  CertifiedJoint header (Choice := Unit) .fixed returning (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 16) 16 none value

/-- The right value never allows a return, so `.back` can't be shown. -/
theorem not_back : ¬ Says .back (fun _ => exactly value) := by
  intro h
  obtain ⟨_, base, plan, E, s, own, hid, m, _, _, _, _, _, _, _, ⟨rs, e, _, eq, is⟩, _⟩ := h.returns
  revert is
  change e = goes _ at eq
  rw [eq, goes]
  split <;> exact id

/-- A value that allows a return in one call: 5 comes back. Then `.never` can't be shown. -/
def comes (a : header.Seen) (_ : header.Held) : End header :=
  if a.x 0 = 5 then .returns ⟨(), (), ⟨(), (), (), (), (), ()⟩, []⟩ else goes (a.x 0)
theorem not_never (a : header.Seen) (five : a.x 0 = 5) : ¬ Says .never (fun _ => exactly comes) := by
  intro h
  refine h.returns.1 () a Example.held (comes a Example.held) trivial rfl ?_
  rw [comes, ite_eq_left five]
  trivial

/-- The same without a premise: the call with 5 is one. -/
theorem not_never_at_all : ¬ Says .never (fun _ => exactly comes) := not_never (header.seen (Example.start 5)) (Example.x0 5)

/-- Everything goes to `leave`: then nothing shows a call that ends at `die`, and the field `leaves` can't be filled. -/
def only (a : header.Seen) (_ : header.Held) : End header := .leaves ⟨1, by decide⟩ (a.x 0 / 2) ⟨(), (), (), (), (), ()⟩
theorem not_unused : ¬ Says .never (fun _ => exactly only) := by
  intro h
  obtain ⟨_, base, plan, E, s, own, hid, m, _, _, _, _, _, _, _, ⟨rs, e, _, eq, is⟩, _⟩ := h.leaves ⟨0, by decide⟩
  change e = only _ _ at eq
  rw [eq] at is
  exact absurd (congrArg Fin.val (show (⟨1, _⟩ : Fin header.exits.length) = ⟨0, _⟩ from is)) (by decide)
end CertiFFI.Card.Tests.LeaveNever
end
