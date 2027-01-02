/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.ThreadNoted.Proof
/-! The same statement without `threadKept`: then nothing is promised about the thread register behind the call, and the step over the `mrs` has nothing to stand on.
`check` refuses such a file, because Lean doesn't accept `kept` in Proof.lean. -/
noncomputable section
namespace CertiFFI.Card.Tests.ThreadNoted.Wrong
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Std
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
abbrev without : Header := { header with threadKept := false }
/-- With `threadKept` the promise of `note` ends with the thread register. -/
theorem said (own : Own) (h : History) (v t : State) :
    (note.contract model header.caller 0 own h).Gives v t ↔ (note.contract model without.caller 0 own h).Gives v t ∧ ThreadSame v t :=
  ⟨fun g => ⟨⟨g.1, g.2.1, g.2.2.1⟩, g.2.2.2⟩, fun g => ⟨g.1.1, g.1.2.1, g.1.2.2, g.2⟩⟩
end CertiFFI.Card.Tests.ThreadNoted.Wrong
end
