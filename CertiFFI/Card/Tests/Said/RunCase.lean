/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.SaidListed
import CertiFFI.Card.Tests.JointClaim.SetText.Proof
noncomputable section
namespace CertiFFI.Card.Tests.Said.RunCase
open CertiFFI.Card.Tests.SetText
open CertiFFI.Card.Entry.CallSafety.Said CertiFFI.Card.Entry.CallSafety.Said.Listed
open CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std (State)
def releaseIndex : Fin header.assumed.length := ⟨1,by decide⟩
theorem listedRelease : releaseIndex.val ∈ header.listed := by decide
-- Exercise the full theorem with the existing, proved caller and its actual models.
-- This release takes one register and describes no payload.
theorem checkedRelease (ap : AccessPlan) (E : Env) (s : State) :
    Claim.Called (header.code 0) (header.reaches 0) ap E s <|
    ∀ (own : Own) (hid : Hidden header.guard) (m : header.Held),
      let hs := header.handed (handed (header.seen s) m)
      header.Premises models 0 allowed (fun _ _ => 112) ap E s own hid m hs →
      let all := header.allAreas 0 s hid 112 m ++ header.errnoArea own
      Ends header.vectors.any (header.fars 0 own s) (!header.exits.isEmpty)
        (header.lands.map (0 + BitVec.ofNat 64 ·)) none ap (fun _ => E) s (header.scope all hs)
        fun full h _ => full = true → Results header 1 0 own E h takesOne :=
  fromWorksJoint (j:=releaseIndex) (d:=takesOne) (Or.inl rfl) (works 0 (by decide)) ap E s
end CertiFFI.Card.Tests.Said.RunCase
