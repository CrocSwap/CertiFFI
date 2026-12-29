/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimNeverState
/-! # The state from `state_can` keeps a contract, also after a jump at the end (first half of `JointClaimNever`)
Only for `quiet`, that is without system calls. NOT SAID HERE: that the real function keeps its description, or that a run comes to this state. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem (Untagged)
open ReturnState (Gprs)
set_option autoImplicit false

variable {s v t : State} {E : Env} {e : Entry} {how : How} {target : BitVec 64} {room : Nat}
variable {W : Bytes} {g : Gprs} {d : Option (BitVec 64)} {c : Library.Contract}

/-- Apply a contract to a state supplied by state_can. The contract only needs
    to allow the bytes where the proposed view actually differs. -/
theorem Realizes.kept_quiet (h : Realizes E how v t W g d)
    (allows : ∀ q, Untagged q → ¬ c.Changes v q → W q = memory v q)
    (gives : c.Gives v t) (signs : Bool) (own : Own) (hist : History) (room : Nat) :
    Kept .quiet signs how c E room v t own hist := by
  have back : Through.BackHome c E room v t :=
    ⟨h.walk, fun j hj high _ => h.saved j hj (by omega), h.float,
      fun q low no _ => (h.mem q low).trans (allows q low no), gives⟩
  have call (hn : how ≠ .last) : Library.Back c E room v t ∧ (signs = true → Pac.SameKey v t) :=
    ⟨⟨h.atHome hn, back.walk, h.sp, back.saved, back.float, back.same, back.gives⟩, fun _ => h.key⟩
  cases how with
  | last => exact back
  | call | inner => exact call (by intro eq; cases eq)

/-- The byte and register proof can discharge Gives using just the fields of
    Realizes. The resulting existential has the shape needed by the joint claim. -/
theorem kept_can (safe : E.Safe) (o : Owed E s e how target room v)
    (writes : Writable E v W) (high : PreservesHigh v g) (want : Option (BitVec 64))
    (allows : ∀ q, Untagged q → ¬ c.Changes v q → W q = memory v q)
    (gives : ∀ t, Realizes E how v t W g want → c.Gives v t)
    (signs : Bool) (own : Own) (hist : History) :
    ∃ t, Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t ∧ Kept .quiet signs how c E room v t own hist := by
  obtain ⟨t, h⟩ := state_can safe o writes high want
  exact ⟨t, h.returned, h.kept_quiet allows (gives t h) signs own hist room⟩
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
