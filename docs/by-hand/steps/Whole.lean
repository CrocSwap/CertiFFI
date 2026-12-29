/- SPDX-License-Identifier: Apache-2.0 -/
/- From two single steps to the finished function, and from there to interrupted runs.
   u64 five(struct box *s, u64 k) { return s->b + k; } -/
module
public import Plain
public import CertiFFI.Card.Entry.CallSafety.InterruptedClaim

@[expose] public section

open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Interrupt CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open OpenDoor.five OpenDoor.five.Steps.five
set_option autoImplicit false
namespace Whole

/-- What the call leaves behind: x0 = x1 + d; x1 to x30, the stack pointer and every byte at an address below 2^55 as before. -/
def Done (s : State) (d : BitVec 64) (t : State) : Prop :=
  t.regs.gpr = s.regs.gpr.setIfInBounds 0 (s.regs.gpr[1] + d) ∧ t.regs.SP_EL0 = s.regs.SP_EL0 ∧
  ∀ p, IsaWitness.Release.Export.KitMem.Untagged p → (initial s).V p = Translate.el0ReadByte? (seeReset t) p

/-- The function returns after 3 instructions, touches only `P`, and `Done` holds. -/
theorem returns {img : Image} {plan : AccessPlan} {E : Env} (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (atPC : At E (site img 0) s) (P : BitVec 64 → Prop) (d : BitVec 64)
    (span : SpanAt P (baseOf s.regs.gpr s.regs.SP_EL0 0 + BitVec.ofInt 64 8) 8 8)
    (perm : ReadOK s (initial s).V (baseOf s.regs.gpr s.regs.SP_EL0 0 + BitVec.ofInt 64 8) 8 d) :
    Claim.Returns plan E s P 3 (Done s d) := by
  intro low lr
  obtain ⟨u, path, cursor, snap, log⟩ := Plain.both l good det s P (initial s) d span perm s atPC (startSnap s)
  exact Finish.atRet l good det (i := 2) (by decide +kernel) path cursor snap log low lr
    (Scalar.kept s.regs.gpr (by decide) (by decide) _) (fun t h => ⟨h.2.1, h.2.2.1, fun p low => (h.2.2.2.2 p low).symm⟩) rfl

noncomputable def code (img : Image) : Claim.Code := ⟨img.fivePC, listing, width⟩

/-- The same for calls that Linux interrupts. `Interruptible` names what is assumed about Linux and what it does not say. -/
theorem interrupted {img : Image} {E : Env} (l : Loaded img (Claim.planOf [code img]) E)
    (good : E.Safe) (det : CodeDet E.code) (s : State) (atPC : At E (site img 0) s)
    (P : BitVec 64 → Prop) (d : BitVec 64)
    (span : SpanAt P (baseOf s.regs.gpr s.regs.SP_EL0 0 + BitVec.ofInt 64 8) 8 8)
    (perm : ReadOK s (initial s).V (baseOf s.regs.gpr s.regs.SP_EL0 0 + BitVec.ofInt 64 8) 8 d) :
    Claim.Interruptible E s P (fun n => n ≤ 3) (Done s d) :=
  (returns (RetryPlan.placed_cleared l) (RetryPlan.safe_cleared good) det s atPC P d span perm).interruptible (Nat.le_refl 3)
    (show Claim.retryable [code image] = true by decide +kernel) good atPC

end Whole
#print axioms Whole.returns
#print axioms Whole.interrupted
