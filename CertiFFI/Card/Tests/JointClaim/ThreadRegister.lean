/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.InterruptedClaim
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.ThreadSteps
import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.MrsCycleDefs
/-! `shape` supports no MRS instruction. So the record that all claims share takes none. The joint claim alone may have one beside it, the read of the thread register (`ThreadRead`). The theorems about interrupted runs don't take it. -/

namespace CertiFFI.Card.Tests.ThreadRegister
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint CertiFFI.Card.Walk.Region IsaWitness.Std CertiFFI.Card.Entry.CallSafety.RetryPlan CertiFFI.Card.Walk CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
/-- No MRS instruction has a supported shape, `mrs xN, tpidr_el0` neither. -/
theorem strict (x : IsaWitness.Forms.System.Missing11.Mrs.Fields) : shape (.mrs x) = .unsupported := rfl
/-- The shared record takes no MRS, in a row of whatever alignment. -/
theorem notRecorded {E} {P} {p} (x : IsaWitness.Forms.System.Missing11.Mrs.Fields) (d : Nat) : ¬ Retired E P p (.mrs x) d := fun h => h.access
/-- `mrs xN, tpidr_el0`, whatever register it writes: the five numbers in `ThreadRead` are those of the step rule. -/
theorem reads (rt : BitVec 5) : ThreadRead (.mrs (Step.tpidrFields rt)) := rfl
/-- And nothing else: what `ThreadRead` allows is this instruction. -/
theorem only (op : Listing.Op) (h : ThreadRead op) : ∃ rt, op = .mrs (Step.tpidrFields rt) := by
  cases op <;> first | exact h.elim | skip
  rename_i x
  obtain ⟨o0, op1, CRn, CRm, op2, rt⟩ := x
  simp only [ThreadRead, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨rt, rfl⟩
/-- `mrs x0, tpidrro_el0` differs in one field (op2 = 3). -/
theorem other : ¬ ThreadRead (.mrs ⟨1#1, 3#3, 13#4, 0#4, 3#3, 0#5⟩) := by simp [ThreadRead]
/-- `mrs x0, nzcv`. -/
theorem flags : ¬ ThreadRead (.mrs ⟨1#1, 3#3, 4#4, 2#4, 0#3, 0#5⟩) := by simp [ThreadRead]
theorem notInterrupted (rt : BitVec 5) (n : Nat) : retryOk (.mrs (Step.tpidrFields rt)) n = false := rfl
/-- Where the plan names another instruction, the joint claim doesn't take the step as this read, and not in a row of another alignment. -/
theorem otherRow {plan : AccessPlan} {E} {s} {op : Listing.Op} {d : Nat} (row : plan s.regs._PC = some (op, d)) (no : ¬ ThreadRead op ∨ d ≠ 1) : ¬ AtThreadRead plan E s := by
  rintro ⟨op', reads, row', _⟩
  rw [row] at row'
  cases row'
  exact no.elim (fun h => h reads) fun h => h rfl
/-- And only where the word of that instruction stands in the code. -/
theorem word {plan : AccessPlan} {E} {s} (h : AtThreadRead plan E s) : ∃ rt, E.code s.regs._PC (Listing.Op.mrs (Step.tpidrFields rt)).encode := by
  obtain ⟨op, reads, _, mem⟩ := h
  obtain ⟨rt, rfl⟩ := only op reads
  exact ⟨rt, mem⟩
/-- What was a piece of our own run before is one now. -/
theorem stillOwn {plan : AccessPlan} {E} {scope} {n : Nat} {s t} (moved : Run E n s t) (log : Recorded plan E scope n s t) : OwnRun false plan E scope n s t := ⟨moved, .inl log⟩

/-! Without a variable of the thread a statement ends as before: `Before` is `WorksJoint` with the choice that it had, only exits. -/
section
variable (H : Header)
def Before (models : Models H.assumed) (base : BitVec 64) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (steps : Option (H.Seen → H.Held → Nat))
    (value : H.Seen → H.Held → End H → Prop) (handed : H.Seen → H.Held → List (BitVec 64 × Nat) := fun _ _ => []) : Prop :=
  ExitsOutside H base ∧
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called (H.code base) (H.reaches base) plan E s <| ∀ (own : Own) (h : Hidden H.guard) (m : H.Held),
    let hs := H.handed (handed (H.seen s) m)
    H.Premises models base allowed stack plan E s own h m hs →
    let n := stack (H.seen s) m
    let ours := H.allAreas base s h n m
    let all := ours ++ H.errnoArea own
    Ends H.vectors.any (H.fars base own s) (!H.exits.isEmpty) (H.lands.map (base + BitVec.ofNat 64 ·)) (steps.map fun k => k (H.seen s) m) plan (fun _ => E) s (H.scopeAll all hs)
      fun full h t => (full = true → H.Follows base own E value s m h) ∧ ∃ e, value (H.seen s (H.replies own h)) m e ∧ (full = true → H.Arrives base E s t e) ∧ H.Holds base s own m n all hs h t e
theorem asBefore (still : H.threads = false) {models : Models H.assumed} {base : BitVec 64} {allowed : H.Seen → H.Held → Prop} {stack : H.Seen → H.Held → Nat} {steps : Option (H.Seen → H.Held → Nat)}
    {value : H.Seen → H.Held → End H → Prop} {handed : H.Seen → H.Held → List (BitVec 64 × Nat)} :
    WorksJoint H models base allowed stack steps value handed = Before H models base allowed stack steps value handed := by
  unfold WorksJoint Before Header.inPieces
  rw [still, Bool.or_false]
end
end CertiFFI.Card.Tests.ThreadRegister
