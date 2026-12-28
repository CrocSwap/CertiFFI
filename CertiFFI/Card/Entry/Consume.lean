/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.FunctionalAdapter
public import CertiFFI.Card.Entry.RecordedJoin

/-! Consume the functional projection at a live entry. Both the entry evidence
and functional input are established on the same reached state. -/
open IsaWitness.Release.Export.Walk.CalleeFrame (retX30Fields)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open OSWitness.Linux IsaWitness.Std
set_option autoImplicit false

variable {E : Env} {entry pc lr stop : BitVec 64} {plan : AccessPlan}
  {scope : BitVec 64 → Prop} {I P A R Q U : State → Prop}

theorem omitPC_away (plan : AccessPlan) (ne : pc ≠ stop) :
    omitPC plan stop pc = plan pc := by simp [omitPC,ne]

/-- Use a pre-RET rule, then count the actual mapped RET once. -/
theorem Attach.throughRet {align : Nat}
    (f : Attach (stopAt E lr) entry pc A Q) (k : LinuxK)
    (good : E.Safe) (det : CodeDet E.code) (site : RetSite E pc lr)
    (start : entry ≠ lr) (exit : pc ≠ lr)
    (placed : plan pc = some (.ret retX30Fields,align))
    (walk : RecordedContract (omitPC plan pc) E scope entry pc P R)
    (input : ∀ s, I s → P s ∧ A s)
    (link : ∀ t, R t → t.regs.gpr[30] = lr)
    (post : ∀ s t, R s → Q s → RetPost s t retX30Fields → Run E 1 s t → U t) :
    RecordedContract plan E scope entry lr I U := by
  have body := RecordedContract.conseq (fun s h => (input s h).1) walk (fun _ h => h)
  have out := f.beforeRet k good det site.mem start exit site.low body
    (fun s h => (input s h).2) link
  exact out.seq (RecordedContract.ret good det site placed (fun s h => link s h.1)
    (fun s t h => post s t h.1 h.2))

/-- A post-RET rule needs the first caller instruction as lookahead.
The caller still owns its record and its cycle. -/
theorem Attach.afterRet {B C : State → Prop}
    (f : Attach (stopAt E stop) entry lr A Q) (k : LinuxK)
    (start : entry ≠ stop) (exit : lr ≠ stop)
    (walk : RecordedContract (omitPC plan lr) E scope entry lr P R)
    (input : ∀ s, I s → P s ∧ A s)
    (next : Timed 1 E lr stop B C) (ready : ∀ t, R t → B t)
    (post : ∀ t, R t → Q t → U t) :
    RecordedContract plan E scope entry lr I U := by
  have body := RecordedContract.conseq (fun s h => (input s h).1) walk (fun _ h => h)
  refine RecordedContract.conseq (fun _ h => h)
    (f k rfl start exit body (fun s h => (input s h).2) ?_) (fun t h => post t h.1 h.2)
  intro t atLR h
  obtain ⟨v,_,run,atStop,_⟩ := next t atLR (ready t h)
  exact ⟨v,run,atStop.1⟩

end CertiFFI.Card.Entry
end
