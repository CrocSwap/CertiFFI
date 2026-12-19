/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CallRuleDefs
public import CertiFFI.Card.Rules.Release.Export.CallDecompose

/-!
# [X] callRule: a contracted call as one macro step (runtime-premise plan §3, S2.3; v2)

Generic over the state type and the step relation, over the v2 interface (`CallContractV2`). At a
state `s` whose `BL` targets `target`, contracted with `C`, `callRule` (reviewer-3 R-E): every macro
step from `s` is an ORDINARY step (one that does not execute the `BL`, e.g. an interrupt that
resumes `s`: the caller covers it with its own step facts), or ends terminal, or returns to
`pc + 4` with the WHOLE `ReturnFactsW` of `C` (post, `Preserved`, `tpidr`, content frame,
read/write/execute confinement), relative to the callee entry `u` the BL-executing step reached.
A step executing a contracted `BL` that is not the one at `s` (a handler or rseq abort landing on
`target`) would also count as a call; the instance excludes those inside the card (reviewer-3 V2).

Partial correctness only (Doug, reviewer-3 R5 option (iv)): no progress half. A call that never
returns is `decompose`'s unfinished-call end.

What the caller supplies (`BlEntryW`): every BL-EXECUTING step from `s` (one reaching PC =
`target`) reaches a callee entry of `C` (X30 = pc + 4, SP aligned, the reservation, the pre) and
keeps SP (reviewer-3 R2: stutters are not owed this).
-/

open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Std.Cycle.Call
open CertiFFI.Card.Rules.Std.Cycle.Call.CallViewW
open CertiFFI.Card.Rules.Std.Cycle.Call.RunUntil
set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.CallRule
open CertiFFI.Card.Rules.Std.Cycle.Call IsaWitness.Std.UserView.Abi
open CertiFFI.Card.Rules.Release.Export.CallDecompose

@[expose] public section

/-- With the callee entry `u` keeping SP, `CallEndW s` is the contract's `CallStopW u (pc + 4)`. -/
theorem callEnd_iff_callStop {St : Type} (proj : St → CallViewW) (Terminal : St → Prop)
    {s u : St} (hsp : (proj u).sp = (proj s).sp) (t : St) :
    CallEndW proj Terminal s t ↔ CallStopW proj Terminal u ((proj s).pc + 4) t := by
  unfold CallEndW CallStopW ReturnedW
  rw [hsp]

/-- A BL-executing step from `s` reaches `target`. -/
theorem blStep_pc {St : Type} {proj : St → CallViewW}
    {calls : List (VA × Σ σ : Type, CallContractW σ)} {target : VA} {s u : St}
    (htgt : blTarget (proj s).toCallView = some target) (h : BlStepW proj calls s u) :
    (proj u).pc = target := by
  obtain ⟨tgt, _, ht, _, hpc⟩ := h
  rw [htgt] at ht
  cases ht
  exact hpc

private theorem callRuleAt {St σ : Type} {step : St → St → Prop} {proj : St → CallViewW}
    {content : St → VA → Option (BitVec 8)} {KW : VA → Prop} {Resv : CallViewW → Nat → Prop}
    {Terminal : St → Prop} {calls : List (VA × Σ σ : Type, CallContractW σ)} {target : VA}
    {C : CallContractW σ} {g : σ} {s : St}
    (hS : ∀ u, step s u → (proj u).sp = (proj s).sp →
      CallEntryW proj Resv target C u ((proj s).pc + 4) g →
      ∀ n t, RunUntil step (CallStopW proj Terminal u ((proj s).pc + 4)) n u t →
        Terminal t ∨ ¬ ReturnedW proj u t ((proj s).pc + 4) ∨ ReturnFactsW proj content KW C u g t)
    (htgt : blTarget (proj s).toCallView = some target)
    (hent : BlEntryW step proj Resv target C g s) :
    ∀ t, StepWithCallsW step proj Terminal calls s t →
      (step s t ∧ ¬ BlStepW proj calls s t) ∨ Terminal t ∨
      ((proj t).pc = (proj s).pc + 4 ∧
        ∃ u, step s u ∧ BlStepW proj calls s u ∧ ReturnFactsW proj content KW C u g t) := by
  intro t hst
  rcases hst with hord | ⟨u, hsu, hbl, hrest⟩
  · exact Or.inl hord
  obtain ⟨hE, hsp⟩ := hent u hsu (blStep_pc htgt hbl)
  have hiff := callEnd_iff_callStop proj Terminal hsp
  obtain ⟨m, hrun, hstop⟩ : ∃ m,
      RunUntil step (CallStopW proj Terminal u ((proj s).pc + 4)) m u t ∧
      CallStopW proj Terminal u ((proj s).pc + 4) t := by
    rcases hrest with ⟨hend, rfl⟩ | ⟨_, m, hr, hend⟩
    · exact ⟨0, .zero _, (hiff _).mp hend⟩
    · exact ⟨m, runUntil_mono (fun x h => (hiff x).mpr h) hr, (hiff _).mp hend⟩
  rcases hstop with hR | hT
  · rcases hS u hsu hsp hE m t hrun with hT | hnR | hRF
    · exact Or.inr (Or.inl hT)
    · exact absurd hR hnR
    · exact Or.inr (Or.inr ⟨hR.1, u, hsu, hbl, hRF⟩)
  · exact Or.inr (Or.inl hT)

/-- **callRule** (R-E): the whole safety conclusion from the contract's `SatisfiesSafeW`. -/
theorem callRule {St σ : Type} {step : St → St → Prop} {proj : St → CallViewW}
    {content : St → VA → Option (BitVec 8)} {KW : VA → Prop} {Resv : CallViewW → Nat → Prop}
    {Terminal : St → Prop} {calls : List (VA × Σ σ : Type, CallContractW σ)} {target : VA}
    {C : CallContractW σ} {g : σ} {s : St}
    (hS : SatisfiesSafeW step proj content KW Resv Terminal target C)
    (htgt : blTarget (proj s).toCallView = some target)
    (hent : BlEntryW step proj Resv target C g s) :
    ∀ t, StepWithCallsW step proj Terminal calls s t →
      (step s t ∧ ¬ BlStepW proj calls s t) ∨ Terminal t ∨
      ((proj t).pc = (proj s).pc + 4 ∧
        ∃ u, step s u ∧ BlStepW proj calls s u ∧ ReturnFactsW proj content KW C u g t) := by
  exact callRuleAt (fun u _ _ hE => hS u _ g hE) htgt hent

/-- Safety for calls made by a reached caller. The BL step enters the target with the
architectural link and unchanged SP. Only positive-length runs can return to this link. -/
def CalledSafeW {St σ : Type} (step : St → St → Prop) (proj : St → CallViewW)
    (content : St → VA → Option (BitVec 8)) (KW : VA → Prop) (Resv : CallViewW → Nat → Prop)
    (Terminal Reached : St → Prop) (target : VA) (C : CallContractW σ) : Prop :=
  ∀ s u g, Reached s → blTarget (proj s).toCallView = some target →
    step s u → (proj u).sp = (proj s).sp →
    CallEntryW proj Resv target C u ((proj s).pc + 4) g → (proj s).pc + 4 ≠ target →
    ∀ n t, 0 < n → RunUntil step (CallStopW proj Terminal u ((proj s).pc + 4)) n u t →
      Terminal t ∨ ¬ ReturnedW proj u t ((proj s).pc + 4) ∨ ReturnFactsW proj content KW C u g t

/-- Same macro-step conclusion at a reached BL with a distinct link. -/
theorem calledRule {St σ : Type} {step : St → St → Prop} {proj : St → CallViewW}
    {content : St → VA → Option (BitVec 8)} {KW : VA → Prop} {Resv : CallViewW → Nat → Prop}
    {Terminal : St → Prop} {calls : List (VA × Σ σ : Type, CallContractW σ)} {target : VA}
    {C : CallContractW σ} {g : σ} {s : St}
    {Reached : St → Prop}
    (hS : CalledSafeW step proj content KW Resv Terminal Reached target C)
    (hr : Reached s) (hne : (proj s).pc + 4 ≠ target)
    (htgt : blTarget (proj s).toCallView = some target)
    (hent : BlEntryW step proj Resv target C g s) :
    ∀ t, StepWithCallsW step proj Terminal calls s t →
      (step s t ∧ ¬ BlStepW proj calls s t) ∨ Terminal t ∨
      ((proj t).pc = (proj s).pc + 4 ∧
        ∃ u, step s u ∧ BlStepW proj calls s u ∧ ReturnFactsW proj content KW C u g t) := by
  refine callRuleAt (fun u hsu hsp hE n t run => ?_) htgt hent
  cases n with
  | zero =>
    cases run
    exact Or.inr (Or.inl fun h => hne (h.1.symm.trans hE.1))
  | succ m => exact hS s u g hr htgt hsu hsp hE hne _ t (Nat.succ_pos m) run

end

end CertiFFI.Card.Rules.Release.Export.CallRule
