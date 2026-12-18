/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.UserView.Interface.Abi
public import CertiFFI.Card.Rules.Cycle.Interface.CallContract
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunUser
public import CertiFFI.Card.Rules.Release.Export.SvebAbiView

/-!
# [X] Callee-contract vocabulary (export)

Wires `Cycle.Interface.CallContract` into the shipped cone, with its basic facts:
* `callView`: the call view of a model state (`abiView` plus `TPIDR_EL0`), so a card over
  `UserCycle` instantiates `proj := callView`;
* `runS_iff_runG`: at `St = State`, `RunS` is `RunG`;
* `returned_refl_iff`: the entry state counts as returned iff its own PC is `ret`;
* `returned_witness`: non-vacuity: some states are `Returned` and some are not.
* S1.3: `contentFrame_mono`, `permsConfined_mono`, `footprint_of_writes`, `footprint_of_kw`, and
  the non-vacuity pair `returnFacts_refl` / `not_returnFacts_of_tpidr`.
* S1.6: `runS_of_runUntil`, `runS_append`, `runS_of_stepWithCalls`, **`flatten`**, and the
  non-vacuity facts `blTarget_bl8` / `stepWithCalls_nil`.
* S1.4: non-vacuity of `SatisfiesSafe`: `satisfiesSafe_noStep` (holds) and
  `not_satisfiesSafe_badRet` (fails for a callee that changes TPIDR_EL0).
* S1.5: non-vacuity of `SatisfiesLive`: `satisfiesLive_retStep` (holds) and
  `not_satisfiesLive_loop` (fails for a callee that never moves); and what `Satisfies` promises,
  `satisfies_of_stepTerminal` (a callee every step of which ends terminal meets every contract).
-/

open CertiFFI.Card.Rules.Release.Export.SvebAbiView
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Std.Cycle.Call
open CertiFFI.Card.Rules.Std.Cycle.Call.CallContract
open CertiFFI.Card.Rules.Std.Cycle.Call.CallView
open CertiFFI.Card.Rules.Std.Cycle.Call.RunS
open CertiFFI.Card.Rules.Std.Cycle.Call.RunUntil
open CertiFFI.Card.Rules.Std.Cycle.RunG
open CertiFFI.Card.Rules.Std.UserView
open CertiFFI.Card.Rules.Std.UserView.Abi
set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.CallView
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle CertiFFI.Card.Rules.Std.Cycle.Call
open IsaWitness.Std.UserView.Abi CertiFFI.Card.Rules.Release.Export.SvebAbiView

@[expose] public section

/-- The call view of a model state: `abiView` and the raw TPIDR_EL0. -/
noncomputable def callView (s : State) : CallView :=
  { abiView s with tpidr := Register.TPIDR_EL0.get s.regs }

theorem callView_toView (s : State) : (callView s).toView = abiView s := rfl

theorem callView_tpidr (s : State) : (callView s).tpidr = Register.TPIDR_EL0.get s.regs := rfl

/-- At `St = State`, `RunS` is `RunG`. -/
theorem runS_iff_runG (step : State → State → Prop) (n : Nat) (s t : State) :
    RunS step n s t ↔ RunG step n s t := by
  constructor
  · intro h
    induction h with
    | zero s => exact .zero s
    | succ hs _ ih => exact .succ hs ih
  · intro h
    induction h with
    | zero s => exact .zero s
    | succ hs _ ih => exact .succ hs ih

theorem returned_refl_iff {St : Type} (proj : St → CallView) (s : St) (ret : VA) :
    Returned proj s s ret ↔ (proj s).pc = ret :=
  ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

/-- Non-vacuity: `Returned` is neither always true nor always false. -/
theorem returned_witness :
    ∃ (proj : Bool → CallView) (s t t' : Bool) (ret : VA),
      Returned proj s t ret ∧ ¬ Returned proj s t' ret := by
  let v0 : CallView :=
    { pc := 0, sp := 0, gpr := fun _ => 0, vlow := fun _ => 0, fpcr := 0, dit := 0, ssbs := 0,
      mem := fun _ => none, readable := fun _ => false, exec := fun _ => false, tpidr := 0 }
  refine ⟨fun b => if b then { v0 with pc := 4 } else v0, false, true, false, 4, ⟨rfl, rfl⟩, ?_⟩
  intro h
  exact absurd h.1 (by decide)

/-! ## S1.3 facts -/

/-- A frame for a larger set follows from one for a smaller set. -/
theorem contentFrame_mono {St : Type} {content : St → VA → Option (BitVec 8)}
    {F F' : VA → Prop} {s t : St} (hFF : ∀ va, F va → F' va) (h : ContentFrame content F s t) :
    ContentFrame content F' s t :=
  fun va hva => h va (fun hF => hva (hFF va hF))

theorem permsConfined_mono {v v' : CallView} {F F' : VA → Prop} (hFF : ∀ va, F va → F' va)
    (h : PermsConfined v v' F) : PermsConfined v v' F' :=
  fun va hva => h va (fun hF => hva (hFF va hF))

/-- The contract's writes are in its footprint. -/
theorem footprint_of_writes {σ : Type} (C : CallContract σ) (KW : VA → Prop) (v : CallView)
    (g : σ) (va : VA) (h : C.writes v g va) : Footprint C KW v g va :=
  Or.inl h

/-- `KW` is in every footprint. -/
theorem footprint_of_kw {σ : Type} (C : CallContract σ) (KW : VA → Prop) (v : CallView)
    (g : σ) (va : VA) (h : KW va) : Footprint C KW v g va :=
  Or.inr (Or.inr h)

private theorem preserved_self (v : View) : Preserved v v :=
  ⟨fun _ _ _ => rfl, rfl, fun _ _ _ => rfl, rfl, rfl, rfl⟩

/-- Non-vacuity, positive: a call that changes nothing meets `ReturnFacts` for the contract whose
post is `True` and that writes nothing. -/
theorem returnFacts_refl {St : Type} (proj : St → CallView)
    (content : St → VA → Option (BitVec 8)) (KW : VA → Prop) (s : St) :
    ReturnFacts proj content KW
      ({ pre := fun _ _ => True, post := fun _ _ _ _ => True, writes := fun _ _ _ => False,
         stack := 0 } : CallContract Unit) s () s :=
  ⟨(), trivial, preserved_self _, rfl, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

/-- Non-vacuity, negative: a return that changes `tpidr` meets `ReturnFacts` for no contract. -/
theorem not_returnFacts_of_tpidr {St σ : Type} (proj : St → CallView)
    (content : St → VA → Option (BitVec 8)) (KW : VA → Prop) (C : CallContract σ) (s t : St)
    (g : σ) (h : (proj t).tpidr ≠ (proj s).tpidr) : ¬ ReturnFacts proj content KW C s g t :=
  fun ⟨_, _, _, ht, _⟩ => h ht

/-! ## S1.6 facts -/

/-- A `RunUntil` run is a run. -/
theorem runS_of_runUntil {St : Type} {step : St → St → Prop} {stop : St → Prop} {n : Nat}
    {s t : St} (h : RunUntil step stop n s t) : RunS step n s t := by
  induction h with
  | zero s => exact .zero s
  | succ hs _ _ ih => exact .succ hs ih

/-- Runs compose. -/
theorem runS_append {St : Type} {step : St → St → Prop} {n m : Nat} {s u t : St}
    (h1 : RunS step n s u) (h2 : RunS step m u t) : RunS step (n + m) s t := by
  induction h1 with
  | zero s => simpa using h2
  | succ hs _ ih =>
    have := RunS.succ hs (ih h2)
    rwa [Nat.add_right_comm] at this

/-- One macro step is a real run. -/
theorem runS_of_stepWithCalls {St : Type} {step : St → St → Prop} {proj : St → CallView}
    {Terminal : St → Prop} {calls : List (VA × Σ σ : Type, CallContract σ)} {s t : St}
    (h : StepWithCalls step proj Terminal calls s t) : ∃ m, RunS step m s t := by
  rcases h with ⟨_, hs⟩ | ⟨_, u, hs, ⟨_, rfl⟩ | ⟨_, m, hr, _⟩⟩
  · exact ⟨1, .succ hs (.zero t)⟩
  · exact ⟨1, .succ hs (.zero _)⟩
  · exact ⟨m + 1, .succ hs (runS_of_runUntil hr)⟩

/-- **flatten**: a run of macro steps is a real run. -/
theorem flatten {St : Type} {step : St → St → Prop} {proj : St → CallView}
    {Terminal : St → Prop} {calls : List (VA × Σ σ : Type, CallContract σ)} {n : Nat} {s t : St}
    (h : RunS (StepWithCalls step proj Terminal calls) n s t) : ∃ m, RunS step m s t := by
  induction h with
  | zero s => exact ⟨0, .zero s⟩
  | succ hs _ ih =>
    obtain ⟨m1, h1⟩ := runS_of_stepWithCalls hs
    obtain ⟨m2, h2⟩ := ih
    exact ⟨m1 + m2, runS_append h1 h2⟩

/-- A view with the word `0x94000002` (`BL #8`) at PC 0. -/
def bl8View : CallView where
  pc := 0
  sp := 0
  gpr := fun _ => 0
  vlow := fun _ => 0
  fpcr := 0
  dit := 0
  ssbs := 0
  mem := fun va => if va = 0 then some 0x02 else if va = 3 then some 0x94 else some 0
  readable := fun _ => true
  exec := fun _ => true
  tpidr := 0

/-- Non-vacuity of `blTarget`: `BL #8` at PC 0 decodes to target 8. -/
theorem blTarget_bl8 : blTarget bl8View = some 8 := by
  decide

/-- Non-vacuity of `StepWithCalls`: with no contracted calls it is the plain step. -/
theorem stepWithCalls_nil {St : Type} (step : St → St → Prop) (proj : St → CallView)
    (Terminal : St → Prop) (s t : St) :
    StepWithCalls step proj Terminal [] s t ↔ step s t := by
  constructor
  · rintro (⟨_, h⟩ | ⟨⟨_, _, _, hm⟩, _⟩)
    · exact h
    · simp at hm
  · intro h
    exact Or.inl ⟨fun ⟨_, _, _, hm⟩ => by simp at hm, h⟩

/-! ## S1.4 facts -/

/-- A call state with all-zero fields except PC and X30. -/
def entryView (pc ret : VA) : CallView where
  pc := pc
  sp := 0
  gpr := fun i => if i = 30 then ret else 0
  vlow := fun _ => 0
  fpcr := 0
  dit := 0
  ssbs := 0
  mem := fun _ => none
  readable := fun _ => false
  exec := fun _ => false
  tpidr := 0

/-- The step that returns to X30 at once and bumps TPIDR_EL0. -/
def badRetStep (v w : CallView) : Prop :=
  w = { v with pc := v.gpr 30, tpidr := v.tpidr + 1 }

/-- Non-vacuity, positive: with no steps at all, the contract with post `True` that writes nothing
is safe at any entry (every run is the entry state; if it is already at `ret`, nothing changed). -/
theorem satisfiesSafe_noStep {St : Type} (proj : St → CallView)
    (content : St → VA → Option (BitVec 8)) (KW : VA → Prop) (Resv : CallView → Nat → Prop)
    (Terminal : St → Prop) (entry : VA) :
    SatisfiesSafe (fun _ _ => False) proj content KW Resv Terminal entry
      ({ pre := fun _ _ => True, post := fun _ _ _ _ => True, writes := fun _ _ _ => False,
         stack := 0 } : CallContract Unit) := by
  intro s ret g _ n t hrun
  cases hrun with
  | zero => exact Or.inr (Or.inr (returnFacts_refl proj content KW s))
  | succ hs _ _ => exact hs.elim

/-- Non-vacuity, negative: a callee that returns at once but changes TPIDR_EL0 is safe for no
contract whose pre holds at the entry. -/
theorem not_satisfiesSafe_badRet {σ : Type} (KW : VA → Prop) (C : CallContract σ) (g : σ)
    (hpre : C.pre (entryView 0 4) g) :
    ¬ SatisfiesSafe badRetStep id (fun v va => v.mem va) KW (fun _ _ => True) (fun _ => False)
      0 C := by
  intro h
  have hentry : CallEntry id (fun _ _ => True) 0 C (entryView 0 4) 4 g :=
    ⟨rfl, rfl, rfl, trivial, hpre⟩
  have hrun : RunUntil badRetStep (CallStop id (fun _ => False) (entryView 0 4) 4) 1
      (entryView 0 4) { entryView 0 4 with pc := 4, tpidr := 1 } :=
    .succ rfl (fun h0 => absurd rfl h0) (.zero _)
  rcases h _ _ _ hentry _ _ hrun with hT | hR | hF
  · exact hT
  · exact hR ⟨rfl, rfl⟩
  · exact not_returnFacts_of_tpidr id _ KW C _ _ g (by decide) hF

/-! ## S1.5 facts -/

/-- The step that returns to X30 at once. -/
def retStep (v w : CallView) : Prop := w = { v with pc := v.gpr 30 }

/-- The step that stays put. -/
def loopStep (v w : CallView) : Prop := w = v

/-- Non-vacuity, positive: a callee that returns at once is live for every contract (its only
own step returns; rank 0). -/
theorem satisfiesLive_retStep {σ : Type} (C : CallContract σ) (entry : VA) :
    SatisfiesLive retStep retStep id (fun _ _ => True) (fun _ => False) entry C := by
  refine ⟨fun _ _ h => h, fun _ => 0, ?_⟩
  intro s ret g u hE ⟨n, hrun, hns⟩
  have hstop : CallStop id (fun _ => False) s ret { s with pc := s.gpr 30 } :=
    Or.inl ⟨hE.2.1, rfl⟩
  have hu : u = s := by
    cases hrun with
    | zero => rfl
    | @succ n' _ u1 _ hs hne hr =>
      exfalso
      subst hs
      by_cases hn : n' = 0
      · subst hn
        cases hr
        exact hns hstop
      · exact hne hn hstop
  subst hu
  refine ⟨⟨_, rfl⟩, fun u' hu' => Or.inl ?_, fun u' h1 h2 => absurd h1 h2⟩
  subst hu'
  exact hstop

/-- Non-vacuity, negative: a callee that never moves is live for no contract whose pre holds at an
entry with `ret ≠ entry`. -/
theorem not_satisfiesLive_loop {σ : Type} (C : CallContract σ) (g : σ)
    (hpre : C.pre (entryView 0 4) g) :
    ¬ SatisfiesLive loopStep loopStep id (fun _ _ => True) (fun _ => False) 0 C := by
  rintro ⟨_, rank, h⟩
  have hentry : CallEntry id (fun _ _ => True) 0 C (entryView 0 4) 4 g :=
    ⟨rfl, rfl, rfl, trivial, hpre⟩
  have hns : ¬ CallStop id (fun _ => False) (entryView 0 4) 4 (entryView 0 4) := by
    rintro (⟨h1, _⟩ | h)
    · exact absurd h1 (by decide)
    · exact h
  obtain ⟨_, hdec, _⟩ := h _ _ _ _ hentry ⟨0, .zero _, hns⟩
  rcases hdec _ rfl with hs | hlt
  · exact hns hs
  · exact Nat.lt_irrefl _ hlt

/-- If every step ends terminal and the entry is not already a return, every contract is safe. -/
theorem satisfiesSafe_of_stepTerminal {St σ : Type} (step : St → St → Prop)
    (proj : St → CallView) (content : St → VA → Option (BitVec 8)) (KW : VA → Prop)
    (Resv : CallView → Nat → Prop) (Terminal : St → Prop) (entry : VA) (C : CallContract σ)
    (hT : ∀ u u', step u u' → Terminal u')
    (hne : ∀ s ret g, CallEntry proj Resv entry C s ret g → ¬ Returned proj s s ret) :
    SatisfiesSafe step proj content KW Resv Terminal entry C := by
  intro s ret g hE n t hrun
  cases hrun with
  | zero => exact Or.inr (Or.inl (hne s ret g hE))
  | @succ n' _ u1 _ hs hne' hr =>
    by_cases hn : n' = 0
    · subst hn
      cases hr
      exact Or.inl (hT _ _ hs)
    · exact absurd (Or.inr (hT _ _ hs)) (hne' hn)

/-- If every step ends terminal and every state has a step, every contract is live (with
`own = step`). -/
theorem satisfiesLive_of_stepTerminal {St σ : Type} (step : St → St → Prop)
    (proj : St → CallView) (Resv : CallView → Nat → Prop) (Terminal : St → Prop) (entry : VA)
    (C : CallContract σ) (hT : ∀ u u', step u u' → Terminal u') (hex : ∀ u, ∃ u', step u u') :
    SatisfiesLive step step proj Resv Terminal entry C :=
  ⟨fun _ _ h => h, fun _ => 0, fun _ _ _ u _ _ =>
    ⟨hex u, fun _ h => Or.inl (Or.inr (hT _ _ h)), fun _ h1 h2 => absurd h1 h2⟩⟩

/-- **What `Satisfies` promises** (reviewer-2 MED): a callee every step of which ends terminal
satisfies EVERY contract. So `Satisfies` is "returns with the post, or the process ends". -/
theorem satisfies_of_stepTerminal {St σ : Type} (step : St → St → Prop) (proj : St → CallView)
    (content : St → VA → Option (BitVec 8)) (KW : VA → Prop) (Resv : CallView → Nat → Prop)
    (Terminal : St → Prop) (entry : VA) (C : CallContract σ)
    (hT : ∀ u u', step u u' → Terminal u') (hex : ∀ u, ∃ u', step u u')
    (hne : ∀ s ret g, CallEntry proj Resv entry C s ret g → ¬ Returned proj s s ret) :
    Satisfies step step proj content KW Resv Terminal entry C :=
  ⟨satisfiesSafe_of_stepTerminal step proj content KW Resv Terminal entry C hT hne,
    satisfiesLive_of_stepTerminal step proj Resv Terminal entry C hT hex⟩

end

end CertiFFI.Card.Rules.Release.Export.CallView
