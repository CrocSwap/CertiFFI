/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CalleeSummary.Defs
public import CertiFFI.Card.Rules.Release.Export.UserCallView
public import CertiFFI.Card.Rules.Cycle.Interface.CallContractV2
/-!
# `Release.TwoRun.CalleeSummary.Bridge`: a TwoRun summary gives `SatisfiesSafeW` (D2497 P3)

The generic bridge from a callee summary's `Holds` (`Export.CalleeSummary.Defs`) to the v2 call
interface's `SatisfiesSafeW` (`Cycle.Interface.CallContractV2`), the form `CallRule.callRule`
consumes (pipeline: `St := {s // CardInv s}`, `step a b := UserCycle real inv a.1 b.1`).

Generic in the state type `St`, its projection `π : St → State` and the step, provided every
step is a `UserCycle` of the projections (`hstep`; for the subtype, by definition). The view is
`userCallView ∘ π`. The two instance obligations:
* `hent`: a contract entry (`CallEntryW`) is a summary entry (`Hyp`): the callee-specific
  part (pre, heap reading) plus the cycle-start bundle at the entry, which the instance derives
  from its state invariant (pipeline's `ready_of_cardInv`);
* `hret`: at a summary return (`Returns`), the contract's `ReturnFactsW`.

The proof: every run from the entry of at most `fuel` cycles stays in `Region`, which excludes
the return address (`Hyp`), so it has not returned before `fuel`; at `fuel` it returns
(`Returns`: PC = X30, SP kept), so no run to the first stop is longer than `fuel`.
-/
@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Bridge
open IsaWitness.Std.UserView.Abi (VA)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Std.Cycle.Call CertiFFI.Card.Rules.Std.UserView.Abi
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
open CertiFFI.Card.Rules.Release.Export.UserCallView
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- A run to the first stop: every prefix is a `RunS`, and every state strictly inside the run
is not a stop. -/
theorem runUntil_prefix {St : Type} {step : St → St → Prop} {stop : St → Prop} :
    ∀ {n : Nat} {s t : St}, RunUntil step stop n s t →
      ∀ k, k ≤ n → ∃ u, RunS step k s u ∧ (0 < k → k < n → ¬ stop u)
  | _, _, _, .zero s, k, hk => ⟨s, by rw [Nat.le_zero.mp hk]; exact .zero s, fun h => by omega⟩
  | _, _, _, .succ (n := n) (u := u) hsu hns hr, k, hk => by
    cases k with
    | zero => exact ⟨_, .zero _, fun h => by omega⟩
    | succ k =>
      obtain ⟨w, hw, hnw⟩ := runUntil_prefix hr k (by omega)
      refine ⟨w, .succ hsu hw, fun _ hlt => ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · cases hw; exact hns (by omega)
      · exact hnw hpos (by omega)

/-- The full run to the first stop is a `RunS`. -/
theorem runS_of_runUntil {St : Type} {step : St → St → Prop} {stop : St → Prop} {n : Nat}
    {s t : St} (h : RunUntil step stop n s t) : RunS step n s t := by
  induction h with
  | zero s => exact .zero s
  | succ hsu _ _ ih => exact .succ hsu ih

/-- A `RunS` of steps that are user cycles of the projections is a `RunG` of the projections. -/
theorem runG_of_runS {St : Type} {step : St → St → Prop} {R : State → State → Prop}
    (π : St → State) (hstep : ∀ a b, step a b → R (π a) (π b)) {n : Nat} {s t : St}
    (h : RunS step n s t) : RunG R n (π s) (π t) := by
  induction h with
  | zero s => exact .zero _
  | succ hsu _ ih => exact .succ (hstep _ _ hsu) ih

section Hold
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
  (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)

/-- **The bridge** (D2497 P3): a summary that `Holds` meets the v2 contract `Cw` at its entry,
for any state type that projects to `State` with user-cycle steps. -/
theorem satisfiesSafeW_of_holds {St σ : Type} (π : St → State) {step : St → St → Prop}
    (hstep : ∀ a b, step a b → UserCycle real inv (π a) (π b))
    {content : St → VA → Option (BitVec 8)} {KW : VA → Prop}
    {Resv : CallViewW → Nat → Prop} {Terminal : St → Prop}
    (C : Summary) (Cw : CallContractW σ) (hH : Holds I hI real inv C)
    (hent : ∀ s ret g, CallEntryW (userCallView ∘ π) Resv C.entry Cw s ret g →
      Hyp I hI real inv C (π s))
    (hret : ∀ s ret g t, CallEntryW (userCallView ∘ π) Resv C.entry Cw s ret g →
      Hyp I hI real inv C (π s) → Returns C (π s) (π t) →
      ReturnFactsW (userCallView ∘ π) content KW Cw s g t) :
    SatisfiesSafeW step (userCallView ∘ π) content KW Resv Terminal C.entry Cw := by
  intro s ret g hE n t hrun
  have hyp := hent s ret g hE
  have hlr : (π s).regs.gpr[30] = ret := hE.2.1
  have hnr : ¬ C.Region ret := hlr ▸ hyp.2.2.2.2
  -- a run of `m ≤ fuel` cycles: in `Region` before `fuel`, returned at `fuel`
  have hall := hH.2.1 (π s)
  rcases Nat.lt_or_ge (C.fuel (π s)) n with hgt | hle
  · -- longer than `fuel`: the state at `fuel` is a stop strictly inside the run
    exfalso
    obtain ⟨u, hu, hnu⟩ := runUntil_prefix hrun (C.fuel (π s)) (Nat.le_of_lt hgt)
    have hR := ((hall (C.fuel (π s)) (π u) hyp (Nat.le_refl _)
      (runG_of_runS π hstep hu)).2 rfl).1
    rcases Nat.eq_zero_or_pos (C.fuel (π s)) with h0 | hpos
    · rw [h0] at hu; cases hu
      have hpc := hR.1
      have : C.Region (π s).regs._PC := by rw [hyp.1]; exact hH.2.2.1
      exact hnr (hlr ▸ hpc ▸ this)
    · refine hnu hpos hgt (Or.inl ⟨?_, ?_⟩)
      · show (π u).regs._PC = ret; rw [hR.1, hlr]
      · show (π u).regs.SP_EL0 = (π s).regs.SP_EL0; exact hR.2.2.1.2.1
  · have hr := hall n (π t) hyp hle (runG_of_runS π hstep (runS_of_runUntil hrun))
    rcases Nat.lt_or_ge n (C.fuel (π s)) with hlt | hge
    · refine Or.inr (Or.inl fun hR => hnr ?_)
      have hpc : (π t).regs._PC = ret := hR.1
      exact hpc ▸ hr.1 hlt
    · exact Or.inr (Or.inr (hret s ret g t hE hyp (hr.2 (Nat.le_antisymm hle hge)).1))

end Hold
end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Bridge
