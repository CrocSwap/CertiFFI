/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CT0VDefs
public import CertiFFI.Card.Rules.Release.TwoRun.CT0

/-!
# `Release.TwoRun.CT0V`: CT0 over indexed labels, a fixed step count (review-ct HIGH-2, MED-1)

`CT0ClaimV real inv er L N`: one label per step index (`L i` before step `i`), so a register can
be public at one word (an address base) and secret later (a result), and the run has a fixed
length `N` (straight-line constant-time code: entry to return, no `∀ n`). From states related at
`L 0`, an `N`-step user run of the first gives an `N`-step run of the second with equal
observations, ending related at `L N`.

`ct0V_of_stepPairs`: from per-index lockstep (`LockstepV`) and per-index step pairings.
`ct0V_chain`: the chain of `ct0_chain` per index (post-reset label `L₀ i`), every open piece a
named per-index hypothesis (B4-LOCK `hlock`, SEE reset `hsee`, no SError `hns`, the instruction
step `hbody`: B3 + M3).
Nothing here is the CT0 claim.
-/

open IsaWitness.Release.TwoRun (hpoll_of_quiet topLevel_spair_ns)
public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Std.Cycle
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.TwoRun (pollLocs)
set_option autoImplicit false

/-- `CT0ClaimV` in expanded form. -/
theorem ct0ClaimV_iff {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} {L : Nat → SLab} {N : Nat} :
    CT0ClaimV real inv er L N ↔
      ∀ (s s' t : State), SLow (L 0) s s' → RunG (UserCycle real inv) N s t →
        ∃ t', RunG (UserCycle real inv) N s' t' ∧ SameObs er s t s' t' ∧ SLow (L N) t t' :=
  Iff.rfl

theorem ct0V_from {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} {L : Nat → SLab} {N : Nat} (hlock : LockstepV real inv L N)
    (hst : ∀ i, i < N → StepPair er (UserCycle real inv) (L i) (L (i + 1))) :
    ∀ (m k : Nat) (s s' t : State), k + m ≤ N → SLow (L k) s s' →
      RunG (UserCycle real inv) m s t →
      ∃ t', RunG (UserCycle real inv) m s' t' ∧ SameObs er s t s' t' ∧ SLow (L (k + m)) t t' := by
  intro m k s s' t hk hs hr
  induction hr generalizing k s' with
  | zero s => exact ⟨s', RunG.zero s', SameObs.nil rfl rfl, by simpa using hs⟩
  | @succ n _ u _ hstep _ ih =>
    obtain ⟨u', hu'⟩ := hlock k (by omega) _ _ _ hs hstep
    obtain ⟨ho, hl⟩ := hst k (by omega) _ _ _ _ hs hstep hu'
    obtain ⟨t', hr', ho', hl'⟩ := ih (k + 1) u' (by omega) hl
    refine ⟨t', RunG.succ hu' hr', ho.trans ho', ?_⟩
    have e : k + 1 + n = k + (n + 1) := by omega
    rw [← e]; exact hl'

/-- CT0, indexed, from per-index lockstep and step pairings. -/
theorem ct0V_of_stepPairs {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} {L : Nat → SLab} {N : Nat} (hlock : LockstepV real inv L N)
    (hst : ∀ i, i < N → StepPair er (UserCycle real inv) (L i) (L (i + 1))) :
    CT0ClaimV real inv er L N := by
  intro s s' t hs hr
  have h := ct0V_from hlock hst N 0 s s' t (by omega) hs hr
  simpa using h

/-- **CT0 chain, indexed**: per index `i < N`, the chain of `ct0_chain` from `L i` through the
post-reset label `L₀ i` to `L (i + 1)`; every open piece a named per-index hypothesis. -/
theorem ct0V_chain [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    {real : Type} [SailReal real] {inv : InventoryWitnesses} {er : Event → Event}
    {L L₀ : Nat → SLab} {N : Nat} (hle : ∀ i, i < N → (L₀ i).Le (L (i + 1)))
    -- deployment scope at each post-reset label
    (hoff : ∀ i, i < N → ∀ s, (L₀ i).sinv s → Debug.Off s)
    (hq : ∀ i, i < N → ∀ s, (L₀ i).sinv s → Debug.UserCtx s ∧
      featureAt s.regs .FEAT_NMI = false ∧
      IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs)
    (htme : ∀ i, i < N → ∀ s, (L₀ i).sinv s → featureAt s.regs .FEAT_TME = false)
    (hbtt : ∀ i, i < N → ∀ s, (L₀ i).sinv s → BttNotReset s.regs)
    -- the labels
    (hagreeP : ∀ i, i < N → ∀ s s' : State, SLow (L₀ i) s s' → Agree pollLocs s.regs s'.regs)
    (hsinvT : ∀ i, i < N → ∀ s t : State, (L₀ i).sinv s → t.regs = s.regs → t.mem = s.mem →
      (L₀ i).sinv t)
    -- OPEN B4-LOCK
    (hlock : LockstepV real inv L N)
    -- OPEN B4: SEE reset
    (hsee : ∀ i, i < N → ∀ s s', SLow (L i) s s' → SLow (L₀ i) (seeReset s) (seeReset s'))
    -- OPEN B4: no SError
    (hns : ∀ i, i < N → ∀ s, (L₀ i).sinv s → ∀ (b : Bool) (r : State),
      (do resetCheck; (userBody (real := real) : SailM Unit)) s ≠
        .error (.User (.Error_SError b)) r)
    -- OPEN B3 (+ M3): the instruction step at index `i`
    (hbody : ∀ i, i < N → SPairM er (L₀ i) (L₀ i) (L (i + 1)) Eq
      (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ())) :
    CT0ClaimV real inv er L N := by
  refine ct0V_of_stepPairs hlock ?_
  intro i hi
  have huser : ∀ s, (L₀ i).sinv s → Debug.UserCtx s := fun s h => (hq i hi s h).1
  have htop := topLevel_spair_ns (er := er) (hle i hi) (hoff i hi) huser (htme i hi)
    (hpoll_of_quiet (hq i hi))
    (fun _ => tpiChoicePair_discharged huser (htme i hi) (hagreeP i hi) (hsinvT i hi))
    (hbtt i hi) (hbody i hi) (hns i hi)
  exact stepPair_userCycle (hsee i hi) (stepPair_instrCycle htop)

end CertiFFI.Card.Rules.Release.TwoRun

namespace CertiFFI.Card.Rules.Release.TwoRun
open Sail ArmFull IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Cycle

/-- (CT0 O4a, ct-m3 tail) Introduction of `LockstepV` from its unfolded statement, for modules
that prove it from the cycle pairing (`CT0VL`). -/
theorem lockstepV_intro {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {L : Nat → SLab} {N : Nat}
    (h : ∀ i, i < N → ∀ s s' t, SLow (L i) s s' → UserCycle real inv s t →
      ∃ t', UserCycle real inv s' t') :
    LockstepV real inv L N := h

end CertiFFI.Card.Rules.Release.TwoRun
