/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CycleTop
public import CertiFFI.Card.Rules.Release.TwoRun.CT0Defs
public import IsaWitness.Release.Export.TwoRunCycleTopNS
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleChoice

/-!
# `Release.TwoRun.CT0`: CT0's final statement and its chain, open pieces as hypotheses

**The statement** (`CT0Claim real inv er S`): from any two states related on public data
(`SLow S s s'`: the label's public registers and memory agree, its choice/occurrence counters
agree (`Low.choice`: claim condition `CC-TR-UNKNOWN`, `Std.TwoRun.OraclePublic`), and both
states are in the deployment scope `S.sinv`), if the first run takes `n` user steps
(`RunG (UserCycle real inv) n s t`: SEE reset, then one complete `.instr` cycle at EL0), then
the second run takes `n` user steps to some `t'`, the two runs' observations agree under the
observer `er` (`SameObs er s t s' t'`: the events each run appends are equal after `er`), and
the end states are again related (`SLow S t t'`).

The deployment scope sits in `S.sinv` (to align with TrustV: after the seal, in the card window,
no SPE/BRBE profiling session; here: `Debug.Off` (no self-hosted debug, PMU/SPE quiet),
`Debug.UserCtx` (EL0 AArch64), `FEAT_TME` off, `BttNotReset`, no FEAT_NMI, no interrupt pending
`QuietPend` (claim condition `CC-TR-IRQPUBLIC`)). The public set is the label's
(`CyclePubOK` gives the cycle's required public locations for `cyclePubE`).

**The chain** (`ct0_chain`): `runG` over `stepPair_userCycle` (SEE reset) over
`stepPair_instrCycle` over `topLevel_spair_ns` (draws, interrupt poll by `hpoll_of_quiet`, its
choices by `tpiChoicePair_discharged`, reset check, no SError, instruction step). Every OPEN
piece is a named hypothesis:
* `hlock` — **B4-LOCK** (reviewer-2 MED-1): related states step together;
* `hsee` — **B4**: the SEE reset keeps `SLow` (from `S` to the post-reset label `S₀`);
* `hns` — **B4**: no SError on the interrupt-caught block (`userBody_noSError_*`);
* `hbody` — **B3** (+ **M3**, **B5**): the instruction step pairs from `S₀` to `S`. Keep the
  PMU and SPE choice premises explicit when constructing this pairing. Blanket closure
  under CycleAmbient would allow EDSCR changes incompatible with Debug.Off.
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
open IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false

/-- CT0 from lockstep and a one-step pairing at a constant label. -/
theorem ct0_of_stepPair {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} {S : SLab} (hlock : Lockstep real inv S)
    (hst : StepPair er (UserCycle real inv) S S) : CT0Claim real inv er S := by
  intro n s s' t hs hr
  induction hr generalizing s' with
  | zero s => exact ⟨s', RunG.zero s', SameObs.nil rfl rfl, hs⟩
  | succ hstep _ ih =>
    rename_i u
    obtain ⟨u', hu'⟩ := hlock _ _ _ hs hstep
    obtain ⟨ho, hl⟩ := hst _ _ _ _ hs hstep hu'
    obtain ⟨t', hr', ho', hl'⟩ := ih u' hl
    exact ⟨t', RunG.succ hu' hr', ho.trans ho', hl'⟩

/-- **CT0 chain**, every open piece a named hypothesis (see the module doc). -/
theorem ct0_chain [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    {real : Type} [SailReal real] {inv : InventoryWitnesses} {er : Event → Event}
    {S S₀ : SLab} (hle : S₀.Le S)
    -- deployment scope at the post-reset label
    (hoff : ∀ s, S₀.sinv s → Debug.Off s)
    (hq : ∀ s, S₀.sinv s → Debug.UserCtx s ∧ featureAt s.regs .FEAT_NMI = false ∧
      IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs)
    (htme : ∀ s, S₀.sinv s → featureAt s.regs .FEAT_TME = false)
    (hbtt : ∀ s, S₀.sinv s → BttNotReset s.regs)
    -- the label (poll's read set public; the scope ignores the poll's choice updates)
    (hagreeP : ∀ s s' : State, SLow S₀ s s' → Agree pollLocs s.regs s'.regs)
    (hsinvT : ∀ s t : State, S₀.sinv s → t.regs = s.regs → t.mem = s.mem → S₀.sinv t)
    -- OPEN B4-LOCK
    (hlock : Lockstep real inv S)
    -- OPEN B4: SEE reset
    (hsee : ∀ s s', SLow S s s' → SLow S₀ (seeReset s) (seeReset s'))
    -- OPEN B4: no SError
    (hns : ∀ s, S₀.sinv s → ∀ (i : Bool) (r : State),
      (do resetCheck; (userBody (real := real) : SailM Unit)) s ≠
        .error (.User (.Error_SError i)) r)
    -- OPEN B3 (+ M3 in RET's decode rule, B5)
    (hbody : SPairM er S₀ S₀ S Eq (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ())) :
    CT0Claim real inv er S := by
  have huser : ∀ s, S₀.sinv s → Debug.UserCtx s := fun s h => (hq s h).1
  have htop := topLevel_spair_ns (er := er) hle hoff huser htme (hpoll_of_quiet hq)
    (fun _ => tpiChoicePair_discharged huser htme hagreeP hsinvT) hbtt hbody hns
  exact ct0_of_stepPair hlock (stepPair_userCycle hsee (stepPair_instrCycle htop))

end CertiFFI.Card.Rules.Release.TwoRun
