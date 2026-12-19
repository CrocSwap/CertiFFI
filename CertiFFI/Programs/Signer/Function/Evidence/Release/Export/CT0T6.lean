/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6Bound
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6
/-!
# `Release.Export.CT0T6`: the indexed CT0 claim from per-word card facts (D2122 T6 (3))

`ct0V_of_words`: for `N` words `w k` with card labels `L k` (boundary), `D k` (decode start and
error label) and `E k` (decode end), the indexed CT0 claim `CT0ClaimV real inv eraseValue L N`
holds, stated unfolded (`ct0ClaimV_iff`): every `N`-cycle user run from `s` has a partner run from
any `s'` with `SLow (L 0) s s'`, with the same observations, ending `SLow (L N)`. The premises are
the card's per-word facts (`Release.TwoRun.CT0T6.ct0V_of_words`), and every label's public
registers lie in `pubBound` (`cyclePubP` and `InGuardedPage`; `hpubP`, `hpubLP`); the control
reads the G4 choice frames need the
two runs to agree on are in `cyclePubP` too (the first conjunct, decided). Interrupt arrival is not
public here: the interrupt poll is taken only where both runs' polls return `false`, and the
taken/not-taken split belongs to the environment's event model.

**Scope (Doug D2278, trust-surface row D-LEAKCONTRACT).** (1) Leakage contract: CT0's observation
is the Sail-level instruction trace, addresses/memory-system events and architectural public
state; we ASSUME hidden microarchitectural state (caches, TLBs, predictors, prefetchers) is a
function of that observation and the public starting state, never of data values
(hardware-software leakage contract). Not an Arm guarantee; known counterexample class:
data-memory-dependent prefetchers. (2) Per-cycle exclusion, an intended abstraction: `UserCycle`
does not run `__CycleEnd` (PMU/SPE cycle, system counter): architectural event counts are
trace-determined; cycle counter/timers are timing (CT1/CT-T); microarchitectural event counters
fall under the leakage contract.
-/

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6
open IsaWitness.Release IsaWitness.Release.Export
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate IsaWitness.Std.Leak
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.Release.TwoRun CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6
set_option autoImplicit false

/-- `pubBound`'s only entry outside `cyclePubP` is `InGuardedPage` (any further entry fails
this). -/
theorem pubBound_extra :
    pubBound.filter (fun l => !decide (l ∈ cyclePubP)) = [.bBool .InGuardedPage] := by
  rw [pubBound, List.filter_append, List.filter_eq_nil_iff.2 (fun l hl => by simp [hl])]
  decide +kernel

/-- **CT0 T6 (3).** See the module docstring. -/
theorem ct0V_of_words {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {L D E : Nat → SLab} {w : Nat → BitVec 32} {N : Nat}
    (hdec : ∀ k, k < N → SPairM eraseValue (D k) (D k) (E k) Eq
      (__DecodeExecute (real := real) .__A64 (w k) : SailM Unit)
      (__DecodeExecute (real := real) .__A64 (w k)))
    (hok : ∀ k, k < N → ∀ s, (D k).sinv s →
      ∃ t, (__DecodeExecute (real := real) .__A64 (w k) : SailM Unit) s = .ok () t)
    (hsee : ∀ k, k < N → ∀ s s', SLow (L k) s s' →
      SLow (D k) (seeReset s) (seeReset s') ∧
        IsaWitness.Release.TwoRun.FetchReady (D k).lab.pubMem (seeReset s) ∧
        IsaWitness.Release.TwoRun.FetchReady (D k).lab.pubMem (seeReset s'))
    (hup : ∀ k, k < N → ∀ s t, (L k).sinv s → UserCycle real inv s t → (L (k + 1)).sinv t)
    (hprog : ∀ k, k < N → ∀ s, (L k).sinv s → ∃ t, UserCycle real inv s t)
    (hElab : ∀ k, k < N → (E k).lab = (L (k + 1)).lab)
    (hDlow : ∀ k, k < N → ∀ s s', Low (D k).lab s s' → Low (L (k + 1)).lab s s')
    (hLinv : ∀ k, k < N → ∀ r, (L (k + 1)).lab.inv r)
    (hDinv : ∀ k, k < N → ∀ r : Regs, r.PSTATE.BTYPE = 0#2 → (D k).lab.inv r)
    (hcore : ∀ k, k < N → ∀ s, (D k).sinv s → WordCore (w k) s)
    (hend : ∀ k, k < N → ∀ s, (E k).sinv s → EndCore s)
    (hfrR : ∀ k, k < N → ∀ s t, (D k).sinv s → ObsKeep s t → t.mem = s.mem →
      (t.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» ∨
        t.regs.«__ThisInstrEnc» = .__A64) →
      WordCore (w k) t → (D k).sinv t)
    (hfrF : ∀ k, k < N → ∀ s t (c : Cfg) pa upd, (D k).sinv s → ObsKeep s t →
      cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c →
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd) →
      t.regs = fetchInstrRegs s.regs
        (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)) →
      t.mem = applyUpdate c.ee s.mem upd → WordCore (w k) t → (D k).sinv t)
    (hwalk : ∀ k, k < N → ∀ s s', SLow (D k) s s' →
      IsaWitness.ModelIface.Step.TwoRun.WalkCongr.WalkRegsEqHDE s.regs s'.regs)
    (hpcPub : ∀ k, k < N → Loc.field ._PC ∈ (D k).lab.pub)
    (hpub : ∀ k, k < N → CyclePubOK (D k).lab.pub)
    (hpubL : ∀ k, k < N → CyclePubOK (L (k + 1)).lab.pub)
    (hpubR : ∀ k, k < N → ∀ l ∈ ctlReads, l ∈ (D k).lab.pub)
    (hpubP : ∀ k, k < N → ∀ l ∈ (D k).lab.pub, l ∈ pubBound)
    (hpubLP : ∀ k, k ≤ N → ∀ l ∈ (L k).lab.pub, l ∈ pubBound) :
    (∀ l ∈ ctlReads, l ∈ cyclePubP) ∧
      ∀ (s s' t : State), SLow (L 0) s s' → RunG (UserCycle real inv) N s t →
        ∃ t', RunG (UserCycle real inv) N s' t' ∧ SameObs eraseValue s t s' t' ∧
          SLow (L N) t t' :=
  ⟨ctlReads_sub_cyclePubP, CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6.ct0V_of_words hdec hok hsee hup hprog
    hElab hDlow hLinv hDinv hcore hend hfrR hfrF hwalk hpcPub hpub hpubL hpubR⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6
