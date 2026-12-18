/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Reached
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Stop
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Cycle
public import CertiFFI.Card.Execution.Release.Export.SveSelectedOutcome
public import CertiFFI.Card.Execution.Release.Export.SveSuffixLog
public import IsaWitness.Chip.Interface.SveV1.BI
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Step.Export.S3Prefix
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.UserIrqEvents
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.C2
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Export.NoUserFrames

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView
set_option autoImplicit false
attribute [local instance] stepSupplier
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Std.Leak CertiFFI.Card.Execution.Std.Leak
open IsaWitness.Std.Translate IsaWitness.Std.Exception.SvcDecode
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
open IsaWitness.ModelIface.Step.Leak.L3A

theorem storeBiCycle {real : Type} [SailReal real] {s t : State} {w : BitVec 32}
    (start : TransferStart .st1bBi s w)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    let p := planOf s w true true
    (t.regs.PSTATE.EL = EL0 ∧ cycleA64Word s = some w ∧
      Observed dataVATraceV3 s t p true p.lanes ∧
      (DescDisjoint s → El0PAInjOn s (fun a => a ∈ p.lanes.map p.va) →
        ∀ i ∈ p.lanes, ∀ pa, el0WritePA? s (p.va i) = some pa →
          t.mem.get? pa = some (sourceByte s w p i))) ∨
    (t.regs.PSTATE.EL ≠ EL0 ∧ TransferFault dataVATraceV3 s t p true) := by
  obtain ⟨c, acc, H⟩ := start.fetch
  obtain ⟨y, top, _, split⟩ :=
    sveCycleFacts real H start.matched start.aligned start.view .st1bBi start.hit
  rw [ok] at top
  cases top
  rcases split with ⟨absent, _⟩ | ⟨seen, drawn, f, x, reach, _⟩
  · have level := (preempted H start.matched start.aligned start.view ok absent).1
    obtain ⟨⟨δ, log⟩, _, nil⟩ :=
      interruptEvents H start.matched start.aligned start.view ok absent
    rw [eventDelta_of_append log] at nil
    exact .inr ⟨level, .inl ⟨δ, log, nil⟩⟩
  obtain ⟨z, ran, _, exit, iff⟩ := reachedOutcome (real := real) H start.matched reach start.hit
  rw [ok] at ran
  cases ran
  rcases reachedStoreBi (real := real) H start reach with stop | result
  · obtain ⟨quiet, above, _⟩ := byteStopEffects H start.matched start.host start.aligned
      start.view reach stop exit
    exact .inr ⟨above, .inl quiet⟩
  have post := (selectedAtReach (real := real) H start.matched reach start.hit).1
  obtain ⟨pre, noRead⟩ := reachEvents H reach start.host start.aligned start.view
  obtain ⟨suffix, idle⟩ := releaseLog (reachedPhase H reach).2 post exit
  let p := planOf s w true true
  let decode : SailM Unit := __DecodeExecute (real := real) .__A64 w
  have lift {u : State} (eq : resultState (decode x) = u) {ids : List Nat}
      (body : Observed dataVATraceV3 x u p true ids) :
      Observed dataVATraceV3 s t p true ids := by
    subst u
    obtain ⟨δ, log, data⟩ := body
    have mid := EventsPrefix.of_append log
    obtain ⟨ys, events⟩ := (pre.trans mid).trans suffix
    refine ⟨ys, events, ?_⟩
    rw [← eventDelta_of_append events, (pre.trans mid).eventDelta_append suffix,
      pre.eventDelta_append mid, Leak.dataVATraceV3_append,
      Leak.dataVATraceV3_append, noRead,
      eventDelta_of_append log, data, idle, List.append_nil, List.nil_append]
  rcases result with ⟨u, normal, data, read⟩ | ⟨u, err, fault⟩
  · have heq : resultState (decode x) = u := by unfold decode; rw [normal]; rfl
    refine .inl ⟨iff.mpr ⟨u, normal⟩, seen, lift heq data, ?_⟩
    rcases exit with ⟨a, v, run, pmu, done⟩ | ⟨_, _, bad, _⟩
    · rw [normal] at run
      cases run
      cases post.outcome with
      | normal _ eq live =>
        rw [normal] at eq
        cases eq
        rw [(retiredMemory live.1 pmu done).1]
        exact read
      | undef _ eq _ | taken _ eq _ => rw [normal] at eq; cases eq
    · rw [normal] at bad; cases bad
  · have heq : resultState (decode x) = u := by unfold decode; rw [err]; rfl
    refine .inr ⟨?_, ?_⟩
    · intro user
      obtain ⟨_, normal⟩ := iff.mp user
      rw [err] at normal; cases normal
    · rcases fault with quiet | ⟨done, i, rest, split, log⟩
      · exact .inl (lift heq quiet)
      · exact .inr ⟨done, i, rest, split, lift heq log⟩

theorem storeTraceFactsBI : StoreTraceFactsBI dataVATraceV3 where
  failed := by
    intro real inst s t w start ok above
    rcases storeBiCycle start ok with ⟨user, _⟩ | ⟨_, fault⟩
    · exact (above user).elim
    · exact fault

theorem storeFactsBI : StoreFactsBI dataVATraceV3 where
  retired := by
    intro real inst s t w start ok user
    rcases storeBiCycle start ok with ⟨_, receipt⟩ | ⟨above, _⟩
    · exact receipt
    · exact (above user).elim
  prefixTaken := fun real inst _ _ _ start ok above =>
    storeFaultTake (storeTraceFactsBI.failed real start ok above)

end CertiFFI.Card.Rules.Std.SveV1
