/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.CycleExplicitV3Compat
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.EventsPrefix
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Trace
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Handler
public import CertiFFI.Card.Execution.Release.Export.SveExit
public import CertiFFI.Card.Execution.Release.Export.SveSelected
public import IsaWitness.Release.Export.UserSveInterrupt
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
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Std.Leak
open IsaWitness.Std.Translate IsaWitness.Std.Exception.SvcDecode
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {real : Type} [SailReal real] {w : BitVec 32} {k : DeltaKey} {s f x : State}
  {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}

theorem reachUpdate (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w) :
    ∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, u) ∧
      x.mem = applyUpdate c.ee s.mem u := by
  obtain ⟨m, rf, fetch, mid⟩ := reach
  obtain ⟨_, phase, _, _, _, _, _, alt, mem, pa, a, g, p, ok, updated, _⟩ :=
    fetchInstrOk IsaWitness.ModelIface.Arch.S3Fetch.Facts.singleAlt
      IsaWitness.Export.S4.s4_fetchInstr H rf fetch
  obtain ⟨_, step, _, hm, _⟩ :=
    IsaWitness.ModelIface.Step.S3ExecChain.Facts.userMid_step f .__A64 w phase
  rw [mid] at step
  cases step
  refine ⟨pa, alt.update, ?_, hm.trans updated⟩
  have len := IsaWitness.ModelIface.Arch.S3Fetch.Facts.singleAlt _ _ _ _ H.noResidual
  have one : (translate c (memOf s) (accessOf acc true) s.regs._PC).alts = [alt] := by
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp len
    rw [hy] at mem ⊢
    rw [List.mem_singleton.mp mem]
  rw [← IsaWitness.ModelIface.Arch.S3Fetch.Facts.ifetchAcc_access H.hacc]
  unfold okResult
  rw [one]
  rcases alt with ⟨o, u⟩
  simp only at ok
  subst ok
  rfl

theorem registerSuffix (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (key : RegisterKey k) (hit : w &&& k.desc.mask = k.desc.value)
    (reach : ReachExec s f x drawn w) :
    ∃ t, BttNotReset t.regs ∧
      RetireOrTaken (__DecodeExecute (real := real) .__A64 w) drawn x t := by
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase, _, _, inv⟩ := sveFetchFrame H reach mem
  obtain ⟨mt, enc⟩ := reachedMatch H matched reach
  have ready := (reachedReady H reach).1 k
  have act : active w none k = true := by
    have pos := (selectIff.mp (entryIff.mpr hit)).2
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hit, decide_eq_true pos⟩
  obtain ⟨_, result, _, btt⟩ := registerRelease (real := real) key act ready phase enc mt
  cases result with
  | normal z ok live =>
    obtain ⟨u, t, event, done, kept, _⟩ := finishRetired live
    exact ⟨t, kept, .inl ⟨z, u, ok, event, done⟩⟩
  | undef z bad live =>
    have sync := (registerHandler key hit ready phase enc mt inv bad rfl).1
    obtain ⟨t, handler, kept, _⟩ := finishUndefined live sync drawn.1 drawn.2
    exact ⟨t, kept, .inr ⟨_, z, bad, .inr ⟨rfl, handler⟩⟩⟩
  | taken z bad live =>
    have hb := btt phase.1.btt
    rw [bad] at hb
    obtain ⟨t, done, kept, _⟩ := finishTaken (z := z)
      ((cycleEpilogueReady_iff z).2 ⟨live.1, fun e => (cycleEndRouting_iff z).2 (live.2 e)⟩) hb
    exact ⟨t, kept, .inr ⟨_, z, bad, .inl ⟨rfl, done⟩⟩⟩

open ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Step.Cycle.L3A

private theorem undefinedMemory {z t : State} {enc : __InstrEnc} {word : BitVec 32}
    (live : CycleExecReady z) (cfg : CycleSynchronousEntryConfig z.regs)
    (handler : execHandler enc word (.Error_Undefined ()) z =
      .error (.User (.Error_ExceptionTaken ())) t) : t.mem = z.mem := by
  have a64 : UsingAArch32 () z = .ok false z :=
    IsaWitness.Std.Exception.usingAArch32_false z live.1.user.aarch64
      (by simp [live.1.user.aa64el0])
  have trapped : ((IsSEE (.Error_Undefined ()) || IsUNDEFINED (.Error_Undefined ())) ||
      IsUNPREDICTABLE (.Error_Undefined ())) = true := rfl
  simp only [execHandler, trapped, ite_true, Bind.bind, EStateM.bind, a64,
    Bool.false_eq_true, ite_false] at handler
  obtain ⟨_, _, _, _, _, _, same, _, _, _, fault, _, receipt, _⟩ :=
    IsaWitness.ModelIface.Step.S3Undef.Facts.undef_take z live cfg.1 cfg.2.1
  rw [fault] at handler
  cases handler
  obtain ⟨_, _, _, _, _, _, _, _, _, mem, _⟩ := receipt
  exact mem.trans same.2.1

theorem registerPost (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (key : RegisterKey k) (hit : w &&& k.desc.mask = k.desc.value)
    (reach : ReachExec s f x drawn w) {t : State}
    (exit : RetireOrTaken (__DecodeExecute (real := real) .__A64 w) drawn x t) :
    t.mem = x.mem ∧ EventsPrefix x t ∧ dataVATraceV3 (eventDelta x t) = [] := by
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase, _, _, inv⟩ := sveFetchFrame H reach mem
  obtain ⟨mt, enc⟩ := reachedMatch H matched reach
  have ready := (reachedReady H reach).1 k
  have result := registerResult (real := real) key hit ready phase enc mt
  have frame := registerFrameLog (real := real) key hit ready phase enc mt
  have join {z : State} (eq : z.events = x.events) (hm : z.mem = x.mem)
      (last : t.mem = z.mem) (pre : EventsPrefix z t)
      (q : dataVATraceV3 (eventDelta z t) = []) :
      t.mem = x.mem ∧ EventsPrefix x t ∧ dataVATraceV3 (eventDelta x t) = [] := by
    obtain ⟨_, _, b⟩ := IsaWitness.ModelIface.Step.Leak.L3A.noDataV3_of_events_eq eq
    have a := EventsPrefix.of_eq eq
    refine ⟨last.trans hm, a.trans pre, ?_⟩
    rw [a.eventDelta_append pre, dataVATraceV3_append, b, q, List.nil_append]
  rcases exit with ⟨z, u, run, pmu, done⟩ | ⟨ex, z, run, h⟩
  · rw [run] at result frame
    cases result with
    | normal _ eq live =>
      cases eq
      obtain ⟨pre, _, quiet⟩ := retire_noDataV3 live.1 pmu done
      exact join (z := z) frame.1 frame.2.1 (retiredMemory live.1 pmu done).1 pre quiet
    | _ => contradiction
  · rw [run] at result frame
    cases result with
    | normal _ eq _ => cases eq
    | undef _ eq live =>
      cases eq
      rcases h with ⟨bad, _⟩ | ⟨_, handler⟩
      · cases bad
      have cfg := (registerHandler key hit ready phase enc mt inv run rfl).1
      obtain ⟨pre, quiet⟩ := undefinedEvents live cfg handler
      exact join (z := z) frame.1 frame.2.1 (undefinedMemory live cfg handler) pre quiet
    | taken _ eq live =>
      cases eq
      rcases h with ⟨_, done⟩ | ⟨bad, _⟩
      · obtain ⟨pre, quiet⟩ := takenEvents live.1 done
        exact join (z := z) frame.1 frame.2.1 (endMemory live.1 done).1 pre quiet
      · cases bad

theorem registerCycleEvents (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (key : RegisterKey k) (hit : w &&& k.desc.mask = k.desc.value) :
    ∃ final, (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
      BttNotReset final.regs ∧ EventsPrefix s final ∧
      dataVATraceV3 (eventDelta s final) = [] ∧
      ((cycleA64Word s = none ∧ final.mem = s.mem) ∨
       (cycleA64Word s = some w ∧ ∃ pa u,
         okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, u) ∧
         final.mem = applyUpdate c.ee s.mem u)) := by
  obtain ⟨t, ok, kept, path⟩ := selectedCycle (real := real) H matched aligned view hit
    (fun reach => registerSuffix H matched key hit reach)
  refine ⟨t, ok, kept, ?_⟩
  rcases path with ⟨absent, _, _, _⟩ | ⟨obs, drawn, f, x, reach, _, _, exit⟩
  · obtain ⟨pre, _, quiet⟩ := interruptEvents H matched aligned view ok absent
    obtain ⟨_, _, _, _, _, _, _, _, _, _, receipt, _⟩ :=
      preempted H matched aligned view ok absent
    obtain ⟨_, _, _, _, _, _, _, _, _, mem, _⟩ := receipt
    exact ⟨pre, quiet, .inl ⟨absent, mem⟩⟩
  · obtain ⟨pre, left⟩ := reachEvents H reach host aligned view
    obtain ⟨mem, post, right⟩ := registerPost H matched key hit reach exit
    obtain ⟨pa, u, tr, update⟩ := reachUpdate H reach
    refine ⟨pre.trans post, ?_, .inr ⟨obs, pa, u, tr, mem.trans update⟩⟩
    rw [pre.eventDelta_append post, dataVATraceV3_append, left, right, List.nil_append]

end CertiFFI.Card.Rules.Std.SveV1
