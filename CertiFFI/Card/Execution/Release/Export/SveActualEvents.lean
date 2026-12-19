/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveCycleFacts
public import CertiFFI.Card.Execution.Release.Export.SveDecoderLog
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.UserIrqEvents
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved

import IsaWitness.ModelIface.Step.Export.HalfA4
public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 Exception.SvcDecode Exception.Iesb Exception
set_option autoImplicit false
attribute [local instance] stepSupplier
open Leak
set_option maxRecDepth 18000
open IsaWitness.Forms.Impl.Forms.Sve (bytePrograms)
open IsaWitness.Std.Regime
set_option maxHeartbeats 600000

variable {real : Type} [SailReal real] {s f x z t : State}
  {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {k : DeltaKey}
  {drawn : __InstrEnc × BitVec 32}

theorem sveDecodeEnd : DecodeEndFacts := by
  apply decodeEndOfRelease
  intro real sr s x w start
  obtain ⟨⟨c, acc, H⟩, matched, ⟨k, hit⟩, ⟨f, drawn, reach⟩⟩ := start
  exact ⟨k.desc.see, (selectedAtReach (real := real) H matched reach hit).1⟩

theorem selectedUndefinedRoute (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (hit : w &&& k.desc.mask = k.desc.value) (matched : MatchesChipFull gb10 s.regs)
    (dec : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
      .error (.User (.Error_Undefined ())) z)
    (entry : execHandler drawn.1 drawn.2 (.Error_Undefined ()) z =
      .error (.User (.Error_ExceptionTaken ())) t) :
    let target := undefTarget (el2Enabled z).1 ((Register.HCR_EL2.get z.regs).getLsbD 27)
    ∃ (before : State) (rec : ExceptionRecord), before.regs = z.regs ∧ before.mem = z.mem ∧
      rec.exceptype = .Exception_Uncategorized ∧ (target = EL1 ∨ target = EL2) ∧
      AArch64_TakeException target rec z.regs._PC 0 before =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      Iesb.Receipt Iesb.entrySub target rec z.regs._PC 0 before t ∧
      t.regs.PSTATE.EL = target ∧ t.regs.bank_BitVec_64 (elrOf target) = z.regs._PC := by
  have start : DecoderStart s x w :=
    ⟨⟨c, acc, H⟩, matched, ⟨k, hit⟩, f, drawn, reach⟩
  obtain ⟨live, cfg⟩ := sveDecodeEnd.undefinedEntry real start dec
  exact undefinedRoute live cfg entry

theorem actualCycleEvents
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (k : DeltaKey) (hit : w &&& k.desc.mask = k.desc.value) :
    ∃ final, (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
      BttNotReset final.regs ∧ EventsPrefix s final ∧
      ((cycleA64Word s = none ∧ dataVATraceV3 (eventDelta s final) = []) ∨
       (cycleA64Word s = some w ∧ ∃ drawn f x, ReachExec s f x drawn w ∧
         let z := resultState ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x)
         EventsPrefix x z ∧ EventsPrefix z final ∧
           dataVATraceV3 (eventDelta s final) = dataVATraceV3 (eventDelta x z))) := by
  obtain ⟨final, run, reset, path⟩ := sveCycleFacts real H matched aligned view k hit
  rcases path with ⟨absent, req, _, poll⟩ | ⟨seen, draw, f, x, reach, _, _, exit⟩
  · obtain ⟨pre, _, quiet⟩ := pollEvents H matched poll
    exact ⟨final, run, reset, pre, .inl ⟨absent, quiet⟩⟩
  · have start : DecoderStart s x w :=
      ⟨⟨c, acc, H⟩, matched, ⟨k, hit⟩, f, draw, reach⟩
    have release := (selectedAtReach (real := real) H matched reach hit).1
    have body := decoderLog start release.outcome
    obtain ⟨⟨ys, eq⟩, quiet⟩ := releaseLog (reachedPhase H reach).2 release exit
    obtain ⟨pre, same⟩ := (reachQuiet H reach host aligned view).around body
      (t := final) ⟨ys, eq, by rw [← eventDelta_of_append eq]; exact quiet⟩
    exact ⟨final, run, reset, pre, .inr ⟨seen, draw, f, x, reach, body, ⟨ys, eq⟩, same⟩⟩

end CertiFFI.Card.Execution.Std.SveV1
