/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.ByteSites
public import IsaWitness.Release.Export.SveV1.Libc
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Sites
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.End
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Fetch
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Retire
public import IsaWitness.Release.Export.UserSveMatched
public import IsaWitness.Release.Export.SveActualEvents
public import IsaWitness.Release.Export.SveGateClass
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Exception
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Cycle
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

open IsaWitness.Std.SveV1 (releaseSuffix selectedAtReach)
open IsaWitness.Std.SveV1.RegisterExit (normal taken undef)
public section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1.RegisterExit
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

open IsaWitness.Std.SimdLength
variable {real : Type} [SailReal real] {s f x z t : State} {w : BitVec 32}
  {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}

theorem reachedLateExit {k : DeltaKey} (H : FetchHyp s c acc)
    (reach : ReachExec s f x drawn w) (matched : MatchesChipFull gb10 s.regs)
    (hit : w &&& k.desc.mask = k.desc.value)
    (dec : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
      .error (.User (.Error_ExceptionTaken ())) z) :
    cycleA64Word s = some w ∧ CycleEpilogueReady z ∧
      ∃ final, (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
        userEnd z = .ok () final ∧ final.mem = z.mem ∧ final.tags = z.tags := by
  have post := (selectedAtReach (real := real) H matched reach hit).1
  have live : CycleEpilogueReady z := by
    cases post.outcome with
    | normal _ eq _ | undef _ eq _ => rw [dec] at eq; cases eq
    | taken _ eq ready => rw [dec] at eq; cases eq; exact ready
  obtain ⟨phase, cfg⟩ := reachedPhase H reach
  obtain ⟨final, _, result, _⟩ := releaseSuffix drawn phase cfg post
  refine ⟨reachObserved H reach, live, final, topOfOutcome reach H.ready.cfg.debugOff result, ?_⟩
  rcases result with ⟨_, _, run, _⟩ | ⟨ex, u, run, rest⟩
  · rw [dec] at run; cases run
  · rw [dec] at run; cases run
    rcases rest with ⟨_, done⟩ | ⟨bad, _⟩
    · exact ⟨done, endMemory live.1 done⟩
    · cases bad

theorem storeLateExit (H : FetchHyp s c acc) (reach : ReachExec s f x drawn 0xe400e000#32)
    (matched : MatchesChipFull gb10 s.regs)
    (dec : (__DecodeExecute (real := real) .__A64 0xe400e000#32 : SailM Unit) x =
      .error (.User (.Error_ExceptionTaken ())) z) :
    cycleA64Word s = some 0xe400e000#32 ∧ CycleEpilogueReady z ∧
      ∃ final, (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
        userEnd z = .ok () final ∧ final.mem = z.mem ∧ final.tags = z.tags :=
  reachedLateExit (k := .st1bBi) H reach matched (by decide) dec

theorem storeAbortCycle (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (site : CertiFFI.Card.Rules.Std.SveV1.Libc.OperandSite w DeltaKey.st1bBi)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (obs : cycleA64Word s = some w) (above : t.regs.PSTATE.EL ≠ EL0) :
    ∃ drawn f x z, ReachExec s f x drawn w ∧
      (((__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
        .error (.User (.Error_Undefined ())) z ∧ execHandler drawn.1 drawn.2
          (.Error_Undefined ()) z = .error (.User (.Error_ExceptionTaken ())) t) ∨
       ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
        .error (.User (.Error_ExceptionTaken ())) z ∧ userEnd z = .ok () t ∧
        let entry := Register.SEE.set DeltaKey.st1bBi.desc.see x.regs
        SveGateReceipt entry z ∨
          ∃ (a : St1bBi.Fields) (u : State), St1bBi.encode a = w ∧ St1bBi.width a = 8 ∧
            a.rn.toNat ≠ 31 ∧ u.regs = entry ∧ u.mem = x.mem ∧ CycleExecReady u ∧
            (St1bBi.finish a (lengthAt x.regs).toNat).run u =
              .error (.User (.Error_ExceptionTaken ())) z ∧
            St1bBi.St1bBiFault a (lengthAt x.regs).toNat u z)) := by
  obtain ⟨_, _, _, drawn, f, x, z, reach, _, paths⟩ := siteException H matched site ok obs above
  refine ⟨drawn, f, x, z, reach, paths.imp_right ?_⟩
  rintro ⟨dec, done, fault⟩
  rcases fault with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, result⟩
  all_goals first | cases bad | exact ⟨dec, done, result⟩

end CertiFFI.Card.Rules.Std.SveV1
