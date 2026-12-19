/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.ByteSites
public import IsaWitness.Release.Export.SveV1.Libc
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Sites
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Fault
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.EndFlags
public import CertiFFI.Card.Execution.Release.Export.SveCycleFacts
public import IsaWitness.Release.Export.UserSveInterrupt
public import CertiFFI.Card.Execution.Release.Export.SvePreempt
public import IsaWitness.Release.Export.UserSveReached
public import CertiFFI.Card.Execution.Release.Export.SveRegisterCycleLog
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Step.Export.HalfA4
import IsaWitness.ModelIface.Step.Export.S3Prefix
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.UserIrqEvents
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.End
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Fetch
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Retire
import IsaWitness.Release.Export.UserSveMatched

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView Leak
open IsaWitness.Chip IsaWitness.Chip.GB10 Exception.SvcDecode
open IsaWitness.Forms.Impl.Forms.Sve (bytePrograms)
set_option autoImplicit false
set_option maxRecDepth 18000
attribute [local instance] stepSupplier

variable {real : Type} [SailReal real] {s t : State}
  {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {k : DeltaKey}

theorem selectedException (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (hit : w &&& k.desc.mask = k.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (obs : cycleA64Word s = some w) (above : t.regs.PSTATE.EL ≠ EL0) :
    ∃ drawn f x z, ReachExec s f x drawn w ∧
      (((__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
        .error (.User (.Error_Undefined ())) z ∧ execHandler drawn.1 drawn.2
          (.Error_Undefined ()) z = .error (.User (.Error_ExceptionTaken ())) t) ∨
       ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
        .error (.User (.Error_ExceptionTaken ())) z ∧ userEnd z = .ok () t)) := by
  obtain ⟨drawn, f, x, reach⟩ := observedReach H obs
  obtain ⟨post, _⟩ := selectedAtReach (real := real) H matched reach hit
  obtain ⟨phase, cfg⟩ := reachedPhase H reach
  obtain ⟨y, _, result, iff⟩ := releaseSuffix drawn phase cfg post
  have top := topOfOutcome reach H.ready.cfg.debugOff result
  rw [ok] at top
  cases top
  rcases result with ⟨a, _, run, _⟩ | ⟨ex, z, err, rest⟩
  · exact (above (iff.mpr ⟨a, run⟩)).elim
  refine ⟨drawn, f, x, z, reach, ?_⟩
  rcases rest with ⟨taken, done⟩ | ⟨rfl, handler⟩
  · have eq : ex = .Error_ExceptionTaken () := by cases ex <;> first | rfl | cases taken
    subst ex
    exact .inr ⟨err, done⟩
  · exact .inl ⟨err, handler⟩

theorem siteException (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (site : CertiFFI.Card.Rules.Std.SveV1.Libc.OperandSite w k)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (obs : cycleA64Word s = some w) (above : t.regs.PSTATE.EL ≠ EL0) :
    t.regs.gpr = s.regs.gpr ∧ t.regs.SP_EL0 = s.regs.SP_EL0 ∧
    t.regs.bank_BitVec_64 (Exception.elrOf t.regs.PSTATE.EL) = s.regs._PC ∧
    ∃ drawn f x z, ReachExec s f x drawn w ∧
      (z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
       z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V) ∧
      (((__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
        .error (.User (.Error_Undefined ())) z ∧ execHandler drawn.1 drawn.2
          (.Error_Undefined ()) z = .error (.User (.Error_ExceptionTaken ())) t) ∨
       ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
        .error (.User (.Error_ExceptionTaken ())) z ∧ userEnd z = .ok () t ∧
        SiteFault k w x z)) := by
  have hit := maskOfSelection (IsaWitness.Std.SveV1.Libc.selectedAt site.selected)
  obtain ⟨drawn, f, x, z, reach, paths⟩ := selectedException H matched hit ok obs above
  obtain ⟨ps, pc, gpr, stack, _⟩ := fetchView H reach
  rcases paths with ⟨bad, handler⟩ | ⟨bad, done⟩
  · obtain ⟨same, g, sp, addr, _⟩ := undefinedSaved H matched reach hit bad handler
    rw [same] at g sp addr
    refine ⟨g.trans gpr, sp.trans stack, addr.trans pc, drawn, f, x, z, reach, ?_,
      .inl ⟨bad, handler⟩⟩
    rw [same, ← ps]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · have detail := siteFault H matched reach site bad
    have trap := siteTrap detail
    obtain ⟨g, sp⟩ := trapBanks trap
    obtain ⟨addr, flags⟩ := trapControls trap
    obtain ⟨bank, level, ge, _, _, _, se, _⟩ :=
      endControls (takenIdle H matched reach hit bad) done
    refine ⟨ge.trans (g.trans gpr), se.trans (sp.trans stack), ?_, drawn, f, x, z, reach,
      ?_, .inr ⟨bad, done, detail⟩⟩
    · rw [bank, level]
      exact addr.trans pc
    · rw [← ps]
      exact flags

end CertiFFI.Card.Rules.Std.SveV1
