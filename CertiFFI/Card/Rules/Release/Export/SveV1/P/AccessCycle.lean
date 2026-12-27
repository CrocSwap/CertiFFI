/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Gate
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
public import IsaWitness.Release.Export.SveControls
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Cycle
public import IsaWitness.Cycle.Export.SveV1.V.Prefix
public import IsaWitness.Release.Export.UserSveInterrupt
public import IsaWitness.Release.Export.SvePreempt
public import IsaWitness.Release.Export.UserSveReached
public import IsaWitness.Release.Export.SveRegisterCycleLog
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

open IsaWitness.Std.SveV1 (gateTrace lengthGateTrace reachedRegister registerAtReach registerCycle releaseSuffix)
open IsaWitness.Std.SveV1.TerminalExit (normal taken undef)
public section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1.SelectedRelease
open IsaWitness.Std.SveV1.TerminalExit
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

theorem libcGateReceipt {z : State} {floor : Option Int}
    (live : k = .cntb ∨ k = .whilelo)
    (sel : select w floor = some (.extra k))
    (ready : Ready k s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s =
      .error (.User (.Error_ExceptionTaken ())) z) :
    SveGateReceipt (Register.SEE.set k.desc.see s.regs) z := by
  let x := {s with regs := Register.SEE.set k.desc.see s.regs}
  have ph := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready k.desc.see phase
  rcases live with rfl | rfl
  · exact gateTrace (s := x) (featureAt s.regs .FEAT_BTI) ph matched
      (cntbGateError sel ready phase enc matched ran).2.2
  · exact lengthGateTrace (s := x) (featureAt s.regs .FEAT_BTI) ph matched
      (whileloGateError sel ready phase enc matched ran).2.2

theorem libcAccessCycle (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (live : k = .cntb ∨ k = .whilelo) (hit : w &&& k.desc.mask = k.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (obs : cycleA64Word s = some w) (above : t.regs.PSTATE.EL ≠ EL0) :
    ∃ drawn f x z, ReachExec s f x drawn w ∧
      (((__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
        .error (.User (.Error_Undefined ())) z ∧
        execHandler drawn.1 drawn.2 (.Error_Undefined ()) z =
          .error (.User (.Error_ExceptionTaken ())) t) ∨
       ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
        .error (.User (.Error_ExceptionTaken ())) z ∧ userEnd z = .ok () t ∧
        SveGateReceipt (Register.SEE.set k.desc.see x.regs) z)) := by
  have key : RegisterKey k := by rcases live with rfl | rfl <;> trivial
  obtain ⟨y, ran, _, path⟩ := registerCycle (real := real) H matched aligned view key hit
  rw [ok] at ran
  cases ran
  rcases path with ⟨absent, _⟩ | ⟨_, drawn, f, x, reach, sel, _⟩
  · rw [obs] at absent
    contradiction
  have post := (registerAtReach (real := real) H matched reach key hit).toRegisterRelease
  obtain ⟨phase, cfg⟩ := reachedPhase H reach
  obtain ⟨a, _, result, iff⟩ := releaseSuffix drawn phase cfg post
  have top := topOfOutcome reach H.ready.cfg.debugOff result
  rw [ok] at top
  cases top
  rcases result with ⟨u, _, run, _⟩ | ⟨ex, z, err, tail⟩
  · exact (above (iff.mpr ⟨u, run⟩)).elim
  refine ⟨drawn, f, x, z, reach, ?_⟩
  rcases tail with ⟨taken, done⟩ | ⟨rfl, handler⟩
  · cases post.terminal with
    | normal _ eq _ => rw [err] at eq; cases eq
    | undef _ eq _ =>
      rw [err] at eq
      cases eq
      cases taken
    | taken _ eq _ _ =>
      rw [err] at eq
      cases eq
      obtain ⟨ready, _, enc, mt⟩ := reachedRegister H reach matched
      exact .inr ⟨err, done, libcGateReceipt live sel (ready k) phase enc mt err⟩
  · exact .inl ⟨err, handler⟩

end CertiFFI.Card.Rules.Std.SveV1
