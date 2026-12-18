/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Frame
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Lanes
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.FinishBanks
public import IsaWitness.ModelIface.Decode.Export.SveV1.L.Drop
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
public import CertiFFI.Card.Execution.Release.Export.SveCycleTrace
public import IsaWitness.Release.Export.SveV1.V.Retire
public import IsaWitness.Release.Export.SveV1.V.Fetch
import IsaWitness.ModelIface.Step.Export.S3DcKit
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Exit
import IsaWitness.ModelIface.Arch.Export.UserIrqEvents
public import IsaWitness.Release.Export.SveV1.L.Entry
public import CertiFFI.Card.Execution.Release.Export.SveRegisterCuts
public import IsaWitness.Release.Export.UserSveFetch
public import IsaWitness.ModelIface.Step.Export.SveV1.L
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Step.Export.HalfA4
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

@[expose] public noncomputable section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1.TerminalExit
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception Leak IsaWitness.Chip IsaWitness.Chip.GB10
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open Leak.TypedMem IsaWitness.Std.SimdLength
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open Exception.SvcDecode Bytes
variable {real : Type} [SailReal real] {x s z t : State} {w : BitVec 32}

open IsaWitness.ModelIface.Step.SveV1

def LoadGateBI (s z : State) : Prop :=
  let entry := {s with regs := Register.SEE.set DeltaKey.ld1bBi.desc.see s.regs}
  let b := featureAt entry.regs .FEAT_BTI
  (withVL fun _ => gate b (EodCases.eodW b (checkSVE .done))).run entry =
    .error (.User (.Error_ExceptionTaken ())) z ∧ SveGateReceipt entry.regs z

def LoadAbortBI (s z : State) (a : Ld1bBi.Fields) : Prop :=
  let entry := {s with regs := Register.SEE.set DeltaKey.ld1bBi.desc.see s.regs}
  ∃ u, GateFrame entry u ∧ CycleExecReady u ∧
    (Ld1bBi.finish a (lengthAt s.regs).toNat).run u =
      .error (.User (.Error_ExceptionTaken ())) z ∧
    Ld1bBi.AbortTrace a (lengthAt s.regs).toNat u z

theorem loadPathsBI (a : Ld1bBi.Fields) (baseReg : a.rn.toNat ≠ 31)
    (ready : Ready .ld1bBi x) (matched : MatchesChipFull gb10 x.regs)
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (err : (__DecodeExecute (real := real) .__A64 (Ld1bBi.encode a) : SailM Unit) x =
      .error (.User (.Error_ExceptionTaken ())) z) :
    LoadGateBI x z ∨ LoadAbortBI x z a := by
  let s := {x with regs := Register.SEE.set DeltaKey.ld1bBi.desc.see x.regs}
  let b := featureAt x.regs .FEAT_BTI
  let body := IsaWitness.Forms.Impl.Forms.Sve.Ld1bBi.body
  let c := IsaWitness.Forms.Impl.EodCases.caseB body DeltaKey.ld1bBi.desc.see [] b
  have hc : c ∈ IsaWitness.Forms.Impl.Forms.Sve.Ld1bBi.program.cases := by
    change c ∈ IsaWitness.Forms.Impl.EodCases.cases body DeltaKey.ld1bBi.desc.see []
    unfold c IsaWitness.Forms.Impl.EodCases.cases
    cases b <;> simp
  have ctx : c.ctx.Holds x.regs := by
    intro k hk
    change k ∈ [Atom.feature .FEAT_BTI b] at hk
    rw [List.mem_singleton.mp hk]
    simp [Atom.holds, b]
  let k := Ld1bBi.finish a
  have run : (__DecodeA64 (real := real) x.regs._PC.toNat (Ld1bBi.encode a) : SailM Unit) x =
      (withVL fun vl => gate b (EodCases.eodW b (checkSVE (k vl)))).run s :=
    ld1bBiStep c hc real a _ x ready ctx
  have phase := inv.1.1.1
  have seen : CycleExecReady s :=
    IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready DeltaKey.ld1bBi.desc.see phase
  have chip : MatchesChipFull gb10 s.regs := matched
  have cfg : ReadyBtiStep.ExecutionConfig s.regs :=
    ⟨ready.el0, ready.aarch64, ready.aa64el0, ready.noAArch32Above,
      ready.implementationParameters⟩
  have raw := bytePath k false b s chip
  rw [decodeNoRetry _ x phase, run] at err
  · by_cases stop : LoadAbortBI x z a
    · exact .inr stop
    have drop := lengthDropBI k b s z _ cfg (gb10_sve chip) (gb10_noSME chip)
      (by
        intro u same fail
        have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
          same.1 seen
        rcases loadSite a (lengthAt x.regs).toNat baseReg ram mem inv same.1 same.2.1 with
          ⟨_, _, ok, _⟩ | ⟨_, bad, trace⟩
        · cases ok.symm.trans fail
        · cases bad.symm.trans fail
          exact stop ⟨u, same, live, bad, trace⟩) err
    exact .inl ⟨drop, lengthGateTrace b seen chip drop⟩
  · intro e t bad
    rw [run] at bad
    rcases raw with ⟨v, same, _, pre⟩ | ⟨_, u, same, eq⟩
    · change BeforeEntry v ((withVL fun vl => gate b (EodCases.eodW b (checkSVE (k vl)))).run s)
        at pre
      rw [bad] at pre
      cases beforeTerminal (idx := DeltaKey.ld1bBi.desc.see) ⟨phase.1.off, phase.1.user⟩
          inv.1.1.2.1 phase.2.2.1 same.1 pre with
      | normal _ h _ => cases h
      | undef _ h _ => cases h; exact .inl rfl
      | taken _ h _ _ => cases h; exact .inr rfl
    · have fail := eq.symm.trans bad
      rcases loadSite a (lengthAt x.regs).toNat baseReg ram mem inv same.1 same.2.1 with
        ⟨_, _, ok, _⟩ | ⟨_, h, _⟩
      · cases ok.symm.trans fail
      · cases h.symm.trans fail
        exact .inr rfl

theorem loadFinishLevelBI (a : Ld1bBi.Fields) {u : State} {e : exception}
    (matched : MatchesChipFull gb10 x.regs)
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (regs : u.regs = Register.SEE.set DeltaKey.ld1bBi.desc.see x.regs) (memory : u.mem = x.mem)
    (err : (Ld1bBi.finish a (lengthAt x.regs).toNat).run u = .error (.User e) z) :
    z.regs.PSTATE.EL ≠ EL0 := by
  rcases loadFinishBanks a matched ram mem inv regs memory with
    ⟨_, _, ok, _⟩ | ⟨_, bad, _, level, _⟩
  · cases ok.symm.trans err
  · cases bad.symm.trans err
    exact level

theorem loadAbortCycleBI {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& DeltaKey.ld1bBi.desc.mask = DeltaKey.ld1bBi.desc.value)
    (baseReg : (w.extractLsb' 5 5).toNat ≠ 31)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (obs : cycleA64Word s = some w) (above : t.regs.PSTATE.EL ≠ EL0) :
    ∃ drawn f x z, ReachExec s f x drawn w ∧
      let res := (__DecodeExecute (real := real) .__A64 w : SailM Unit) x
      ((res = .error (.User (.Error_Undefined ())) z ∧
        execHandler drawn.1 drawn.2 (.Error_Undefined ()) z =
          .error (.User (.Error_ExceptionTaken ())) t) ∨
       (res = .error (.User (.Error_ExceptionTaken ())) z ∧ userEnd z = .ok () t ∧
        (LoadGateBI x z ∨ ∃ a, Ld1bBi.encode a = w ∧ LoadAbortBI x z a))) := by
  obtain ⟨_, run, _, path⟩ := sveCycleFacts real H matched aligned view .ld1bBi hit
  rw [ok] at run
  cases run
  rcases path with ⟨none, _⟩ | ⟨_, drawn, f, x, reach, _, _, exit⟩
  · cases none.symm.trans obs
  obtain ⟨_, ram, mem, inv⟩ := sveFetchFrame H reach (by cases H.tr <;> assumption)
  have ready := (reachedReady H reach).1 .ld1bBi
  have chip := (reachedMatch H matched reach).1
  rcases exit with ⟨z, post, ran, pmu, done⟩ | ⟨e, z, bad, tail⟩
  · have phase := (loadFrameBI hit ready chip ram mem inv ran).1
    unfold retireEvent at pmu
    obtain ⟨_, event, step⟩ :=
      UserView.CycleExecuteFrames.pmu_ready z phase.1 PMU_EVENT_INST_RETIRED
    rw [pmu] at event
    cases event
    obtain ⟨_, level, _⟩ := endControls step.off.speIdle done
    exact (above (level.trans step.user.el0)).elim
  refine ⟨drawn, f, x, z, reach, ?_⟩
  rcases tail with ⟨taken, done⟩ | ⟨rfl, handler⟩
  · have eq : e = .Error_ExceptionTaken () := by cases e <;> first | rfl | cases taken
    subst e
    obtain ⟨a, rfl⟩ := Ld1bBi.encode_onto w hit
    rw [Ld1bBi.field_rn] at baseReg
    refine .inr ⟨bad, done, ?_⟩
    exact (loadPathsBI a baseReg ready chip ram mem inv bad).imp_right fun h => ⟨a, rfl, h⟩
  · exact .inl ⟨bad, handler⟩

end CertiFFI.Card.Rules.Std.SveV1
