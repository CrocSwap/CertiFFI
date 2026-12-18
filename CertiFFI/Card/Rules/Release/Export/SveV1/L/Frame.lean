/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Dispatch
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
open CertiFFI.Card.Rules.Std.SveV1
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

theorem loadFrameBI
    (hit : w &&& DeltaKey.ld1bBi.desc.mask = DeltaKey.ld1bBi.desc.value)
    (ready : Ready .ld1bBi x) (matched : MatchesChipFull gb10 x.regs)
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (ok : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .ok () z) :
    let idx := DeltaKey.ld1bBi.desc.see
    CycleExecReady z ∧ ThisInstrA64 z.regs ∧ z.regs._PC = x.regs._PC ∧
    z.regs.__BranchTaken = x.regs.__BranchTaken ∧ z.regs.gpr = x.regs.gpr ∧
    z.regs._P = x.regs._P ∧ z.regs.PSTATE = x.regs.PSTATE ∧
    (∀ j : Fin 32, j.val ≠ (w.extractLsb' 0 5).toNat → z.regs._Z[j] = x.regs._Z[j]) ∧
    ∃ u val, GateFrame {x with regs := Register.SEE.set idx x.regs} u ∧
      (loadFinish w true (lengthAt u.regs).toNat).run u = .ok () z ∧
      z.regs = SimdReg.updateZ (w.extractLsb' 0 5).toFin val u.regs := by
  rcases loadDispatchBI (real := real) matched ram mem inv ready hit with
    (⟨_, _, undef⟩ | ⟨a, el, rec, _, ctx, quiet, take⟩) | ⟨_, u, frame, run⟩
  · cases undef.symm.trans ok
  · exact ((_root_.IsaWitness.Std.Exception.Iesb.takeException_observed el rec a.regs._PC
      0 a ctx quiet).1 () z (take.symm.trans ok)).elim
  have seen := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready
    DeltaKey.ld1bBi.desc.see inv.1.1.1
  have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs frame.1 seen
  obtain ⟨ru, mu, iu⟩ := sveWalkFrame (see := DeltaKey.ld1bBi.desc.see)
    ram mem inv frame.1 frame.2.1 live
  have pass := run.symm.trans ok
  rcases loadFinishControl w true ru iu mu with
    ⟨v, _, vec, yes, _, _, regs, _⟩ | ⟨_, _, _, err, _⟩ | ⟨y, same, _, sp⟩
  · cases yes.symm.trans pass
    refine ⟨loadedPhase live regs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, u, vec, frame, pass, regs⟩
    all_goals rw [regs, frame.1]
    · exact inv.1.1.2.1.2
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · intro j other
      change (x.regs._Z.set (w.extractLsb' 0 5).toFin vec)[j.val] = _
      apply Vector.getElem_set_ne <;>
        first | exact other | exact Ne.symm other | exact j.isLt | exact (w.extractLsb' 0 5).isLt
  · cases err.symm.trans pass
  · have regs : y.regs = u.regs := congrArg (·.regs) same
    have phase := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs regs live
    obtain ⟨_, err, _⟩ := spFaultExit phase (by rw [regs]; exact iu.1.1.2.1)
    cases (sp.trans err).symm.trans pass

theorem loadUserBI {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& DeltaKey.ld1bBi.desc.mask = DeltaKey.ld1bBi.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    cycleA64Word s = some w ∧ t.regs._PC = s.regs._PC + 4#64 ∧
    t.regs.gpr = s.regs.gpr ∧ t.regs._P = s.regs._P ∧
    t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V ∧
    (∀ j : Fin 32, j.val ≠ (w.extractLsb' 0 5).toNat → t.regs._Z[j] = s.regs._Z[j]) ∧
    ∃ drawn f x z post u val, ReachExec s f x drawn w ∧
      (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .ok () z ∧
      retireEvent z = .ok () post ∧ userEnd post = .ok () t ∧
      t.regs._Z = z.regs._Z ∧ t.mem = z.mem ∧
      GateFrame {x with regs := Register.SEE.set DeltaKey.ld1bBi.desc.see x.regs} u ∧
      (loadFinish w true (lengthAt u.regs).toNat).run u = .ok () z ∧
      z.regs = SimdReg.updateZ (w.extractLsb' 0 5).toFin val u.regs := by
  obtain ⟨word, pc, drawn, f, x, z, post, reach, _, ran, pmu, done⟩ :=
    selectedRetire (k := .ld1bBi) H matched aligned view hit ok user
  obtain ⟨_, ram, mem, inv⟩ := sveFetchFrame H reach (by cases H.tr <;> assumption)
  obtain ⟨phase, _, _, _, gpr, pred, ps, other, u, val, frame, pass, update⟩ :=
    loadFrameBI hit ((reachedReady H reach).1 _) (reachedMatch H matched reach).1 ram mem inv ran
  obtain ⟨ps0, _, g0, _, z0, p0, _⟩ := fetchView H reach
  obtain ⟨g, p, bank, memory, _, _, _, n, zero, carry, ov⟩ := retireBanks phase pmu done
  rw [ps, ps0] at n zero carry ov
  refine ⟨word, pc, g.trans (gpr.trans g0), p.trans (pred.trans p0), n, zero, carry, ov, ?_,
    drawn, f, x, z, post, u, val, reach, ran, pmu, done, bank, memory, frame, pass, update⟩
  intro j h
  rw [bank, other j h, z0]

end CertiFFI.Card.Rules.Std.SveV1
