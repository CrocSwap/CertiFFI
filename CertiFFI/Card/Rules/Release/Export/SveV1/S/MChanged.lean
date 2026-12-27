/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.MCycle
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Error
public import IsaWitness.Release.Export.SveV1.L.Dispatch
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.FinishControl
public import IsaWitness.Release.Export.SveV1.L.FinishControl
import IsaWitness.ModelIface.Step.Export.S3DcKit
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Gate
public import IsaWitness.Release.Export.SveV1.S.Reached
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Frames
public import IsaWitness.ModelIface.Arch.Export.SveV1.EntryBranch
public import IsaWitness.Release.Export.SveV1.L.Gate
public import IsaWitness.Release.Export.SveV1.L.Entry
public import IsaWitness.Release.Export.SveRegisterCuts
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

open IsaWitness.Std.SveV1 (loadDispatchBI loadFinishControl registerFrameLog selectedStoreBi spFaultRun storeFinishControlKind takenIdle)
public section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1.ByteStopL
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

open Bytes

open IsaWitness.Std.SimdLength IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck

private theorem changedBody {x z u : State} {idx : Int}
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (diff : z.mem ≠ x.mem)
    (frame : GateFrame {x with regs := Register.SEE.set idx x.regs} u)
    (path : DataMemoryBacked u → Mem.Store.MemPremises u → ExecInvW [] u u →
      (∃ va, ∃ a : AccessDescriptor, a.acctype = AccessType.AccessType_SVE ∧
        SveAbortTrace va a u.regs z) ∨
      ∃ v : State, v = {u with choiceOcc := v.choiceOcc} ∧
        AArch64_SPAlignmentFault () v = .error (.User (.Error_ExceptionTaken ())) z) :
    z.regs.__BranchTaken = true ∧
    ∃ va a, SveAbortTrace va a (Register.SEE.set idx x.regs) z := by
  have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs frame.1
    (IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready idx inv.1.1.1)
  obtain ⟨ru, mu, iu⟩ := sveWalkFrame (see := idx) ram mem inv frame.1 frame.2.1 live
  rcases path ru mu iu with ⟨va, a, kind, trace⟩ | ⟨v, same, sp⟩
  · obtain ⟨_, _, _, _, ctx, quiet, take⟩ := loadAbortCut iu.1.1 kind trace
    rw [frame.1] at trace
    exact ⟨IsaWitness.ModelIface.Arch.SveV1.entryBranch ctx quiet take, va, a, trace⟩
  · have vr : v.regs = u.regs := congrArg (·.regs) same
    have vp := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs vr live
    obtain ⟨b, el, rec, eq, ctx, quiet, bad⟩ := spFaultRun vp (by rw [vr]; exact iu.1.1.2.1) sp
    obtain ⟨_, _, _, _, _, _, _, _, _, kept, _⟩ :=
      ((_root_.IsaWitness.Std.Exception.Iesb.takeException_observed el rec
        v.regs._PC 0 b ctx quiet).2 _ _ bad).2
    exact (diff (kept.trans (eq.2.1.trans ((congrArg (·.mem) same).trans frame.2.1)))).elim

theorem changedTraceBI {real : Type} [SailReal real] {x z : State} {k : DeltaKey} {w : BitVec 32}
    (chip : MatchesChipFull gb10 x.regs) (ram : DataMemoryBacked x)
    (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (ready : Ready k x) (hit : w &&& k.desc.mask = k.desc.value)
    (live : k = .cntb ∨ k = .whilelo ∨ k = .ld1bBi ∨ k = .st1bBi)
    (bad : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
      .error (.User (.Error_ExceptionTaken ())) z) (diff : z.mem ≠ x.mem) :
    z.regs.__BranchTaken = true ∧
    ∃ va a, SveAbortTrace va a (Register.SEE.set k.desc.see x.regs) z := by
  by_cases reg : RegisterKey k
  · have log := registerFrameLog (real := real) reg hit ready inv.1.1.1 inv.1.1.2.1.2 chip
    rw [bad] at log
    exact (diff log.2.1).elim
  rcases live with rfl | rfl | rfl | rfl
  · exact (reg trivial).elim
  · exact (reg trivial).elim
  · have dispatch := loadDispatchBI (real := real) chip ram mem inv ready hit
    dsimp only at dispatch
    rw [bad] at dispatch
    rcases dispatch with stop | ⟨_, u, frame, run⟩
    · exact (diff (CertiFFI.Card.Rules.Std.SveV1.ByteStopL.errorFrame stop).1).elim
    refine changedBody ram mem inv diff frame ?_
    intro ru mu iu
    rcases loadFinishControl w true ru iu mu with
      ⟨_, _, _, ok, _⟩ | ⟨_, va, a, err, kind, trace, _⟩ | ⟨v, eq, _, sp⟩
    · cases run.trans ok
    · cases run.trans err; exact .inl ⟨va, a, kind, trace⟩
    · exact .inr ⟨v, eq, sp.symm.trans run.symm⟩
  · have dispatch := selectedStoreBi (real := real) chip ram mem inv ready hit
    dsimp only at dispatch
    rw [bad] at dispatch
    rcases dispatch with stop | ⟨u, frame, run⟩
    · exact (diff (CertiFFI.Card.Rules.Std.SveV1.ByteStopL.errorFrame stop).1).elim
    refine changedBody ram mem inv diff frame ?_
    intro ru mu iu
    rcases storeFinishControlKind w true (by intro h; cases h) ru iu mu with
      ⟨_, ok, _⟩ | ⟨_, va, a, err, kind, trace, _⟩ | ⟨v, eq, sp⟩
    · cases run.trans ok
    · cases run.trans err; exact .inl ⟨va, a, kind, trace⟩
    · exact .inr ⟨v, eq, sp.symm.trans run.symm⟩

theorem changedTakenBI {real : Type} [SailReal real] {s f x z t : State} {w : BitVec 32}
    {k : DeltaKey} {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w)
    (live : k = .cntb ∨ k = .whilelo ∨ k = .ld1bBi ∨ k = .st1bBi)
    (hit : w &&& k.desc.mask = k.desc.value)
    (dec : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
      .error (.User (.Error_ExceptionTaken ())) z)
    (done : userEnd z = .ok () t) (diff : z.mem ≠ x.mem) :
    let el := t.regs.PSTATE.EL
    (el = EL1 ∨ el = EL2) ∧ t.regs.bank_BitVec_64 (elrOf el) = s.regs._PC ∧
      (∃ va a, SveAbortTrace va a (Register.SEE.set k.desc.see x.regs) z) ∧ t.mem = z.mem ∧
      ∃ (before : State) (rec : ExceptionRecord) (q : EntryQ) (d : EntryDraws),
        rec.exceptype = .Exception_DataAbort ∧
        AArch64_TakeException el rec s.regs._PC 0 before =
          .error (.User (.Error_ExceptionTaken ())) z ∧
        q.Reads el rec 0 before ∧ t.regs._PC = q.pc ∧
        t.regs.bank_BitVec_64 (esrOf el) = esrValue q rec ∧
        t.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d := by
  obtain ⟨_, ram, mem, inv⟩ := sveFetchFrame H reach (by cases H.tr <;> assumption)
  obtain ⟨branch, va, a, trace⟩ := changedTraceBI (reachedMatch H matched reach).1 ram mem inv
    ((reachedReady H reach).1 k) hit live dec diff
  have abort : AbortEntry (Register.SEE.set k.desc.see x.regs) z := by
    obtain ⟨fault, _, hook, recorded, rec, el, _, _, _, _, rest⟩ := trace
    exact ⟨fault, hook, recorded, rec, el, rest⟩
  obtain ⟨levels, last, saved, before, rec, q, d, kind, _, actual, rest⟩ :=
    abortEndSyndrome abort (takenIdle H matched reach hit dec) branch done
  have pc : (Register.SEE.set k.desc.see x.regs)._PC = s.regs._PC := (reachedPc H reach).1
  rw [pc] at actual
  exact ⟨levels, saved.trans pc, ⟨va, a, trace⟩, last, before, rec, q, d, kind, actual, rest⟩

end CertiFFI.Card.Rules.Std.SveV1
