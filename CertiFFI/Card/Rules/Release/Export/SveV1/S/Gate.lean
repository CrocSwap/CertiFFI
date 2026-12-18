/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Reached
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Frames
public import IsaWitness.ModelIface.Arch.Export.SveV1.EntryBranch
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Gate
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

public section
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

theorem ByteStopL.noSuccess {x t : State}
    (stop : ByteStopL x (.ok () t)) : False := by
  rcases stop with ⟨_, _, bad⟩ | ⟨a, el, rec, _, ctx, quiet, take⟩
  · cases bad
  exact (
    _root_.IsaWitness.Std.Exception.Iesb.takeException_observed el rec a.regs._PC 0 a ctx quiet).1
      () t take.symm

theorem ByteStopL.errorFrame {x t : State} {ex : exception}
    (stop : ByteStopL x (.error (.User ex) t)) :
    t.mem = x.mem ∧ t.events = x.events ∧
      ((ex = .Error_Undefined () ∧ t.regs = x.regs) ∨
        (ex = .Error_ExceptionTaken () ∧ StoreFrame x.regs t ∧ t.regs.__BranchTaken = true)) := by
  rcases stop with ⟨_, same, bad⟩ | ⟨a, el, rec, same, ctx, quiet, take⟩
  · cases bad
    exact ⟨same.2.1, same.2.2.2, .inl ⟨rfl, same.1⟩⟩
  obtain ⟨rfl, receipt⟩ := (
    _root_.IsaWitness.Std.Exception.Iesb.takeException_observed el rec a.regs._PC 0 a ctx quiet).2
      _ _ take.symm
  have ⟨_, _, _, _, _, ps, _, _, _, mem, _⟩ := receipt
  have level : t.regs.PSTATE.EL = el := by
    simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]
  have bank := entryBanks receipt
  have flags := entryFlags receipt
  rw [same.1] at bank flags
  refine ⟨mem.trans same.2.1, (takeException_events el rec _ _ a t ctx quiet _ take.symm).trans
    same.2.2.2, .inr ⟨rfl, ⟨level ▸ ctx.el_ne0, bank.1, bank.2, ?_⟩,
      IsaWitness.ModelIface.Arch.SveV1.entryBranch ctx quiet take.symm⟩⟩
  rw [level]
  exact flags

theorem storeBiSuccess {real : Type} [SailReal real] {s t : State} {w : BitVec 32}
    (chip : MatchesChipFull gb10 s.regs) (ram : DataMemoryBacked s)
    (memory : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (ready : Ready .st1bBi s) (hit : w &&& DeltaKey.st1bBi.desc.mask = DeltaKey.st1bBi.desc.value)
    (ok : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () t) :
    let r := Register.SEE.set DeltaKey.st1bBi.desc.see s.regs
    t.regs = r ∧ ∃ u, u.regs = r ∧ u.mem = s.mem ∧ u.events = s.events ∧
      (storeFinish w true (SimdLength.lengthAt s.regs).toNat).run u = .ok () t := by
  have path := selectedStoreBi (real := real) chip ram memory inv ready hit
  dsimp only at path
  rw [ok] at path
  rcases path with stop | ⟨u, same, run⟩
  · exact stop.noSuccess.elim
  have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs same.1
    (IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready _ inv.1.1.1)
  obtain ⟨back, mem, state⟩ := sveWalkFrame ram memory inv same.1 same.2.1 live
  rcases storeFinishControl w true (by intro h; cases h) back state mem with
    ⟨z, normal, _, regs⟩ | ⟨_, _, _, err, _⟩ | ⟨v, fr, sp⟩
  · have eq := (EStateM.Result.ok.inj (run.trans normal)).2
    subst z
    refine ⟨regs.trans same.1, u, same.1, same.2.1, same.2.2.2, ?_⟩
    rw [same.1] at run
    exact run.symm
  · cases run.trans err
  · have phase := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
      (show v.regs = u.regs from congrArg (·.regs) fr) live
    have chipV : MatchesChipFull gb10 v.regs := by
      rw [show v.regs = u.regs from congrArg (·.regs) fr, same.1]; exact chip
    obtain ⟨_, fault, _⟩ := spFaultEvents v phase chipV
    cases run.trans (sp.trans fault)

end CertiFFI.Card.Rules.Std.SveV1
