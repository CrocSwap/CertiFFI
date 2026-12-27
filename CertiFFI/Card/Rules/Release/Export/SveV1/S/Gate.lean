/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.S.Gate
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

open IsaWitness.Std.SveV1 (ByteStopL)
public section
open IsaWitness.Std.SveV1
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

end CertiFFI.Card.Rules.Std.SveV1
