/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.SveV1.C.Pattern.Exit
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.FinishControl
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.FinishControl
public import IsaWitness.Release.Export.SveV1.V.Trap
public import CertiFFI.Card.Execution.Release.Export.SveEntryRuns
public import CertiFFI.Card.Execution.Release.Export.SveSp
public import IsaWitness.ModelIface.Arch.Export.SveV1.EntryBranch
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
open IsaWitness.Std.SveV1.Pattern
open IsaWitness.Std.SveV1
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1.Pattern
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.SimdLength Exception
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 18000
variable {s z : State}

theorem directEntry {u : State} {el : BitVec 2} {rec : ExceptionRecord}
    (hr : u.regs = s.regs) (hm : u.mem = s.mem) (ctx : Iesb.EntryCtx el u)
    (quiet : CatchQuiet u) (take : AArch64_TakeException el rec s.regs._PC 0 u =
      .error (.User (.Error_ExceptionTaken ())) z) : Taken s z := by
  have br := IsaWitness.ModelIface.Arch.SveV1.entryBranch ctx quiet take
  have receipt := ((_root_.IsaWitness.Std.Exception.Iesb.takeException_observed
    el rec _ _ u ctx quiet).2 _ _ take).2
  obtain ⟨g, _⟩ := entryBanks receipt
  obtain ⟨addr, flags⟩ := entryFlags receipt
  obtain ⟨_, _, _, _, _, ps, _, _, _, mem, _⟩ := receipt
  have level : z.regs.PSTATE.EL = el := by
    simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]
  rw [hr] at g flags
  obtain ⟨n, zero, c, v⟩ := flags
  exact ⟨br, g, by rw [level]; exact addr, n, zero, c, v, fun h => (h (mem.trans hm)).elim⟩

private theorem abortEffect {va : BitVec 64} {a : AccessDescriptor}
    (inv : ExecInvW [] s s) (kind : a.acctype = .AccessType_SVE)
    (trace : SveAbortTrace va a s.regs z) : Taken s z := by
  obtain ⟨_, _, _, _, ctx, quiet, take⟩ := loadAbortCut inv.1.1 kind trace
  have br := IsaWitness.ModelIface.Arch.SveV1.entryBranch ctx quiet take
  obtain ⟨g, _⟩ := trapBanks (.inr ⟨_, _, trace⟩)
  obtain ⟨addr, n, zero, c, v⟩ := abortSaved trace
  exact ⟨br, g, addr, n, zero, c, v, fun _ => ⟨va, a, trace⟩⟩

private theorem spEffect {u : State} (inv : ExecInvW [] s s)
    (same : u = {s with choiceOcc := u.choiceOcc}) :
    ∃ z, AArch64_SPAlignmentFault () u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Taken s z := by
  have hr : u.regs = s.regs := congrArg (·.regs) same
  have hm : u.mem = s.mem := congrArg (·.mem) same
  have phase := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs hr inv.1.1.1
  have cfg : ExecFrame u.regs := by rw [hr]; exact inv.1.1.2.1
  obtain ⟨t, run, _⟩ := spFaultExit phase cfg
  obtain ⟨b, _, _, fr, ctx, quiet, take⟩ := spFaultRun phase cfg run
  rw [hr] at take
  exact ⟨t, run, directEntry (fr.1.trans hr) (fr.2.1.trans hm) ctx quiet take⟩

theorem transferResult (ld imm : Bool) (w : BitVec 32)
    (valid : imm = false → (w.extractLsb' 16 5).toNat ≠ 31)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s) :
    let k := if ld then loadFinish w imm else storeFinish w imm
    Transfer ld w s ((k (lengthAt s.regs).toNat).run s) := by
  cases ld
  · rcases storeFinishControlKind w imm valid ram inv mem with
      ⟨t, ok, _, hr⟩ | ⟨t, _, _, bad, kind, trace, _⟩ | ⟨v, same, sp⟩
    · exact .inl ⟨t, ok, hr⟩
    · exact .inr ⟨t, bad, abortEffect inv kind trace⟩
    · obtain ⟨t, err, effect⟩ := spEffect inv same
      exact .inr ⟨t, sp.trans err, effect⟩
  · rcases loadFinishControl w imm ram inv mem with
      ⟨t, _, val, ok, _, _, hr, _⟩ | ⟨t, _, _, bad, kind, trace, _⟩ | ⟨v, same, _, sp⟩
    · exact .inl ⟨t, ok, val, hr⟩
    · exact .inr ⟨t, bad, abortEffect inv kind trace⟩
    · obtain ⟨t, err, effect⟩ := spEffect inv same
      exact .inr ⟨t, sp.trans err, effect⟩

end CertiFFI.Card.Rules.Std.SveV1.Pattern
