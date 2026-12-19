/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveAccess
public import IsaWitness.ModelIface.Step.Export.SveV1.M
import IsaWitness.ModelIface.Arch.Export.SveV1.EntryBranch
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.HalfA4
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved

public section
open CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 22000
attribute [local instance] stepSupplier

variable {z final : State}

private theorem entryLevel {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64}
    {off : Int} {s : State} (h : Receipt entrySub el rec ret off s z) :
    z.regs.PSTATE.EL = el := by
  obtain ⟨_, _, _, _, _, ps, _⟩ := h
  simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]

theorem exceptionEnd {before : State} {el : BitVec 2} {rec : ExceptionRecord}
    {ret : BitVec 64} {off : Int}
    (ctx : Iesb.EntryCtx el before) (quiet : CatchQuiet before)
    (taken : AArch64_TakeException el rec ret off before =
      .error (.User (.Error_ExceptionTaken ())) z)
    (phase : CycleEpilogueReady z) (done : userEnd z = .ok () final) :
    final.regs._PC = z.regs._PC ∧ final.regs.PSTATE.EL = z.regs.PSTATE.EL ∧
    final.regs.PSTATE.EL = el ∧ final.regs.bank_BitVec_64 (elrOf el) = ret ∧
    Receipt entrySub el rec ret off before z := by
  have receipt := ((IsaWitness.Std.Exception.Iesb.takeException_observed
    el rec ret off before ctx quiet).2 _ _ taken).2
  obtain ⟨pc, level, bank⟩ := takenBank phase.1
    (IsaWitness.ModelIface.Arch.SveV1.entryBranch ctx quiet taken) done
  refine ⟨pc, level, level.trans (entryLevel receipt), ?_, receipt⟩
  obtain ⟨_, _, _, saved, _⟩ := receipt
  rw [bank]
  exact saved

theorem gateReturn {r : Regs} (trace : SveGateReceipt r z) :
    z.regs.PSTATE.EL ≠ EL0 ∧ z.regs.bank_BitVec_64 (elrOf z.regs.PSTATE.EL) = r._PC ∧
    ∃ (before : State) (rec : ExceptionRecord), before.regs = r ∧
      (rec.exceptype = .Exception_BranchTarget ∨ rec.exceptype = .Exception_SVEAccessTrap ∨
       rec.exceptype = .Exception_AdvSIMDFPAccessTrap ∨
       (z.regs.PSTATE.EL = EL2 ∧ rec.exceptype = .Exception_Uncategorized)) ∧
      Receipt entrySub z.regs.PSTATE.EL rec r._PC 0 before z := by
  rcases trace with ⟨el, rec, s, same, kind, _, upper, level, _, receipt⟩ |
    ⟨el, rec, s, same, levels, kind, receipt⟩
  · rw [level]
    refine ⟨upper, ?_, s, rec, same, .inr kind, receipt⟩
    obtain ⟨_, _, _, saved, _⟩ := receipt
    exact saved
  · rw [entryLevel receipt]
    refine ⟨?_, ?_, s, rec, same, .inl kind, receipt⟩
    · rcases levels with rfl | rfl <;> decide
    · obtain ⟨_, _, _, saved, _⟩ := receipt
      exact saved

theorem gateReceiptEnd {r : Regs} (trace : SveGateReceipt r z)
    (branch : z.regs.__BranchTaken = true) (ep : CycleEpilogueReady z)
    (done : userEnd z = .ok () final) :
    final.regs._PC = z.regs._PC ∧ final.regs.PSTATE.EL = z.regs.PSTATE.EL ∧
    final.regs.bank_BitVec_64 (elrOf final.regs.PSTATE.EL) = r._PC := by
  obtain ⟨pc, level, bank⟩ := takenBank ep.1 branch done
  exact ⟨pc, level, by rw [bank, level]; exact (gateReturn trace).2.1⟩

theorem gateBranch (b : Bool) (s : State) (phase : CycleExecReady s)
    (matched : MatchesChipFull gb10 s.regs) :
    ((gate b (EodCases.eodW b (checkSVE .done))).run s =
      .error (.User (.Error_ExceptionTaken ())) z →
      SveGateReceipt s.regs z ∧ z.regs.__BranchTaken = true) ∧
    ((withVL fun _ => gate b (EodCases.eodW b (checkSVE .done))).run s =
      .error (.User (.Error_ExceptionTaken ())) z →
      SveGateReceipt s.regs z ∧ z.regs.__BranchTaken = true) := by
  constructor
  · intro ran
    exact ⟨gateTrace b phase matched ran, (gateErrorFrame b .done
      (fun u => ⟨u, rfl, rfl, rfl, id⟩) phase matched ran).2.2 rfl⟩
  · intro ran
    exact ⟨lengthGateTrace b phase matched ran, (lengthGateErrorFrame b (fun _ => .done)
      (fun _ u => ⟨u, rfl, rfl, rfl, id⟩) phase matched ran).2.2 rfl⟩

end CertiFFI.Card.Execution.Std.SveV1
