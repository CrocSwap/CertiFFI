/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveGateEnd
public import CertiFFI.Card.Execution.Release.Export.SveEsr
public import IsaWitness.Release.Export.UserSveGate
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Base
import CertiFFI.Card.Rules.Release.Export.SveV1.P.Outcome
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
open CertiFFI.Card.Rules.Std.SveV1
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

open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Step.SveV1 IsaWitness.Std.BtiStep IsaWitness.Std.Regime
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1

theorem btiSyndrome (s : State) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (fault : btiFault s = true) :
    ∃ z : State, (∀ next, (gate true (EodCases.eodW true next)).run s =
      .error (.User (.Error_ExceptionTaken ())) z) ∧
      SveGateReceipt s.regs z ∧ CycleEpilogueReady z ∧ z.regs.PSTATE.EL ≠ EL0 ∧
      z.regs.bank_BitVec_64 (elrOf z.regs.PSTATE.EL) = s.regs._PC ∧
      ((z.regs.bank_BitVec_64 (esrOf z.regs.PSTATE.EL)).toNat >>> 26) % 64 = 0x0D ∧
      ∃ (before : State) (rec : ExceptionRecord) (q : EntryQ), before.regs = s.regs ∧
        rec.exceptype = .Exception_BranchTarget ∧ q.Reads z.regs.PSTATE.EL rec 0 before ∧
        z.regs.bank_BitVec_64 (esrOf z.regs.PSTATE.EL) = esrValue q rec := by
  obtain ⟨live, off⟩ := chipLive s phase matched
  obtain ⟨z, ran, epi⟩ := btiTaken (pcBits s) s phase live off encoding
  have ready : CycleEpilogueReady z := by
    obtain ⟨idle, advance⟩ := (cycleEpilogueReady_iff z).1 epi
    exact ⟨idle, fun h => (cycleEndRouting_iff z).1 (advance h)⟩
  have gateRun : ∀ next, (gate true (EodCases.eodW true next)).run s =
      .error (.User (.Error_ExceptionTaken ())) z := by
    intro next
    have on : enabled s.regs = true := by simp [enabled, gb10_sve matched]
    simp only [gate, SimdAccess.testRegs, run_test, on, ite_true, EodCases.eodW, fault]
    unfold EodCases.bteCall
    rw [run_call]
    have err : (Call.exc (.branchTargetException (pcBits s))).run s =
        .error (.User (.Error_ExceptionTaken ())) z := ran
    rw [err]
  obtain ⟨_, before, ⟨record, kind, _, _, rfl⟩, same, eq⟩ :=
    IsaWitness.Std.Exception.branchTargetException_handoff_with_record (pcBits s) s
      phase.1.user.el0 phase.1.user.noAArch32Above.2.2
  rw [eq] at ran
  let el := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have ctx := Decode.branchTargetEntry_ctx s before same phase.1.user phase.1.off phase.2.1 off
  have quiet := Decode.catchQuiet_of_off s before phase.1.off same
  have receipt := ((IsaWitness.Std.Exception.Iesb.takeException_observed el record
    s.regs._PC 0 before ctx quiet).2 _ z ran).2
  have levels : el = 1#2 ∨ el = 2#2 := by unfold el undefTarget; split <;> decide
  have trace : SveGateReceipt s.regs z := .inr ⟨el, record, before, same.1, levels, kind, receipt⟩
  obtain ⟨ne, saved, _⟩ := gateReturn trace
  have level : z.regs.PSTATE.EL = el := by
    obtain ⟨_, _, _, _, _, ps, _⟩ := receipt
    simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]
  obtain ⟨q, _, reads, _, _, _, _, esr, _⟩ := receipt
  have rep : reports record = true := by simp only [reports, kind]; rfl
  refine ⟨z, gateRun, trace, ready, ne, saved, ?_⟩
  rw [level]
  refine ⟨?_, before, record, q, same.1, kind, reads, esr rep⟩
  rw [esr rep]
  have regs := same.1
  have user := phase.1.user
  have ha : ThisInstrA64 before.regs := regs.symm ▸ encoding
  let feat : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Feat.Facts := inferInstance
  let ec : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Ec.Facts := inferInstance
  have lower : before.regs.PSTATE.EL.toNat < el.toNat := by
    rw [regs, user.el0]; rcases levels with h | h <;> rw [h] <;> decide
  have mode := feat.usingAArch32_false before (by rw [regs]; exact user.aarch64)
    (by simp [regs, user.aa64el0])
  have enc : before.regs.«__ThisInstrEnc» ≠ .__T16 := by
    unfold ThisInstrA64 at ha
    rw [ha]; intro h; cases h
  have cls := ec.exceptionClassLowerV2 .Exception_BranchTarget 13 el before rfl lower mode enc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, query, _⟩ := reads
  obtain ⟨_, ok, _⟩ := query rep
  have same : entryExc el record q.nv2 = record := by
    have ne : (Exception.Exception_BranchTarget == Exception.Exception_NV2DataAbort) =
        false := by decide
    simp [entryExc, kind, ne]
  rw [same, kind] at ok
  obtain ⟨_, actual, _⟩ := cls
  rw [ok] at actual
  have hq : q.ec = (13 : Int) := by
    injection actual with eq
    exact congrArg Prod.fst eq
  rw [IsaWitness.Std.Release.esrValue_class, hq]
  decide

end CertiFFI.Card.Execution.Std.SveV1
