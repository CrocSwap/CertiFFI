/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Outcome
public import IsaWitness.ModelIface.Step.Export.SveV1.V.Access
public import IsaWitness.Chip.Export.SveV1.V.Entry
public import IsaWitness.ModelIface.Decode.Export.SveV1.V.Invalid
public import CertiFFI.Card.Execution.Release.Export.DirectExit
public import IsaWitness.ModelIface.Decode.Export.SveV1.P.Trap
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.P.Entry
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Core.Export.ModelFacts

open IsaWitness.Release.Export.Faults (availableEL2)
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.ModelIface.Step.Export.UserFp
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
public section
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Step.SveV1
open CertiFFI.Card.Execution.Release.Export.Faults
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Regime
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

open IsaWitness.ModelIface.Step.SveV1.V
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck

private theorem directReceipt (s : State) (el : BitVec 2) (rec : ExceptionRecord)
    (ready : CycleExecReady s) (frame : ExecFrame s.regs)
    (he : el = EL1 ∨ el = EL2 ∨ el = EL3) (avail : haveEL s.regs el = true)
    (enabled : el = EL2 → SimdAccess.el2At s.regs = true)
    (z : State) (run : AArch64_TakeException el rec s.regs._PC 0 s =
      .error (.User (.Error_ExceptionTaken ())) z) :
    Iesb.Receipt Iesb.entrySub z.regs.PSTATE.EL rec s.regs._PC 0 s z := by
  haveI := stepSupplier
  have user := ready.1.user
  have sync := frame.1
  have nz : el ≠ EL0 := by rcases he with rfl | rfl | rfl <;> decide
  have same : Drive.Same s s := ⟨rfl, rfl, rfl, rfl⟩
  have route := fun h => routed ready (enabled h)
  have ctx := Decode.exceptionEntry_ctx_of_available s s same user
    (S4Proofs.HaltedOff.haltedAt_of_off ready.1.off) ready.2.1 sync.2.1 el nz avail (fun h => by
      obtain ⟨u, hu⟩ := route h
      exact (EStateM.Result.ok.inj ((IsaWitness.Std.Regime.el2Enabled_run s).symm.trans hu)).1)
  have quiet := IsaWitness.ModelIface.Arch.S3El3Traps.catchQuiet_of_off s s ready.1.off same
  have receipt := ((IsaWitness.Std.Exception.Iesb.takeException_observed
    el rec _ _ s ctx quiet).2 _ _ run).2
  have ht : z.regs.PSTATE.EL = el := by
    obtain ⟨_, _, _, _, _, ps, _⟩ := receipt
    simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]
  rw [ht]
  exact receipt

theorem bodyReceipt {s z : State} (phase : CycleExecReady s) (frame : ExecFrame s.regs)
    (path : BodyPath s (.error (.User (.Error_ExceptionTaken ())) z)) :
    ∃ (before : State) (rec : ExceptionRecord), before.regs = s.regs ∧
      Iesb.Receipt Iesb.entrySub z.regs.PSTATE.EL rec s.regs._PC 0 before z := by
  haveI := stepSupplier
  have transport : ∀ t : State, t.regs = s.regs → CycleExecReady t ∧ ExecFrame t.regs :=
    fun _ h => ⟨IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs h phase,
      h ▸ frame⟩
  cases path with
  | normal t eq ready _ _ => cases eq
  | undef t same eq => cases eq
  | vector t same el support eq =>
    obtain ⟨u, level, rec, hu, pos, kind, pa, entry⟩ := vectorEntry t el support
    obtain ⟨ready, cfg⟩ := transport u (hu.trans same)
    have levels := pos.imp_right (Or.imp_left And.left)
    have avail : haveEL u.regs level = true := by
      rcases pos with rfl | ⟨rfl, h⟩ | rfl
      · rfl
      · exact availableEL2 h
      · exact ready.2.2.1
    have enabled : level = EL2 → SimdAccess.el2At u.regs = true := by
      rcases pos with rfl | ⟨rfl, h⟩ | rfl
      · intro h; cases h
      · exact fun _ => h
      · intro h; cases h
    refine ⟨u, rec, hu.trans same, ?_⟩
    have h := directReceipt u level rec ready cfg levels avail enabled z (eq.trans entry).symm
    rw [hu, same] at h
    exact h
  | fp t same el support eq =>
    obtain ⟨ready, cfg⟩ := transport t same
    obtain ⟨v, ran, before, rec, regs, receipt⟩ :=
      fpReceipt el t ready cfg.1.1 cfg.1.2.1 cfg.2 support
    rw [fpEntry, ran] at eq
    cases eq
    rw [same] at receipt
    exact ⟨before, rec, regs.trans same, receipt⟩
  | bti t same _ eq =>
    obtain ⟨ready, cfg⟩ := transport t same
    obtain ⟨v, ran, before, rec, regs, receipt⟩ :=
      btiReceipt (pcBits t) t ready cfg.1.1 cfg.1.2.1 cfg.2
    rw [ran] at eq
    cases eq
    rw [same] at receipt
    exact ⟨before, rec, regs.trans same, receipt⟩

theorem bodySaved {s z : State} (phase : CycleExecReady s) (frame : ExecFrame s.regs)
    (path : BodyPath s (.error (.User (.Error_ExceptionTaken ())) z)) :
    z.regs.gpr = s.regs.gpr ∧ z.regs.SP_EL0 = s.regs.SP_EL0 ∧
    z.regs.bank_BitVec_64 (elrOf z.regs.PSTATE.EL) = s.regs._PC ∧
    z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V := by
  obtain ⟨u, rec, same, receipt⟩ := bodyReceipt phase frame path
  have banks := entryBanks receipt
  have flags := entryFlags receipt
  rw [same] at banks flags
  exact ⟨banks.1, banks.2, flags⟩

theorem gateSaved (b : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) {z : State}
    (ran : (gate b (EodCases.eodW b (checkSVE .done))).run s =
      .error (.User (.Error_ExceptionTaken ())) z) :
    z.regs.gpr = s.regs.gpr ∧ z.regs.SP_EL0 = s.regs.SP_EL0 ∧
    z.regs.bank_BitVec_64 (elrOf z.regs.PSTATE.EL) = s.regs._PC ∧
    z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V := by
  haveI := stepSupplier
  apply bodySaved phase (executionFrame cfg encoding matched)
  rw [← ran]
  exact gatePath s s rfl .done b phase (gb10_sve matched)
    (gb10_noSME matched) (fun u => ⟨u, rfl, rfl, rfl, id⟩)

theorem memorySaved (b : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) {z : State}
    (ran : (withVL fun _ => gate b (EodCases.eodW b (checkSVE .done))).run s =
      .error (.User (.Error_ExceptionTaken ())) z) :
    z.regs.gpr = s.regs.gpr ∧ z.regs.SP_EL0 = s.regs.SP_EL0 ∧
    z.regs.bank_BitVec_64 (elrOf z.regs.PSTATE.EL) = s.regs._PC ∧
    z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V := by
  haveI := stepSupplier
  apply bodySaved phase (executionFrame cfg encoding matched)
  rw [← ran]
  exact lengthPath (fun _ => .done) b s phase (gb10_sve matched)
    (gb10_noSME matched) (fun _ u => ⟨u, rfl, rfl, rfl, id⟩)

theorem invalidSaved (invalid b : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) {z : State}
    (ran : (withVL fun _ => gate b
      (EodCases.eodW b (if invalid then undefinedBody else checkSVE .done))).run s =
      .error (.User (.Error_ExceptionTaken ())) z) :
    z.regs.gpr = s.regs.gpr ∧ z.regs.SP_EL0 = s.regs.SP_EL0 ∧
    z.regs.bank_BitVec_64 (elrOf z.regs.PSTATE.EL) = s.regs._PC ∧
    z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V := by
  cases invalid
  · exact memorySaved b s cfg phase encoding matched ran
  haveI := stepSupplier
  apply bodySaved phase (executionFrame cfg encoding matched)
  rw [← ran]
  exact invalidPath b s (gb10_sve matched)

end CertiFFI.Card.Rules.Std.SveV1
