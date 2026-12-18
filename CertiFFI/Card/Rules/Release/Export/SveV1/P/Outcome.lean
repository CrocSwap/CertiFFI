/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.P.AccessPath
public import CertiFFI.Card.Execution.Release.Export.DirectExit
public import IsaWitness.ModelIface.Decode.Export.SveV1.P.Trap
public import IsaWitness.ModelIface.Step.Export.SveV1.P.Entry
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Step.SveV1
open CertiFFI.Card.Execution.Release.Export.Faults
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Regime
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

theorem executionFrame {r : Regs} (cfg : ReadyBtiStep.ExecutionConfig r)
    (enc : ThisInstrA64 r) (matchChip : MatchesChipFull gb10 r) : ExecFrame r := by
  refine ⟨⟨⟨cfg.aa64el0, ?_, cfg.noAArch32Above, gb10_noSME matchChip, ?_, ?_, ?_, ?_,
    cfg.implementationParameters⟩, ?_, ?_⟩, enc⟩
  all_goals
    obtain ⟨i, coreMatch, _⟩ := matchChip
    apply coreMatch.2.2
    unfold gb10
    change (core i).implemented _ = some false
    unfold core
    split <;> rfl

inductive RegisterExit (result : EStateM.Result (Sail.Error exception) State Unit) : Prop
  | normal (t : State) (ran : result = .ok () t) (ready : CycleExecReady t)
  | undef (t : State) (ran : result = .error (.User (.Error_Undefined ())) t)
      (ready : CycleExecReady t)
  | taken (t : State) (ran : result = .error (.User (.Error_ExceptionTaken ())) t)
      (ready : CycleEpilogueReady t)

theorem takenExit {m : SailM Unit} {s : State} (taken : Taken m s) :
    RegisterExit (m s) := by
  haveI := stepSupplier
  obtain ⟨t, eq, ready⟩ := taken
  obtain ⟨idle, advance⟩ := (cycleEpilogueReady_iff t).1 ready
  exact .taken t eq ⟨idle, fun h => (cycleEndRouting_iff t).1 (advance h)⟩

theorem bodyExit {s : State} {result : EStateM.Result (Sail.Error exception) State Unit}
    (phase : CycleExecReady s) (frame : ExecFrame s.regs)
    (path : BodyPath s result) : RegisterExit result := by
  haveI := stepSupplier
  have transport : ∀ t : State, t.regs = s.regs → CycleExecReady t ∧ ExecFrame t.regs :=
    fun _ h => ⟨IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs h phase,
      h ▸ frame⟩
  cases path with
  | normal t eq ready _ _ => exact .normal t eq ready
  | undef t same eq => exact .undef t eq (transport t same).1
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
    obtain ⟨v, ran, endReady, _⟩ := entryAt u level rec ready cfg
      ⟨levels, avail, enabled, .inr (.inl kind), pa⟩
    exact .taken v (eq.trans (entry.trans ran)) endReady
  | fp t same el support eq =>
    obtain ⟨ready, cfg⟩ := transport t same
    rw [eq, fpEntry]
    exact takenExit (fpTaken el t ready cfg.1.1 cfg.1.2.1 cfg.2 support)
  | bti t same _ eq =>
    obtain ⟨ready, cfg⟩ := transport t same
    rw [eq]
    exact takenExit (btiTaken _ t ready cfg.1.1 cfg.1.2.1 cfg.2)

end CertiFFI.Card.Rules.Std.SveV1
