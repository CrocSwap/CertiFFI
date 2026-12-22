/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.Internal.EntryIesbObserved
public import CertiFFI.Card.Execution.Release.Export.EntryQuietJoin
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.BtiCallProjection

open IsaWitness.Release.Export.UserEntry
open IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
namespace CertiFFI.Card.Execution.Release.Export.Entry
set_option autoImplicit false

variable [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.ModelFacts.ForArch]
  [hV : IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
theorem svcQuietRegs [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
    {s t : State} (ready : CycleExecReady s) (frame : ExecFrame s.regs)
    {imm : BitVec 16} {e : exception}
    (run : AArch64_CallSupervisor imm s = .error (.User e) t) :
    QuietDelta s t ∧ t.mem = s.mem ∧ t.tags = s.tags ∧
    { projRegs t with pc := (projRegs t).pc - 4 } = projRegs s := by
  obtain ⟨next, entry, ⟨rec, kind, _, step⟩, same, routed⟩ :=
    Decode.svc_handoff_with_record imm s ready.1.user
      (StepInt.thisInstrA64_iff.mpr frame.2) ready.2 ready.1.off.mdscr.1
  have ctx := Decode.branchTargetEntry_ctx s entry same ready.1.user ready.1.off
    ready.2.1 frame.1.2.1
  have quiet := Decode.catchQuiet_of_off s entry ready.1.off same
  rw [routed, step] at run
  obtain ⟨trace, mem, tags⟩ := entryQuietJoin same ctx quiet run
  have obs := ((IsaWitness.Std.Exception.Iesb.takeException_observed _ rec _ _ entry ctx quiet).2
      _ _ run).2
  have low := hV.low _ rec _ _ entry ctx quiet _ _ run
  obtain ⟨_, _, _, saved, _, ps, _⟩ := id obs
  have user := ready.1.user
  let el := undefTarget (Regime.el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have ht : t.regs.PSTATE.EL = el := by
    simp only [ps, entryPState, apply_ite ProcState.EL, ite_self, el]
  have lvl : el = 1#2 ∨ el = 2#2 := by
    unfold el
    rw [undefTarget_eq]
    split
    · exact .inr rfl
    · exact .inl rfl
  have outcome : ExceptionOutcome .svc entry t :=
    ⟨el, rec, _, 0, lvl, by rw [kind]; rfl, ht, obs, fun h => by rw [kind] at h; cases h⟩
  exact ⟨trace, mem, tags, projRegs_of_svc user.el0 user.aarch64 same outcome
    (fun i => by rw [low i, same.1]) (by rw [ht, saved])⟩

end CertiFFI.Card.Execution.Release.Export.Entry
