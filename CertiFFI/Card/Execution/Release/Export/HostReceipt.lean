/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.HostReceiptDefs
public import IsaWitness.ModelIface.Step.Export.UserSvcObserver
public import CertiFFI.Card.Execution.Release.Export.SvcQuietRegs
public import IsaWitness.Release.Export.UserBtiEntry
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Entry.OtherCycleSyndrome
public import CertiFFI.Card.Execution.Proof.Entry.RetryInventory
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Entry.EntryEndRegs
public import IsaWitness.Cycle.Export.UserStepConditions
public import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
public import CertiFFI.Card.Execution.Release.Export.DirectExit

public section
open IsaWitness
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.Release
open IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
namespace CertiFFI.Card.Execution.Release.Export.Host
set_option autoImplicit false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [hRT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]

theorem hostCall (imm : BitVec 16) (s : State)
    (ready : CycleExecReady s) (frame : ExecFrame s.regs) :
    ∃ t, AArch64_CallSupervisor imm s = .error (.User (.Error_ExceptionTaken ())) t ∧
      HostExit s.regs._PC t := by
  obtain ⟨next, entry, ⟨rec, kind, pa, step⟩, same, routed⟩ :=
    Decode.svc_handoff_with_record imm s ready.1.user
      (StepInt.thisInstrA64_iff.mpr frame.2) ready.2 ready.1.off.mdscr.1
  have ctx := Decode.branchTargetEntry_ctx s entry same ready.1.user ready.1.off
    ready.2.1 frame.1.2.1
  have quiet := Decode.catchQuiet_of_off s entry ready.1.off same
  let el := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have levels : el = EL1 ∨ el = EL2 := by
    unfold el
    rw [undefTarget_eq]
    split
    · exact .inr rfl
    · exact .inl rfl
  have enc : entry.regs.__ThisInstrEnc ≠ .__T16 := by
    rw [same.1, show s.regs.__ThisInstrEnc = .__A64 from frame.2]
    intro h; cases h
  obtain ⟨t, taken⟩ := IsaWitness.Std.Exception.takeException_el0_taken el rec
    (s.regs._PC + 4) 0 entry ctx quiet (by rw [same.1]; exact ready.1.user.el0)
    (by rw [same.1]; exact frame.1.1)
    ⟨.inl (by rw [kind]; simp [EntryReportKind]), fun _ => enc, pa⟩
  have obs := ((IsaWitness.Std.Exception.Iesb.takeException_observed el rec _ _ entry ctx quiet).2
    _ _ taken).2
  obtain ⟨_, _, _, saved, _, ps, _⟩ := id obs
  have ht : t.regs.PSTATE.EL = el := by
    simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]
  have src : Iesb.Receipt Iesb.entrySub el rec (s.regs._PC + 4) 0 s t := by
    simpa only [List.append_nil] using hRT.receipt_transport_nil el rec (s.regs._PC + 4) 0
      levels s entry t ready.1.user.aarch64 same.1 same.2.1 same.2.2.1 obs
  have route : el = EL2 → ∃ u, EL2Enabled () s = .ok true u := by
    intro h
    have he := undefTarget_el2 (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27) h
    rw [IsaWitness.Std.Regime.el2Enabled_run]
    exact ⟨_, by rw [← he]⟩
  refine ⟨t, by rw [routed, step]; exact taken, ?_, ?_, ?_⟩
  · rw [ht]; rcases levels with h | h <;> rw [h] <;> decide
  · obtain ⟨idle, ss⟩ := (cycleEpilogueReady_iff t).1
      (entry_epilogue_of_exec ready src levels route)
    exact ⟨idle, fun h => (cycleEndRouting_iff t).1 (ss h)⟩
  · intro _
    unfold elrAt
    rw [ht]
    rcases levels with h | h <;> rw [h] at saved ⊢ <;> exact saved

variable [hU : IsaWitness.ModelIface.Step.S3Undef.Facts]
  [hB : IsaWitness.ModelIface.Step.UserBti.Facts]

omit [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] hU in
theorem hostBti {s : State} (ready : CycleExecReady s) (frame : ExecFrame s.regs)
    (it : Register.ShouldAdvanceIT.get s.regs = false) :
    ∃ t, AArch64_BranchTargetException (pcBits s) s =
      .error (.User (.Error_ExceptionTaken ())) t ∧ HostExit s.regs._PC t := by
  obtain ⟨el, rec, entry, t, lvl, ty, same, _, _, _, run, ht, hr, _, _, spe, ss⟩ :=
    hB.bti_take (pcBits s) s ready frame.1.1 frame.1.2.1 frame.2 it
  have receipt := hRT.receipt_transport_nil el rec s.regs._PC 0 lvl s entry t
    ready.1.user.aarch64 same.1 same.2.1 same.2.2.1 hr
  have he : ExceptionOutcomeFrom [] .otherSync s t := by
    exact ⟨el, rec, s.regs._PC, 0, lvl.imp_right Or.inl, by rw [ty]; rfl, ht, receipt,
      fun h => by rw [ty] at h; cases h⟩
  exact ⟨t, run, by rw [ht]; rcases lvl with rfl | rfl <;> decide, ⟨spe, ss⟩,
    fun ec => absurd ec (entryEsr_ne_svc he (by decide) (by decide) (by decide))⟩

open IsaWitness.Forms.Impl
omit hB in
theorem hostBody (x : Forms.System.Svc.Fields) (s : State) (ready : CycleExecReady s)
    (frame : ExecFrame s.regs) (host : SvcHost s) :
    ∃ t, (Forms.System.Svc.program.prog x).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      HostExit s.regs._PC t := by
  obtain ⟨v, check, same⟩ := Decode.hostSvcCheck x.imm16 s ready.1.user host.1 host.2
  have hv := hU.see_same_ready same.1 same.2.1 same.2.2.1 same.2.2.2 ready
  obtain ⟨t, call, post⟩ := hostCall x.imm16 v hv (same.1 ▸ frame)
  refine ⟨t, ?_, by rw [same.1] at post; exact post⟩
  change (AArch64_CheckForSVCTrap x.imm16 >>= fun _ =>
    AArch64_CallSupervisor x.imm16 >>= fun _ => pure ()) s = _
  simp only [bind, EStateM.bind, check, call]

theorem hostProgram {real : Type} [SailReal real] {s x : State}
    (h : ExecW x s) (host : SvcHost s)
    (cs : Case Forms.System.Svc.Fields) (hc : cs ∈ Forms.System.Svc.data.cases)
    (fields : Forms.System.Svc.Fields) :
    ∃ t, (cs.prog real fields).run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      HostExit s.regs._PC t := by
  let v := {s with regs := Register.SEE.set Forms.System.Svc.form.seeIndex s.regs}
  have ready : CycleExecReady v := hU.see_ready _ h.1
  have frame : ExecFrame v.regs := h.2.1
  have body := hostBody fields v ready frame host
  change cs ∈ [_, _] at hc
  rcases List.mem_cons.mp hc with rfl | rest
  · exact body
  have eq := List.mem_singleton.mp rest
  subst cs
  change ∃ t, (if btiFault v then AArch64_BranchTargetException (pcBits v) >>=
      fun _ => (Forms.System.Svc.program.prog fields).run
    else (Forms.System.Svc.program.prog fields).run) v =
        .error (.User (.Error_ExceptionTaken ())) t ∧ HostExit s.regs._PC t
  split
  · obtain ⟨t, run, post⟩ := hostBti ready frame h.2.2.2.1
    exact ⟨t, by simp only [bind, EStateM.bind, run], post⟩
  · exact body

end CertiFFI.Card.Execution.Release.Export.Host
end
