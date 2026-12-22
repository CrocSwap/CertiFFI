/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.Internal.S3El3TrapHandoffs
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.CycleAssembly
public import CertiFFI.Card.Execution.Release.Export.FpEntryExit
public import CertiFFI.Card.Execution.Release.Export.IntegerCases

/-! Direct exception calls preserve the faulting PC for each admitted exception level. -/

open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.ModelIface.Step.Export.UserFp
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false
public section

theorem availableEL2 {r : Regs} (h : SimdAccess.el2At r = true) :
    haveEL r EL2 = true := by
  unfold SimdAccess.el2At SimdAccess.hasEL2 at h
  unfold haveEL
  simp only [Bool.and_eq_true] at h
  simp only [show (EL2 == EL0 || EL2 == EL1) = false from rfl, show (EL2 == EL2) = true from rfl,
    Bool.false_eq_true, ite_false, ite_true, h.1, Bool.true_or]

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]

theorem entryAt (s : State) (el : BitVec 2) (rec : ExceptionRecord)
    (ready : CycleExecReady s) (frame : ExecFrame s.regs)
    (cuts : (el = EL1 ∨ el = EL2 ∨ el = EL3) ∧ haveEL s.regs el = true ∧
      (el = EL2 → SimdAccess.el2At s.regs = true) ∧ EntryLivenessKindExt rec.exceptype ∧
      rec.pavalid = false) :
    ∃ t, AArch64_TakeException el rec s.regs._PC 0 s =
      .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs s := by
  have user := ready.1.user
  have sync := frame.1
  obtain ⟨he, avail, enabled, kind, pa⟩ := cuts
  have nz : el ≠ EL0 := by rcases he with rfl | rfl | rfl <;> decide
  have same : Drive.Same s s := ⟨rfl, rfl, rfl, rfl⟩
  have route := fun h => routed ready (enabled h)
  have ctx := Decode.exceptionEntry_ctx_of_available s s same user
    (S4Proofs.HaltedOff.haltedAt_of_off ready.1.off) ready.2.1 sync.2.1 el nz avail (fun h => by
      obtain ⟨u, hu⟩ := route h
      exact (EStateM.Result.ok.inj ((IsaWitness.Std.Regime.el2Enabled_run s).symm.trans hu)).1)
  have quiet := IsaWitness.ModelIface.Arch.S3El3Traps.catchQuiet_of_off s s ready.1.off same
  have enc : s.regs.__ThisInstrEnc ≠ .__T16 := by
    rw [show s.regs.__ThisInstrEnc = .__A64 from frame.2]
    intro eq; cases eq
  have taken : ∃ t, AArch64_TakeException el rec s.regs._PC 0 s =
      .error (.User (.Error_ExceptionTaken ())) t := by
    rcases kind with hk | hk
    · exact IsaWitness.Std.Exception.takeException_el0_taken
        el rec _ _ s ctx quiet user.el0 sync.1 ⟨hk, fun _ => enc, pa⟩
    · exact IsaWitness.ModelIface.Arch.S3El3Traps.takeException_el0_taken_sveSme
        el rec _ _ s ctx quiet user.el0 sync.1 enc hk pa
  obtain ⟨t, run⟩ := taken
  have receipt := ((IsaWitness.Std.Exception.Iesb.takeException_observed
    el rec _ _ s ctx quiet).2 _ _ run).2
  have low := takeException_vlow_iesb el rec _ _ s ctx quiet _ _ run
  refine ⟨t, run, ?_, ?_⟩
  · obtain ⟨idle, step⟩ := (cycleEpilogueReady_iff t).1
      (entry_epilogue_of_exec_at ready receipt he route)
    exact ⟨idle, fun hss => (cycleEndRouting_iff t).1 (step hss)⟩
  have ht : t.regs.PSTATE.EL = el := by
    obtain ⟨_, _, _, _, _, ps, _⟩ := receipt
    simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]
  have hr := receipt
  obtain ⟨_, _, _, _, _, _, _, _, fp, _⟩ := hr
  have kept := entryKept_of_receipt (extra := []) (s := s.regs) (t := t.regs)
    he rfl (by simpa only [List.append_nil] using fp)
  have eq := projRegs_of_receipt (sub := Iesb.entrySub) (rec := rec) (ret := s.regs._PC)
    (off := 0) (s := s) (M := fun a b => b.mem = a.mem ∧ b.tags = a.tags)
    user.el0 user.aarch64 he ht receipt kept low
  rw [eq, IsaWitness.Cycle.Proof.User.projRegs_pc_el0 user.el0]

theorem directEntry : DirectEntryProjection := by
  intro s el rec ready frame premise
  apply entryAt s el rec ready frame
  rcases premise with normal | extra
  · obtain ⟨target, kind, pa, _⟩ := normal
    rcases target with rfl | ⟨rfl, en⟩
    · exact ⟨.inl rfl, rfl, fun h => absurd h (by decide), kind, pa⟩
    · exact ⟨.inr (.inl rfl), availableEL2 en, fun _ => en, kind, pa⟩
  · rcases extra with ⟨rfl, _, kind, pa, _⟩ | ⟨rfl, _, kind, pa, _⟩ <;>
      exact ⟨.inr (.inr rfl), ready.2.2.1, fun h => absurd h (by decide), kind, pa⟩

variable {inv : InventoryWitnesses}
variable {real : Type} [SailReal real] [SailReal.Laws real]
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory]
    [RestoreAlg.Facts] [RestoreCompose.Facts]
theorem integerResidual [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [RestoreComposeMono.Facts] [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    (H : S3HypFullG fullInventory inv s c acc)
    (simple : ∀ sF sX drawn w r (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX r d cs → d.form ∈ integerForms →
      ErrorCalls @ErrorCallQ (censusWritesFp d.witness) simpleKinds sX @PartTakenTerm)
    (rest : ∀ sF sX drawn w r (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX r d cs → d.form ∉ integerForms →
      ErrorCase real r d cs ∨ FaultCase real sX r d cs) : OtherFormRegs real inv s := by
  exact integerCases H directEntry simple rest

end
end CertiFFI.Card.Execution.Release.Export.Faults
