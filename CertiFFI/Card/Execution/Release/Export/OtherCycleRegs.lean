/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.Premises
public import IsaWitness.Release.Export.FaultCasesFacts
public import IsaWitness.Release.Export.RunScoped
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SeeProjection
public import OSWitness.Deploy.Execution.ProjOfExec
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.EntryProjection
public import CertiFFI.Card.Execution.Proof.Entry.WalkChain
public import CertiFFI.Card.Execution.Proof.Entry.FetchFlatAlt
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Entry.EntryReturnEnd
public import IsaWitness.Cycle.Export.UserStepConditions
public import CertiFFI.Card.Execution.Cycle.Export.MemFetchProj
public import IsaWitness.Cycle.Export.S3V2

public noncomputable section
open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Proof (l1CycleStart357S_toS3HypFullG)
open IsaWitness.Release.Export.Faults (OtherFormRegs)
open IsaWitness.Release.Export.Proof (projRegs_of_execForm)
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false

/-- Project a non-SVC cycle by eliminating its signed S3 outcome. The entry frames and the
no-target retry path remain explicit obligations, separate from the per-form error proofs. -/
theorem otherCycle_regs
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Step.UserSyncEnd.Facts]
    [RestoreAlg.Facts] [RestoreCompose.Facts] [RestoreComposeMono.Facts]
    [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {canon inv : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : ArchFacts.CfgAtControlLocal) (hS4 : s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean canon)
    (hDraws : ∀ (f : Form) (W : FormWitness f), canon f = some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (start : L1CycleStartPremises357S canon inv s c acc) (cfg : CfgScope s)
    (wr : WitnessedRetry inv s c acc) (scope : S3RunScope real @LandScopeQ357S inv s)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) (localRegs : OtherFormRegs real inv s)
    (retry : NoTargetRetryV2 real inv s t → projRegs t = projRegs s)
    (interrupt : ∀ cls, InterruptOutcome cls s t →
      (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      t.regs.bank_BitVec_64 (elrOf t.regs.PSTATE.EL) = s.regs._PC)
    (fetch : ∀ b u drawn cls, ReachFetch s b drawn →
      ExceptionOutcomeFrom fetchEntryFp cls b u → SyncEnd u t →
      b.regs.PSTATE.EL = 0#2 ∧ b.regs.PSTATE.nRW = 0#1 ∧ CycleEpilogueReady u ∧
      (∀ i : Fin 32, (u.regs._Z[i]).extractLsb' 0 128 = (b.regs._Z[i]).extractLsb' 0 128) ∧
      u.regs.bank_BitVec_64 (elrOf u.regs.PSTATE.EL) = b.regs._PC)
    (undef : ∀ x u, ExecW x u → ExceptionOutcomeFrom [] .undefined u t →
      (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (u.regs._Z[i]).extractLsb' 0 128) ∧
      t.regs.bank_BitVec_64 (elrOf t.regs.PSTATE.EL) = u.regs._PC) :
    projRegs t = projRegs s := by
  have H := l1CycleStart357S_toS3HypFullG start
  obtain ⟨_, v, hv, outcome, _⟩ :=
    IsaWitness.Export.S3V2.classifiedV2G real inv s c acc H cfg wr scope
  rw [hc] at hv
  cases hv
  rcases outcome with normal | hr
  · cases normal with
    | instr => contradiction
    | exc cls exc =>
      rcases exc with ⟨_, hi⟩ | sync
      · obtain ⟨z, pc⟩ := interrupt cls hi
        exact projRegs_of_interrupt start.runState.el0 start.runState.aarch64 hi z pc
      cases sync with
      | fetch cls b u drawn reach _ entry finish =>
        obtain ⟨el, a64, ready, z, pc⟩ := fetch b u drawn cls reach entry finish
        have ne : u.regs.PSTATE.EL ≠ 0#2 := finish.2.1.elPreserved ▸ nz
        have eq := Entry.projRegs_of_retryEntry_end el a64 entry (by decide) z pc finish ready ne
        exact eq.1.trans (Translation.projRegs_of_reachFetch H.toS3HypG reach)
      | taken cls f x r u drawn w d cs reach form run _ finish =>
        have ne : u.regs.PSTATE.EL ≠ 0#2 := finish.2.1.elPreserved ▸ nz
        have args := scope f x r drawn w d cs reach form
        obtain ⟨ready, eq⟩ := (localRegs f x drawn w r d cs reach form args u).2 run ne
        exact (entryEnd_regs finish ready ne).1.trans (eq.trans
          (projRegs_of_execForm hCL hS4 hP hClean hDraws H reach form))
      | undefined f x r u drawn w d cs e reach form run kind _ entry =>
        have args := scope f x r drawn w d cs reach form
        have ok := IsaWitness.Cycle.Export.RunScoped.runScoped real inv s c acc H cfg
          f x r drawn w d cs reach form args
        rw [run] at ok
        have nt : IsExceptionTaken e = false := by cases e <;> first | rfl | contradiction
        have ew : ExecW x u := by simpa only [RunOK, nt, Bool.false_eq_true, ite_false] using ok.2
        obtain ⟨z, pc⟩ := undef x u ew entry
        have user := ew.1.1.user
        have eq := projRegs_of_retryEntry user.el0 user.aarch64 entry rfl z pc
        have pre := (localRegs f x drawn w r d cs reach form args u).1 e run kind ew
        exact eq.trans (pre.trans (projRegs_of_execForm hCL hS4 hP hClean hDraws H reach form))
  · exact retry hr

end CertiFFI.Card.Execution.Release.Export.Faults
