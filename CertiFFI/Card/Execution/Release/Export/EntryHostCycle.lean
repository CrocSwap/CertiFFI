/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.Premises
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SeeProjection
public import OSWitness.Deploy.Execution.ProjOfExec
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.EntryProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Entry.OtherCycleSyndrome
public import CertiFFI.Card.Execution.Proof.Entry.RetryInventory
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Entry.EntryEndRegs
public import IsaWitness.Cycle.Export.UserStepConditions
public import OSWitness.Deploy.Execution.SvcHost
public import CertiFFI.Card.Execution.Proof.Entry.SvcNoRetry
public import CertiFFI.Card.Execution.Proof.Entry.EntryHostCycle
public import IsaWitness.Release.Export.Proof.Entry.ResetRunFacts
public import IsaWitness.Cycle.Export.S3V2

public noncomputable section
open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Proof (l1CycleStart357S_toS3HypFullG)
open IsaWitness.Release.Export.Proof.Entry (svcForm)
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.User.Entry CertiFFI.Card.Execution.Proof.Entry
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
namespace CertiFFI.Card.Execution.Release.Export.Host
set_option autoImplicit false

/-- Recover the host PC from a tagged form-local saved return address. The interrupt branch
needs the pending-interrupt witness because an interrupt receipt alone omits the draws. -/
theorem entryHostPC_of_cycle
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.Step.UserSvc.Facts] [IsaWitness.ModelIface.Step.UserSyncEnd.Facts]
    [RestoreAlg.Facts] [RestoreCompose.Facts] [RestoreComposeMono.Facts]
    [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {canon inv : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : ArchFacts.CfgAtControlLocal) (hS4 : s4_fetchInstr_stmt)
    (start : L1CycleStartPremises357S canon inv s c acc) (cfg : CfgScope s)
    (wr : WitnessedRetry inv s c acc) (scope : S3RunScope real @LandScopeQ357S inv s)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (nz : t.regs.PSTATE.EL ≠ 0#2)
    (pending : ∀ cls, (cls = .irq ∨ cls = .fiq ∨ cls = .serror) → InterruptOutcome cls s t →
      ∃ req p u, cycleDraws s = .ok req p ∧ TakePendingInterrupts req p = .ok true u)
    (noSee : ∀ (W : FormWitness svcForm) (cs : Case W.spec.Fields) (x : W.spec.Fields)
        (sX s1 : State) (e : exception),
      canon svcForm = some W → cs ∈ W.spec.cases → cs.ctx.Holds sX.regs →
      (cs.prog real x).run sX = .error (.User e) s1 → IsSEE e = false)
    (tagged : ∀ f x drawn w r u (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s f x drawn w → ExecForm real inv w x r d cs →
      Exception.SvcDecode.IsSvcWord w = true → SvcHost x →
      (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u →
      u.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady u ∧
      (((Boundary.entryEsr u).toNat >>> 26) % 64 = 21 → elrAt u.regs = (projRegs x).pc + 4#64)) :
    EntryHostPC s t := by
  intro host ec hw
  have H := l1CycleStart357S_toS3HypFullG start
  obtain ⟨_, v, hv, outcome, _⟩ :=
    IsaWitness.Export.S3V2.classifiedV2G real inv s c acc H cfg wr scope
  rw [hc] at hv
  cases hv
  rcases outcome with normal | retry
  · cases normal with
    | instr => contradiction
    | exc cls exc =>
      rcases exc with ⟨kind, hi⟩ | sync
      · obtain ⟨_, _, _, draw, taken⟩ := pending cls kind hi
        exact (hw (cycleSvcWord_interrupt draw taken)).elim
      cases sync with
      | fetch cls b u drawn reach err _ _ =>
        exact (hw (cycleSvcWord_fetch_error start.runState.aarch64 start.runState.hnoReset
          reach err)).elim
      | undefined _ _ _ _ _ _ _ _ _ _ _ _ _ _ entry =>
        exact (entryEsr_ne_svc entry (by decide) (by decide) (by decide) ec).elim
      | taken cls f x r u drawn w d cs reach form run _ finish =>
        have ne : u.regs.PSTATE.EL ≠ 0#2 := finish.2.1.elPreserved ▸ nz
        have svc := svcWord_of_reachExec start.runState.aarch64 start.runState.hnoReset hw reach
        have hx := svcHost_of_reachExec hCL hS4 host H reach
        obtain ⟨ready, addr⟩ := tagged f x drawn w r u d cs reach form svc hx run ne
        obtain ⟨eq, _, _, esr⟩ := entryEnd_regs finish ready ne
        rw [esr] at ec
        have pc : (projRegs u).pc = elrAt u.regs := by simp [projRegs, ne]
        rw [eq, pc, addr ec, projRegs_of_reachExec hCL hS4 H reach, BitVec.add_sub_cancel]
  · exact (svc_no_retry_of_noSee start hw noSee retry).elim

end CertiFFI.Card.Execution.Release.Export.Host
