/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Execution.Proof.Entry.SvcHost

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Release IsaWitness.Cycle.Proof.User
open CertiFFI.Card.Execution.Assumptions
open CertiFFI.Card.Execution.Proof
namespace CertiFFI.Card.Execution.Proof.Entry
set_option autoImplicit false

/-- SVC setup writes SEE and uses the three SVC call footprints. None changes HCR_EL2. -/
theorem svcHost_call {sX u : State} (host : SvcHost sX)
    (inv : ExecInvW (execWritesFp ([Loc.bInt .SEE] ++ callWrites
      [.checkSupervisorTrap, .callSupervisor, .branchTargetException])) sX u) : SvcHost u :=
  svcHost_of_execInvW host (by decide +kernel) inv

/-- Transport the host configuration from cycle start through fetch and SVC setup. -/
theorem svcHost_call_start [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    {canon inv : InventoryWitnesses} {s sF sX u : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hCL : ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (host : SvcHost s) (start : L1CycleStartPremises357S canon inv s c acc)
    (reach : ReachExec s sF sX drawn w)
    (call : ExecInvW (execWritesFp ([Loc.bInt .SEE] ++ callWrites
      [.checkSupervisorTrap, .callSupervisor, .branchTargetException])) sX u) :
    SvcHost sX ∧ SvcHost u := by
  have hx := svcHost_reachExec_of_cycle hCL hS4 host start reach
  exact ⟨hx, svcHost_call hx call⟩

end CertiFFI.Card.Execution.Proof.Entry
