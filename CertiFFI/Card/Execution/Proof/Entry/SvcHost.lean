/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import CertiFFI.Card.Execution.Proof.PremisesApi
public import IsaWitness.Cycle.Interface.Kit

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Release IsaWitness.Cycle.Proof.User
open CertiFFI.Card.Execution.Assumptions
open CertiFFI.Card.Execution.Proof
namespace CertiFFI.Card.Execution.Proof.Entry
set_option autoImplicit false

/-- `SvcHost` is preserved across any `ExecInvW W sX u` whose footprint excludes `HCR_EL2`. -/
theorem svcHost_of_execInvW {W : Footprint} {sX u : State}
    (host : SvcHost sX)
    (hdisj : ∀ l ∈ W, LocAlg.overlap (.bBitVec_64 .HCR_EL2) l = false)
    (inv : ExecInvW W sX u) : SvcHost u := by
  have hcomm := LocAlg.copy_restore_comm hdisj u.regs sX.regs u.regs
  rw [inv.2, LocAlg.copy_self] at hcomm
  have heq := congrArg (fun r : Regs => r.bank_BitVec_64 .HCR_EL2) (hcomm.trans inv.2)
  simp only [Loc.copy] at heq
  exact svcHost_of_hcr host heq

/-- `SvcHost` at cycle start reaches the decode state `sX`. -/
theorem svcHost_reachExec_of_cycle [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    {canon inv : InventoryWitnesses} {s sF sX : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hCL : ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (host : SvcHost s) (start : L1CycleStartPremises357S canon inv s c acc)
    (reach : ReachExec s sF sX drawn w) : SvcHost sX :=
  svcHost_of_reachExec hCL hS4 host (l1CycleStart357S_toS3HypFullG start) reach

end CertiFFI.Card.Execution.Proof.Entry
