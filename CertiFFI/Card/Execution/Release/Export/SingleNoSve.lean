/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.ReadSingle
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.WriteSingleTrace

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open IsaWitness.Std.Leak.TypedMem
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace CertiFFI.Card.Execution.Std.Leak.TypedMem
set_option autoImplicit false
variable [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
variable [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
variable [IsaWitness.ModelIface.Step.S3DcKit.Facts]
variable [IsaWitness.ModelIface.Step.S3Straddle.Facts]
variable [IsaWitness.ModelIface.Arch.S3Straddle.Facts]

variable {W : Footprint} {sX s t : State} {va : BitVec 64} {n : Nat}
  {acc : AccessDescriptor} {aligned pair : Bool} {v : BitVec (n * 8)}

/-- A reached single-copy success has equal byte observations in both projections. -/
theorem Access.single_noSve {write : Bool} (a : Access va n acc write)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (inv : ExecInvW W sX s)
    (hr : if write then AArch64_MemSingle_set__1 va n acc aligned pair v s = .ok () t
      else AArch64_MemSingle_read__1 va n acc aligned pair s = .ok v t) :
    EventsPrefix s t ∧ NoSveData s t ∧ runBytesV3 s t = runBytes s t := by
  have o := Recovered.readFacts
  cases write
  · exact o.read_noSve a ram mem host wb inv hr
  have ctrl := o.controls ram inv host
  have off := (o.memory ram inv mem).noMTE2
  have run := singleWriteTrace IsaWitness.ModelIface.Arch.readCtrlAfterWalk
  obtain ⟨_, h2⟩ := run dataVATraceV2 (.inl rfl) dataVATraceV2_append
    va n acc aligned pair s t v a off (noTme inv) inv.1.1.1.1.off.speIdle
    (o.walkV2 a ram inv wb ctrl aligned) hr
  obtain ⟨hp, h3⟩ := run dataVATraceV3 (.inr rfl) dataVATraceV3_append
    va n acc aligned pair s t v a off (noTme inv) inv.1.1.1.1.off.speIdle
    (o.walkV3 a ram inv wb ctrl aligned) hr
  exact ⟨hp, runBytesV3_eq_iff_of_traceEq (h3.trans h2.symm)⟩

end CertiFFI.Card.Execution.Std.Leak.TypedMem
