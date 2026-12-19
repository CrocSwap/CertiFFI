/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.WriteExec
public import IsaWitness.ModelIface.Step.Export.UserWriteAggregate

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open IsaWitness.Std.Leak.TypedMem
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace CertiFFI.Card.Execution.Std.Leak.TypedMem
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]


open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Release.Instruction.Syndrome
variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Step.S3DcKit.Facts]
  [IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Step.S3WriteP.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]

namespace Recovered
variable {W : Footprint} {sX : State} {acc : AccessDescriptor}
    (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (hel : acc.el = EL0) (rel : Rel2.isReleaseAccType acc)
include ram mem host wb hel rel

/-- Successful low-first aggregate write, including both halves and the byte loop. -/
theorem write2_bytesV3 (data : DataStoreAcc acc) (va : BitVec 64) (size : Nat) (ispair : Bool)
    (v : BitVec (size * 8))
    (hsz : SizeOK size) (hp : ispair = true → size = 8 ∨ size = 16)
    (ho : (acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va size = true) :
    BytesV3 W sX (VaRange true va size) (Mem_set__2 va size acc ispair false v) := by
  refine ReadContract.write2_bytesV3 readFacts ram mem hel rel
    ⟨data.data,data.write,data.read,data.plain⟩ ?_ va size ispair v hsz hp ho
  intro q n al pair w width pairSize hq ord s u t inv hr
  cases u
  have ac : Access q n acc true := Access.of_quantity hel rel data.write width hq
  obtain ⟨pref,tr⟩ := single_write_actualV3 ac ram mem host wb inv hr
  refine ⟨(writeExec ac ram mem inv data pairSize hq ord hr).1,pref,fun b => ?_⟩
  rw [runBytesV3,tr,traceBytes_one]

end Recovered
end CertiFFI.Card.Execution.Std.Leak.TypedMem
