/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.AtomicReached
public import CertiFFI.Card.Execution.Release.Export.AtomicTrace

public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.AtomicSuccessDoneCut
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.AtomicTraceAtCallV3
public import IsaWitness.ModelIface.Step.Export.UserMonitorWalk
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.AtomicCouple
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Atomic.AtomicCasAligned

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint ReadPAInjOn)
open IsaWitness.Release.Instruction.Atomic IsaWitness.Std.Release
namespace CertiFFI.Card.Execution.Std.Leak
open StoreLoop TypedMem
open IsaWitness.Cycle.Proof.User.Translation (data_backed_at_call)
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TypedMem
variable [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
variable [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
variable [IsaWitness.ModelIface.Step.S3DcKit.Facts]
variable [IsaWitness.ModelIface.Step.S3Straddle.Facts]
variable [IsaWitness.ModelIface.Arch.S3Straddle.Facts]



variable [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
variable {W : Footprint} {sX s t : State} {va : BitVec 64} {acc : AccessDescriptor}
    {n : Nat} {old cmp op : BitVec (8*n)}
    (back : DataMemoryBacked sX) (inv : ExecInvW W sX s) (entry : MemPremises sX)
    (host : runVal (TranslationRegime EL0) sX = some .Regime_EL20) (wb : WBMap sX)
    (a : Access va n acc true) (atom : Atomic.AtomicAcc acc)
    (mso : featureAt s.regs .FEAT_MTE_STORE_ONLY = false)
include back inv entry host wb a atom mso

/-- Successful MemAtomic calls, including unaligned calls passing the LSE2 guard.
The actual returned value determines whether the model issued a write. -/
theorem atomic_call_events (hr : (Mem.Call.atomic va cmp op acc).run s = .ok old t) :
    EventsPrefix s t ∧ NoSveData s t ∧
    dataVATraceV3 (eventDelta s t) = (some va.toNat, n, false) ::
      (if IsaWitness.Std.Leak.TypedMem.atomicCmpFail acc.modop cmp old then [] else [(some va.toNat, n, true)]) ∧
    dataVATraceV3 (eventDelta s t) = dataVATraceV2 (eventDelta s t) ∧
    runBytesV3 s t = runBytes s t := by
  obtain ⟨c,scope⟩ := inScope_of_execInvW' back inv va acc a.el0 a.release.2.1
    a.release.1 a.release.2.2
  obtain ⟨_,_,path,_⟩ := atomic_any_reached back inv entry scope atom mso a.width hr
  obtain ⟨pref,t3,t2,_,eq⟩ := atomic_events_at back inv wb host a path
  have he := t3.trans t2.symm
  exact ⟨pref, noSveData_of_traceEq he, t3, he, eq⟩

theorem cas_write_bytes (cas : acc.modop = .MemAtomicOp_CAS)
    (hr : (Mem.Call.atomic va cmp op acc).run s = .ok cmp t) :
    EventsPrefix s t ∧ runBytesV3 s t = runBytes s t ∧
    runBytes s t = accBytes [(false, va, n), (true, va, n)] := by
  obtain ⟨pref,_,tr,_,eq⟩ := atomic_call_events back inv entry host wb a atom mso hr
  refine ⟨pref,eq,?_⟩
  rw [← eq]
  have ok : IsaWitness.Std.Leak.TypedMem.atomicCmpFail acc.modop cmp cmp = false := atomicCmpFail_cas_eq cas
  simp [runBytesV3, tr, ok, traceBytes, accBytes]

end TypedMem
end CertiFFI.Card.Execution.Std.Leak
