/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.AtomicEvents
public import IsaWitness.ModelIface.Step.Export.UserAtomicWidth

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
/-- Invert the actual Sail width checks and return both traces at the operand's byte width.
The translation and RAM facts follow from the execution invariant. -/
theorem atomic_trace_at_callV3 {W : Footprint} {sX s t : State} {va : BitVec 64}
    {acc : AccessDescriptor} {k : Nat} {cmp op v : BitVec k}
    (back : DataMemoryBacked sX) (inv : ExecInvW W sX s) (entry : MemPremises sX)
    (host : runVal (TranslationRegime EL0) sX = some .Regime_EL20) (wb : WBMap sX)
    (el : acc.el = EL0) (rel : Rel2.isReleaseAccType acc) (atom : Atomic.AtomicAcc acc)
    (mso : featureAt s.regs .FEAT_MTE_STORE_ONLY = false)
    (run : MemAtomic va cmp op acc s = .ok v t) :
    EventsPrefix s t ∧ NoSveData s t ∧
    dataVATraceV3 (eventDelta s t) = (some va.toNat, k / 8, false) ::
      (if IsaWitness.Std.Leak.TypedMem.atomicCmpFail acc.modop cmp v then [] else [(some va.toNat, k / 8, true)]) ∧
    dataVATraceV3 (eventDelta s t) = dataVATraceV2 (eventDelta s t) := by
  obtain ⟨n,rfl,hs⟩ := atomic_width run
  obtain ⟨c,scope⟩ := inScope_of_execInvW' back inv va acc el rel.2.1 rel.1 rel.2.2
  change (Mem.Call.atomic va cmp op acc).run s = .ok v t at run
  obtain ⟨a,_,path,_⟩ := atomic_any_reached back inv entry scope atom mso hs run
  obtain ⟨pref,t3,t2,_⟩ := atomic_events_at back inv wb host a path
  have eq := t3.trans t2.symm
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  exact ⟨pref, noSveData_of_traceEq eq, t3, eq⟩

end TypedMem
end CertiFFI.Card.Execution.Std.Leak
