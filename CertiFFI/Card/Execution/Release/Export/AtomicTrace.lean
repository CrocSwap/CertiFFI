/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.Atomic
public import IsaWitness.Release.Export.UserWalkContract
public import CertiFFI.Card.Execution.Release.Export.PairAbortV3

public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.AtomicSuccessDoneCut
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.AtomicTraceAtCallV3
public import IsaWitness.ModelIface.Step.Export.UserMonitorWalk
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.AtomicCouple
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Atomic.AtomicCasAligned

@[expose] public noncomputable section
open IsaWitness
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


omit [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts] [IsaWitness.ModelIface.Step.S3DcKit.Facts]
  [IsaWitness.ModelIface.Step.S3Straddle.Facts] [IsaWitness.ModelIface.Arch.S3Straddle.Facts] in
theorem atomic_events_local {aligned : Bool} {s t : State} {va : BitVec 64} {n :
  Nat}
    {acc : AccessDescriptor} {cmp operand old : BitVec (8*n)}
    (walk : ∀ (request : Int) (q u : State) (ad : AddressDescriptor), Frame s q →
      AArch64_TranslateAddress va acc aligned request q = .ok ad u → IsFault ad = false →
      EventsPrefix q u ∧ dataVATraceV3 (eventDelta q u) = [] ∧
      isMMIO ad.paddress.address.toNat = false)
    (ax : Access va n acc true) (path : Atomic.PathAt aligned va acc cmp operand s old t) :
    EventsPrefix s t ∧
    dataVATraceV3 (eventDelta s t) = (some va.toNat, n, false) ::
      (if IsaWitness.Std.Leak.TypedMem.atomicCmpFail acc.modop cmp old then [] else [(some va.toNat, n, true)]) ∧
    dataVATraceV2 (eventDelta s t) = (some va.toNat, n, false) ::
      (if IsaWitness.Std.Leak.TypedMem.atomicCmpFail acc.modop cmp old then [] else [(some va.toNat, n, true)]) ∧
    Cycle.Proof.NoSveDataEventsV2 (eventDelta s t) ∧ runBytesV3 s t = runBytes s t := by

  obtain ⟨q,u,d,r,e,ad,request,status,fr,translation,good,de,read,er,write⟩ := path
  obtain ⟨pref,quiet,mm⟩ := walk request q u ad fr translation good
  have hv := translateAddress_vaddress va acc aligned request q u ad translation
  obtain ⟨hG,hU⟩ := Atomic.dataPage mm
  have pr : EventsPrefix s d :=
    ((EventsPrefix.of_eq fr.2.2.1).trans pref).trans (EventsPrefix.of_eq de)
  have empty : dataVATraceV3 (eventDelta s d) = [] := by
    simpa only [eventDelta,de,fr.2.2.1] using quiet
  unfold Atomic.WritePath at write
  rw [← atomicCmpFail_eq_result] at write
  cases hf : IsaWitness.Std.Leak.TypedMem.atomicCmpFail acc.modop cmp old with
  | true =>
    simp only [hf, ↓reduceIte] at write
    have eq := write.trans er
    have h := atomic_write_path_traceV3 (t := t) (cmp := cmp) (newv := operand)
      (retW := status) ax.release.1 hv pr empty hG hU read (by simp [hf, eq])
    simpa only [hf] using h
  | false =>
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at write
    obtain ⟨v, st, ev, wr⟩ := write
    have h := atomic_write_path_traceV3 (t := t) (cmp := cmp)
      (newv := (Atomic.result acc.modop old cmp operand).2) (retW := st)
      ax.release.1 hv pr empty hG hU read (by
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨v, ev.trans er, wr⟩)
    simpa only [hf] using h

theorem atomic_events_at {aligned : Bool} {W : Footprint} {sX s t : State} {va : BitVec 64} {n :
  Nat}
    {acc : AccessDescriptor} {cmp operand old : BitVec (8*n)}
    (back : DataMemoryBacked sX) (inv : ExecInvW W sX s) (wb : WBMap sX)
    (host : runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (ax : Access va n acc true) (path : Atomic.PathAt aligned va acc cmp operand s old t) :
    EventsPrefix s t ∧
    dataVATraceV3 (eventDelta s t) = (some va.toNat, n, false) ::
      (if IsaWitness.Std.Leak.TypedMem.atomicCmpFail acc.modop cmp old then [] else [(some va.toNat, n, true)]) ∧
    dataVATraceV2 (eventDelta s t) = (some va.toNat, n, false) ::
      (if IsaWitness.Std.Leak.TypedMem.atomicCmpFail acc.modop cmp old then [] else [(some va.toNat, n, true)]) ∧
    Cycle.Proof.NoSveDataEventsV2 (eventDelta s t) ∧ runBytesV3 s t = runBytes s t := by

  refine atomic_events_local ?_ ax path
  intro request q u ad fr translation good
  have ctrl := Recovered.readFacts.controls back inv host
  obtain ⟨pref,quiet,_,mm⟩ :=
    IsaWitness.Std.Leak.TypedMem.Access.walkRequestV3 ax back inv wb ctrl request aligned q u ad
      fr.1 fr.2.1 translation good
  exact ⟨pref,quiet,mm⟩

theorem atomic_path_events {W : Footprint} {sX s t : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {cmp operand old : BitVec (8*n)}
    (back : DataMemoryBacked sX) (inv : ExecInvW W sX s) (wb : WBMap sX)
    (host : runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (ax : Access va n acc true) (path : Atomic.AccessPath va acc cmp operand s old t) :
    EventsPrefix s t ∧
    dataVATraceV3 (eventDelta s t) = (some va.toNat, n, false) ::
      (if IsaWitness.Std.Leak.TypedMem.atomicCmpFail acc.modop cmp old then [] else [(some va.toNat, n, true)]) ∧
    dataVATraceV2 (eventDelta s t) = (some va.toNat, n, false) ::
      (if IsaWitness.Std.Leak.TypedMem.atomicCmpFail acc.modop cmp old then [] else [(some va.toNat, n, true)]) ∧
    Cycle.Proof.NoSveDataEventsV2 (eventDelta s t) ∧ runBytesV3 s t = runBytes s t :=
  atomic_events_at back inv wb host ax path

end TypedMem
end CertiFFI.Card.Execution.Std.Leak
