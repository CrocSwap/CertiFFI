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



variable [IsaWitness.ModelIface.Step.S3WriteP.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
variable {W : Footprint} {sX s t : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} {n : Nat} {old cmp op : BitVec (8*n)}
    (back : DataMemoryBacked sX) (inv : ExecInvW W sX s) (entry : MemPremises sX)
    (host : runVal (TranslationRegime EL0) sX = some .Regime_EL20) (wb : WBMap sX)
    (scope : InScope s va acc c) (atom : Atomic.AtomicAcc acc)
    (mso : featureAt s.regs .FEAT_MTE_STORE_ONLY = false)
    (width : SizeOK n) (aligned : IsAligned__1 va (n : Int) = true)
    (sep : ReadDescDisjoint sX)
    (inj : ReadPAInjOn sX (fun y => y.toNat ∈ (List.range n).map (va.toNat + ·)))
    (low : va.toNat + n ≤ 2^55)
include back inv entry host wb scope atom mso width aligned sep inj low

theorem atomic_call_cut (hr : (Mem.Call.atomic va cmp op acc).run s = .ok old t) :
    (∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (old.extractLsb' (8 * i) 8)) ∧
    NoSveData s t ∧
    dataVATraceV3 (eventDelta s t) = (some va.toNat, n, false) ::
      (if IsaWitness.Std.Leak.TypedMem.atomicCmpFail acc.modop cmp old then [] else [(some va.toNat, n, true)]) ∧
    let res := Atomic.result acc.modop old cmp op
    if res.1 then
      let L := [(false, va, n)]
      MemFaultCutV3 s t L (accBytes L).length []
    else
      let L := [(false, va, n), (true, va, n)]
      MemFaultCutV3 s t L (accBytes L).length (byteWrites va res.2 n) := by
  obtain ⟨ax,post,path,chunks⟩ := atomic_reached back inv entry scope atom mso width aligned hr
  obtain ⟨bytes,frame⟩ := atomic_aligned_frame inv scope.cfg atom (data_backed_at_call back inv)
    sep inj width aligned low chunks post
  obtain ⟨pref,t3,t2,ns,eq⟩ := atomic_path_events back inv wb host ax path
  refine ⟨bytes, ?_, t3, ?_⟩
  · exact noSveData_of_traceEq (t3.trans t2.symm)
  dsimp only at frame ⊢
  rw [atomicCmpFail_eq_result _ _ _ op] at t3 t2
  cases hf : (Atomic.result acc.modop old cmp op).1 with
  | true =>
    simp only [hf, ↓reduceIte, Bool.true_eq_false] at frame t3 t2 ⊢
    exact (atomicFail_cutV3_of_trace pref t3 t2 (by simpa using frame)).1
  | false =>
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at t3 ⊢
    refine atomic_write_done low pref eq ?_ ?_
    · intro b
      simp [runBytesV3,t3,traceBytes,accBytes]
    · simpa [hf] using frame

theorem rmw_call_cut (success : (Atomic.result acc.modop old cmp op).1 = false)
    (hr : (Mem.Call.atomic va cmp op acc).run s = .ok old t) :
    (∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (old.extractLsb' (8 * i) 8)) ∧
    NoSveData s t ∧
    dataVATraceV3 (eventDelta s t) = [(some va.toNat,n,false),(some va.toNat,n,true)] ∧
    MemFaultCutV3 s t [(false,va,n),(true,va,n)]
      (accBytes [(false,va,n),(true,va,n)]).length
      (byteWrites va (Atomic.result acc.modop old cmp op).2 n) := by
  have h := atomic_call_cut back inv entry host wb scope atom mso width aligned sep inj low hr
  simpa only [atomicCmpFail_eq_result _ _ _ op, success, Bool.false_eq_true, ↓reduceIte] using h

theorem cas_call_cut (cas : acc.modop = .MemAtomicOp_CAS)
    (hr : (Mem.Call.atomic va cmp op acc).run s = .ok old t) :
    (∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (old.extractLsb' (8 * i) 8)) ∧
    if cmp = old then
      let L := [(false, va, n), (true, va, n)]
      MemFaultCutV3 s t L (accBytes L).length (byteWrites va op n)
    else
      let L := [(false, va, n)]
      MemFaultCutV3 s t L (accBytes L).length [] := by
  obtain ⟨bytes,_,_,cut⟩ := atomic_call_cut back inv entry host wb scope atom mso width aligned sep
    inj low
    hr
  refine ⟨bytes,?_⟩
  by_cases he : cmp = old <;> simpa [cas, Atomic.result,he] using cut

theorem coupleCAS_actual (cas : acc.modop = .MemAtomicOp_CAS)
    (hr : (Mem.Call.atomic va cmp op acc).run s = .ok old t)
    {H : Handler} {f g : State} {k : BitVec (8*n) → Prog}
    (flat : H (.mem (.atomic va cmp op acc)) f = .ok old g)
    (next : CutCoupled H plainAccsR atomicWritesR (k old) t g) :
    CutCoupled H plainAccsR atomicWritesR (.call (fun _ => .mem (.atomic va cmp op acc)) k) s f :=
  coupleCAS cas hr flat
    (cas_call_cut back inv entry host wb scope atom mso width aligned sep inj low cas hr).2 next

end TypedMem
end CertiFFI.Card.Execution.Std.Leak
