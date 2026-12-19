/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.AtomicCallCut
public import CertiFFI.Card.Execution.Release.Export.AtomicMismatch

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

    (low : va.toNat + n ≤ 2^55)
include back inv entry host wb scope atom mso width aligned sep low

/-- Start-state read alias control on the owned range suffices for the actual atomic log,
including a CAS that returns the unequal old value. -/
theorem atomic_exec_cut {S : BitVec 64 → Prop}
    (inj : ReadPAInjOn sX S)
    (own : ∀ y : BitVec 64, y.toNat ∈ (List.range n).map (va.toNat + ·) → S y)
    (hr : (Mem.Call.atomic va cmp op acc).run s = .ok old t) :
    (∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (old.extractLsb' (8 * i) 8)) ∧
    let call := Call.mem (.atomic va cmp op acc)
    MemFaultCutV3 s t (plainAccsR s.regs call old)
      (accBytes (plainAccsR s.regs call old)).length (atomicWritesR s.regs call old) := by
  obtain ⟨vals,_,_,cut⟩ := atomic_call_cut back inv entry host wb scope atom mso width aligned
    sep (fun y hy => inj y (own y hy)) low hr
  refine ⟨vals,?_⟩
  dsimp only
  have h := atomic_log s.regs va acc cmp op old
  dsimp only at h cut
  rw [show plainAccsR _ _ _ = _ from congrArg Prod.fst h,
      show atomicWritesR _ _ _ = _ from congrArg Prod.snd h]
  split at cut <;> rename_i he <;> simp only [he, ↓reduceIte] <;> exact cut

omit low in
theorem cas_mismatch_done (cas : acc.modop = .MemAtomicOp_CAS) (ne : cmp ≠ old)
    (hr : (Mem.Call.atomic va cmp op acc).run s = .ok old t) :
    MemDoneCut s t [(false, va, n)] [] :=
  (cas_mismatch_cut back inv entry host wb scope atom mso width aligned sep cas ne hr).1

end TypedMem
end CertiFFI.Card.Execution.Std.Leak
