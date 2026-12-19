/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.BackedSplit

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
private theorem castBytes (va : BitVec 64) {m n : Nat} (h : m = n) (v : BitVec m) (k : Nat) :
    byteWrites va (v.cast h) k = byteWrites va v k := by subst n; rfl

variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
  [ft : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]

variable
  [asf : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [sl : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
  [sp : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [IsaWitness.ModelIface.Step.S3WriteP.Facts]
  [db : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [pr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]



variable [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.Step.S3DcKit.Facts]

variable [tf : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]


variable {H : Handler} {s f g z : State} {W : Footprint} {sX : State} {c : Cfg}
    {va : BitVec 64} {acc : AccessDescriptor} {op : State → Call Unit} {cont : Unit → Prog}

theorem CutCoupled.cross_store_abort {n : Nat} (v : BitVec (n * 8)) (pair : Bool)
    (hs : op s = .mem (.writePO va n acc pair false v))
    (hf : op f = .mem (.writePO va n acc pair false v)) (flat : H (op f) f = .ok () g)
    (back : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (scope : InScope s va acc c) (host : c.regime = .Regime_EL20) (store : StoreAcc acc)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else
      (n : Int)) = false)
    (crosses : ¬ inQuantity16 va n)
    (sep : ReadDescDisjoint s) (low : va.toNat + n ≤ 2^55)
    (inj : ReadPAInjOn s (fun y => va.toNat ≤ y.toNat ∧ y.toNat < va.toNat + n))
    (entry : MemPremises sX) (wb : WBMap sX)
    (ab : Mem_set__2 va n acc pair false v s = .error (.User (.Error_ExceptionTaken ())) z) :
    CutCoupled H plainAccsR plainWritesR (.call op cont) s f := by
  obtain ⟨_, k, hk, cut⟩ := memBytes_store_abortCutV3_backed back inv scope host store noHalves
    v width pair misaligned crosses sep low inj entry wb ab
  refine CutCoupled.store_abort (i := k) (.inr (.inr ⟨pair,false,hf⟩)) flat
    (by rw [hs]; exact ab) ?_ (Nat.le_of_lt hk)
  rw [castBytes]
  exact ⟨cut.1,by simpa [accBytes] using hk⟩

theorem CutCoupled.split_store_abort {n : Nat} {v : BitVec (n * 8)}
    (hW : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (back : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (hs : op s = .mem (.writeP va n acc true v)) (hf : op f = .mem (.writeP va n acc true v))
    (flat : H (op f) f = .ok () g)
    (host : c.regime = .Regime_EL20) (scope : InScope s va acc c) (store : StoreAcc acc)
    (gpr : acc.acctype = .AccessType_GPR)
    (width : n = 8 ∨ n = 16) (aligned : isAligned va (n / 2) = true)
    (crosses : ¬ inQuantity16 va n)
    (sep : ReadDescDisjoint s) (low : va.toNat + n ≤ 2^55)
    (inj : ReadPAInjOn s (fun y => va.toNat ≤ y.toNat ∧ y.toNat < va.toNat + n))
    (entry : MemPremises sX) (wb : WBMap sX)
    (ab : (Mem.Call.writeP va n acc true v).run s = .error (.User (.Error_ExceptionTaken ())) z) :
    CutCoupled H plainAccsR plainWritesR (.call op cont) s f := by
  obtain ⟨_,k,hk,_,cut⟩ := (split_calls_abortV3_backed back inv host scope store sep entry wb).1
    hW ha n gpr width aligned crosses v low inj ab
  refine CutCoupled.store_abort (i := k) (.inr (.inl ⟨true,hf⟩)) flat
    (by rw [hs]; exact ab) ?_ (Nat.le_of_lt hk)
  rw [castBytes]
  exact ⟨cut.1,by simpa [accBytes] using hk⟩

theorem CutCoupled.simd_store_abort (back : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (pair : Bool) (v : BitVec 128)
    (hs : op s = .mem (.writePO va 16 acc pair false v))
    (hf : op f = .mem (.writePO va 16 acc pair false v))
    (flat : H (op f) f = .ok () g)
    (host : c.regime = .Regime_EL20) (scope : InScope s va acc c) (store : StoreAcc acc)
    (eight : va.toNat % 8 = 0) (simd : acc.acctype = .AccessType_ASIMD)
    (sep : ReadDescDisjoint s) (low : va.toNat + 16 ≤ 2^55)
    (inj : ReadPAInjOn s (fun y => va.toNat ≤ y.toNat ∧ y.toNat < va.toNat + 16))
    (entry : MemPremises sX) (wb : WBMap sX)
    (ab : Mem_set__2 va 16 acc pair false v s = .error (.User (.Error_ExceptionTaken ())) z) :
    CutCoupled H plainAccsR plainWritesR (.call op cont) s f := by
  obtain ⟨_,k,hk,_,cut⟩ := (split_calls_abortV3_backed back inv host scope store sep entry wb).2
    pair eight simd v low inj ab
  refine CutCoupled.store_abort (i := k) (.inr (.inr ⟨pair,false,hf⟩)) flat
    (by rw [hs]; exact ab) ?_ (Nat.le_of_lt hk)
  exact ⟨cut.1,by simpa [accBytes] using hk⟩

end CertiFFI.Card.Execution.Std.Leak
