/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SplitCall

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

theorem split_calls_abortV3_backed {W : Footprint} {sX s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (back : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (host : c.regime = .Regime_EL20) (scope : InScope s va acc c) (store : StoreAcc acc)
    (sep : ReadDescDisjoint s) (entry : MemPremises sX) (wb : WBMap sX) :
    (∀ (_hW : WriteFpOK W) (_ha : sX.regs.PSTATE.nRW = 0#1)
      (n : Nat) (_gpr : acc.acctype = .AccessType_GPR)
      (_width : n = 8 ∨ n = 16) (_aligned : isAligned va (n / 2) = true)
      (_crosses : ¬ inQuantity16 va n) (v : BitVec (n * 8))
    (_low : va.toNat + n ≤ 2^55)
    (_inj : ReadPAInjOn s (fun q => va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + n))
    {z : State} (_ab : (Mem.Call.writeP va n acc true v).run s = .error (.User
      (.Error_ExceptionTaken
      ())) z),
      NoSveData s z ∧ ∃ k < n, (k = 0 ∨ k = readHalf n) ∧
      MemFaultCutV3 s z [(true, va, n)] k (byteWrites va v k)) ∧
    (∀ (pair : Bool) (_eight : va.toNat % 8 = 0) (_simd : acc.acctype = .AccessType_ASIMD)
      (value : BitVec 128)
    (_low : va.toNat + 16 ≤ 2^55)
    (_inj : ReadPAInjOn s (fun q => va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + 16))
    {z : State} (_ab : (Mem.Call.writeP va 16 acc pair value).run s = .error (.User
      (.Error_ExceptionTaken
      ())) z),
      NoSveData s z ∧ ∃ k < 16, (k = 0 ∨ k = 8) ∧
      MemFaultCutV3 s z [(true, va, 16)] k (byteWrites va value k)) := by
  have memory := memPremises_of_execInvW' back inv entry
  have little := (data_backed_at_call back inv).littleEndian acc.acctype
  obtain ⟨_, facts⟩ := tf.cfgAt_facts ((inv.1.1.2.2.2.2.1 va).symm.trans scope.cfg)
  have regime := facts.regime.trans (congrArg some host)
  exact split_calls_abortV3 back inv host scope store memory little sep entry wb regime

variable [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
theorem memBytes_store_abortCutV3_backed {sX s z : State} {W : Footprint} {c : Cfg} {va : BitVec 64}
    {acc : AccessDescriptor} {n : Nat} (back : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (scope : InScope s va acc c) (host : c.regime = .Regime_EL20)
    (store : StoreAcc acc)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (v : BitVec (n * 8)) (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))
      = false)
    (crosses : ¬ inQuantity16 va n)
    (sep : ReadDescDisjoint s) (low : va.toNat + n ≤ 2^55)
    (inj : ReadPAInjOn s (fun y => va.toNat ≤ y.toNat ∧ y.toNat < va.toNat + n))
    (entry : MemPremises sX) (wb : WBMap sX)
    (ab : Mem_set__2 va n acc pair false v s = .error (.User (.Error_ExceptionTaken ())) z) :
    NoSveData s z ∧ ∃ k < n, MemFaultCutV3 s z [(true, va, n)] k (byteWrites va v k) := by
  have memory := memPremises_of_execInvW' back inv entry
  have little := (data_backed_at_call back inv).littleEndian acc.acctype
  obtain ⟨_, facts⟩ := tf.cfgAt_facts ((inv.1.1.2.2.2.2.1 va).symm.trans scope.cfg)
  have regime := facts.regime.trans (congrArg some host)
  exact memBytes_store_abortCutV3 back inv scope host store memory noHalves v width pair
    misaligned crosses little sep low inj entry wb regime ab

end CertiFFI.Card.Execution.Std.Leak
