/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SimdAbortV3
public import CertiFFI.Card.Execution.Release.Export.SplitAbortV3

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
open StoreLoop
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


/-- A split write call can retire either zero bytes or its entire low half.
The two branches expose the GPR pair and ASIMD call preconditions independently. -/
theorem pair_store_abortCutsV3 {W : Footprint} {sX s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (back : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (host : c.regime = .Regime_EL20) (scope : InScope s va acc c) (store : StoreAcc acc)
    (memory : MemPremises s) (little : runVal (BigEndian acc.acctype) s = some false)
    (sep : ReadDescDisjoint s) :
    (∀ (_hW : WriteFpOK W) (_ha : sX.regs.PSTATE.nRW = 0#1)
      (n : Nat) (_gpr : acc.acctype = .AccessType_GPR)
      (_width : n = 8 ∨ n = 16) (_aligned : isAligned va (n / 2) = true)
      (_crosses : ¬ inQuantity16 va n) (v : BitVec (n * 8))
    (_firstRam : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (_secondRam : ∀ low t,
      StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low t →
      InScope t (BitVec.addInt va (readHalf n)) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc true) (BitVec.addInt va (readHalf n))).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (_one : ∀ (x t : State) (lo : BitVec (readHalf n * 8)), Frame s x →
      AArch64_MemSingle_set__1 va (readHalf n) acc true false lo x = .ok () t →
      EventsPrefix x t ∧ NoSveData x t ∧ dataVATraceV2 (eventDelta x t) = [(some va.toNat, readHalf
        n, true)])

    (_low : va.toNat + n ≤ 2^55)
    (_inj : ReadPAInjOn s (fun q => va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + n))
    {z : State} (_ab : (Mem.Call.writeP va n acc true v).run s = .error (.User
      (.Error_ExceptionTaken
      ())) z),
      NoSveData s z ∧ ∃ k < n, (k = 0 ∨ k = readHalf n) ∧
      MemFaultCutV3 s z [(true, va, n)] k (byteWrites va v k)) ∧
    (∀ (pair : Bool) (_eight : va.toNat % 8 = 0) (_simd : acc.acctype = .AccessType_ASIMD)
      (value : BitVec 128)
    (_firstRam : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then 8 else
      16))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56)
    (_secondRam : ∀ low t,
      PairPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then 8 else 16)))
        va) c.ee 8 low t →
      InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc (IsAligned__1 va (if pair then 8 else 16)))
          (BitVec.addInt va 8)).alts, ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56)
    (_one : ∀ (x t : State) (lo : BitVec 64), Frame s x →
      AArch64_MemSingle_set__1 va 8 acc (IsAligned__1 va (if pair then 8 else 16)) pair lo x = .ok
        () t →
      EventsPrefix x t ∧ NoSveData x t ∧ dataVATraceV2 (eventDelta x t) = [(some va.toNat, 8,
        true)])
     (_low : va.toNat + 16 ≤ 2^55)
    (_inj : ReadPAInjOn s (fun q => va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + 16))
    {z : State} (_ab : (Mem.Call.writeP va 16 acc pair value).run s = .error (.User
      (.Error_ExceptionTaken
      ())) z),
      NoSveData s z ∧ ∃ k < 16, (k = 0 ∨ k = 8) ∧
      MemFaultCutV3 s z [(true, va, 16)] k (byteWrites va value k)) := by
  constructor
  · intro hW ha n gpr width aligned crosses v first second one low inj z ab
    exact memSplit_store_abortCutV3 hW ha back inv host scope store gpr memory width aligned
      crosses little v first second one sep low inj ab
  · intro pair eight simd value first second one low inj z ab
    change Mem_set__1 va 16 acc pair value s = _ at ab
    unfold Mem_set__1 at ab
    exact memSimd_store_abortCutV3 back inv host scope store memory pair eight simd little
      value first second one sep low inj ab

end CertiFFI.Card.Execution.Std.Leak
