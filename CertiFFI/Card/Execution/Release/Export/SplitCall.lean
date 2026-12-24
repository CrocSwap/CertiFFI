/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.MemReadPair
public import CertiFFI.Card.Execution.Release.Export.PairAbortV3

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

namespace Halves
variable {W : Footprint} {sX s : State} {va : BitVec 64} {n k : Nat}
  {acc : AccessDescriptor} {c : Cfg} {flag : Bool}

omit sl sp [IsaWitness.ModelIface.Step.S3WriteP.Facts] db pr in
private theorem trace_low (back : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (scope : InScope s va acc c) (store : StoreAcc acc) (width : SizeOK k)
    (quantity : inQuantity16 va k) (entry : MemPremises sX) (wb : WBMap sX)
    (regime : runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    {pair : Bool} (x t : State) (lo : BitVec (k * 8)) (fr : Frame s x)
    (run : AArch64_MemSingle_set__1 va k acc flag pair lo x = .ok () t) :
    EventsPrefix x t ∧ NoSveData x t ∧ dataVATraceV2 (eventDelta x t) =
      [(some va.toNat, k, true)] := by
  have hx := execInvW_of_sameRegs_takenInv' inv fr.1
    (takenInv_congr' fr.2.1 fr.2.2.2.2.2.2 inv.1.1.2.2.2.2.2)
  have ax : TypedMem.Access va k acc true :=
    ⟨scope.el0, ⟨store.gpr, scope.nonsecure, scope.plain⟩, store.write, width,
      TypedMem.page_of_quantity width quantity⟩
  have o := Recovered.readFacts
  obtain ⟨p, ns, _⟩ := CertiFFI.Card.Execution.Std.Leak.TypedMem.Access.single_noSve ax back entry regime wb hx run
  obtain ⟨_, log⟩ := singleWriteTrace IsaWitness.ModelIface.Arch.readCtrlAfterWalk
    dataVATraceV2 (.inl rfl) dataVATraceV2_append va k acc flag pair x t lo ax
    (o.memory back hx entry).noMTE2 (noTme hx) hx.1.1.1.1.off.speIdle
    (o.walkV2 ax back hx wb (o.controls back hx regime) flag) run
  exact ⟨p, ns, log⟩

omit [IsaWitness.ModelIface.Step.S3DataAbort.Facts] sl
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts] [IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [IsaWitness.ModelIface.Step.S3WriteP.Facts] db pr
  [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.Step.S3DcKit.Facts] in
private theorem ram (back : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (scope : InScope s va acc c) (store : StoreAcc acc) (width : SizeOK k)
    (quantity : inQuantity16 va k) :
    ∀ alt ∈ (translate c (memOf s) (accessOf acc flag) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < k, isMMIO (pa + i) = false) ∧ pa + k ≤ 2 ^ 56 := by
  intro alt ha pa attrs ng gp ok
  have nf : (accessOf acc flag).fetch = false := by
    rcases store.gpr with g | g <;> unfold accessOf <;> rw [g] <;> rfl
  obtain ⟨ordinary, bound, _⟩ := quantityBacked_of_execInvW' back inv scope.cfg nf
    width quantity alt ha pa attrs ng gp ok
  exact ⟨ordinary, bound⟩

omit sl [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] db pr
  [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.Step.S3DcKit.Facts] in
private theorem high (back : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (scope : InScope s va acc c) (store : StoreAcc acc) (width : SizeOK k)
    (quantity : inQuantity16 va k) (low : va.toNat + n ≤ 2^55) (lt : k < n)
    {t : State} {lo : BitVec (8*k)}
    (post : PairPost s (translate c (memOf s) (accessOf acc flag) va) c.ee k lo t) :
    ExecInvW W sX t ∧ InScope t (BitVec.addInt va k) acc c := by
  have regs : t.regs = s.regs := by obtain ⟨_, _, _, _, _, _, _, r, _⟩ := post; exact r
  have tags : t.tags = s.tags := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ht⟩ := post
    exact ht
  have nf : (accessOf acc flag).fetch = false := by
    rcases store.gpr with g | g <;> unfold accessOf <;> rw [g] <;> rfl
  have ti := pair_inv back inv.1.1.2.2.2.2.2
    ((inv.1.1.2.2.2.2.1 va).symm.trans scope.cfg) nf
    (show (accessOf acc flag).write = true from store.write)
    (fun a ha pa attrs ng gp ok => page_of_quantity' width quantity ha ok) post tags
  have ht := execInvW_of_sameRegs_takenInv' inv regs ti
  have ns : NoVaRangeStraddle' va n := by
    intro i hi
    simp only [BitVec.getLsbD, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  have cfg : cfgAt s (BitVec.addInt va k) = some c := by
    rw [sp.addInt_natCast]
    exact (straddle_cfgs' inv scope.cfg ns).1 k lt
  obtain ⟨d, here⟩ := inScope_of_execInvW' back ht (BitVec.addInt va k) acc scope.el0
    scope.nonsecure store.gpr scope.plain
  have eq := Option.some.inj (here.cfg.symm.trans (ft.cfgAt_some_of_regs cfg regs))
  subst d
  exact ⟨ht, here⟩
end Halves


/-- GPR and ASIMD split write calls. Both RAM checks and the successful low-half
trace are derived from the model at the reached state. -/
theorem split_calls_abortV3 {W : Footprint} {sX s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (back : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (host : c.regime = .Regime_EL20) (scope : InScope s va acc c) (store : StoreAcc acc)
    (memory : MemPremises s) (little : runVal (BigEndian acc.acctype) s = some false)
    (sep : ReadDescDisjoint s) (entry : MemPremises sX) (wb : WBMap sX)
    (regime : runVal (TranslationRegime EL0) sX = some .Regime_EL20) :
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

  obtain ⟨gpr, simd⟩ := pair_store_abortCutsV3 back inv host scope store memory little sep
  constructor
  · intro hW ha n g width aligned crosses v low inj z ab
    have hw : SizeOK (readHalf n) := by
      unfold SizeOK
      rcases width with rfl | rfl <;> decide
    have al : isAligned va (readHalf n) = true := by
      rwa [IsaWitness.Std.Mem.Store.readHalf_eq]
    have q := sp.inQuantity16_of_aligned hw al
    have lt : readHalf n < n := by rcases width with rfl | rfl <;> decide
    refine gpr hW ha n g width aligned crosses v (Halves.ram back inv scope store hw q) ?_
      (Halves.trace_low back inv scope store hw q entry wb regime) low inj ab
    intro lo t post
    have pair : PairPost s (translate c (memOf s) (accessOf acc true) va) c.ee
        (readHalf n) lo t := by
      obtain ⟨b, hb, pa, atts, ng, gp, ok, r, m, _, _, rest⟩ := post
      exact ⟨b, hb, pa, atts, ng, gp, ok, r, m, rest⟩
    obtain ⟨ht, here⟩ := Halves.high back inv scope store hw q low lt pair
    exact ⟨here, Halves.ram back ht here store hw
      (IsaWitness.Std.Mem.Store.readSecond_quantity width aligned)⟩
  · intro pair eight g value low inj z ab
    obtain ⟨q1, q2⟩ := simdHalf_quantities eight
    have hw : SizeOK 8 := by unfold SizeOK; decide
    refine simd pair eight g value (Halves.ram back inv scope store hw q1) ?_
      (Halves.trace_low back inv scope store hw q1 entry wb regime) low inj ab
    intro lo t post
    obtain ⟨ht, here⟩ := Halves.high back inv scope store hw q1 low (by decide) post
    exact ⟨here, Halves.ram back ht here store hw q2⟩

end CertiFFI.Card.Execution.Std.Leak
