/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.MemReadPair
public import CertiFFI.Card.Execution.Release.Export.HalfProgress

open IsaWitness.Std.Leak.StoreLoop (progress start)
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
open StoreLoop
open IsaWitness.Cycle.Proof.User.Translation (data_backed_at_call)
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
  [ft : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]

private theorem execInvW_same {s t sX : State} {W : Footprint}
    (hr : t.regs = s.regs) (hm : t.mem = s.mem) (ht : t.tags = s.tags)
    (h : ExecInvW W sX s) : ExecInvW W sX t :=
  execInvW_of_sameRegs_takenInv' h hr (takenInv_congr' hm ht h.1.1.2.2.2.2.2)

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

omit sp [IsaWitness.ModelIface.Step.S3DataAbort.Facts] ft
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [IsaWitness.ModelIface.Step.S3WriteP.Facts] in

private theorem half_run {W : Footprint} {sX t : State}
    (h : ExecInvW W sX t) {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} {n : Nat} (scope : InScope t va acc c) (store : StoreAcc acc)
    (host : c.regime = .Regime_EL20) (value : BitVec (n * 8)) (memory : MemPremises t)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (ram : ∀ alt ∈ (translate c (memOf t) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) :
    NormalOrTakenWith (fun u => (∀ q, cfgAt u q = cfgAt t q) ∧ EventsPrefix t u ∧
        dataVATraceV3 (eventDelta t u) = [] ∧
        ∃ a ∈ (translate c (memOf t) (accessOf acc true) va).alts,
          u.mem = applyUpdate c.ee t.mem a.update)
      (AArch64_MemSingle_set__1 va n acc true false value) t
      (fun _ u => StorePost t (translate c (memOf t) (accessOf acc true) va) c.ee n
        (Sail.BitVec.castWidth value) u) := by
  have nf : (accessOf acc true).fetch = false := by
    rcases store.gpr with g | g <;> unfold accessOf <;> rw [g] <;> rfl
  rcases dataTranslation_cases c (memOf t) _ va nf with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · apply normalOrTakenWith_of_run
    apply pr.storeSingle_run true value scope store memory.lse2 memory.noMTE2 width quantity
    intro selected hmem
    rw [singleton, List.mem_singleton] at hmem
    subst selected
    exact ⟨pa, attrs, ng, gp, outcome,
      ram alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
  · exact .inr (memSingleSet_fault_taken_with_terminal _ t va n acc true false value
      width quantity memory.lse2 memory.noMTE2
      (abort_terminal_cfgV3 (n := n) h scope host store.gpr true faults))

theorem memSplit_store_abortCutV3 {W : Footprint} (_hW : Cycle.Proof.WriteFpOK W) {sX u : State}
    (_ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : Cycle.DataMemoryBacked sX) (h : Cycle.Proof.ExecInvW W
      sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (host : c.regime = .Regime_EL20) (scope : InScope u va acc c) (store : StoreAcc acc) (gpr :
      acc.acctype = .AccessType_GPR)
    (memory : MemPremises u) (width : n = 8 ∨ n = 16) (aligned : isAligned va (n / 2) = true)
    (crosses : ¬ inQuantity16 va n) (little : runVal (BigEndian acc.acctype) u = some false) (v :
      BitVec (n * 8))
    (firstRam : ∀ alt ∈ (translate c (memOf u) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (secondRam : ∀ low t,
      StorePost u (translate c (memOf u) (accessOf acc true) va) c.ee (readHalf n) low t →
      InScope t (BitVec.addInt va (readHalf n)) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc true) (BitVec.addInt va (readHalf n))).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (one : ∀ (x t : State) (lo : BitVec (readHalf n * 8)), Frame u x →
      AArch64_MemSingle_set__1 va (readHalf n) acc true false lo x = .ok () t →
      EventsPrefix x t ∧ NoSveData x t ∧ dataVATraceV2 (eventDelta x t) = [(some va.toNat, readHalf
        n, true)])
    (sep : ReadDescDisjoint u)
    (low : va.toNat + n ≤ 2^55)
    (inj : ReadPAInjOn u (fun q => va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + n))
    {z : State} (ab : (Mem.Call.writeP va n acc true v).run u = .error (.User (.Error_ExceptionTaken
      ())) z) :
    NoSveData u z ∧ ∃ k < n, (k = 0 ∨ k = readHalf n) ∧
      MemFaultCutV3 u z [(true, va, n)] k (byteWrites va v k) := by

  let stop := fun z => NoSveData u z ∧ ∃ k < n, (k = 0 ∨ k = readHalf n) ∧
    MemFaultCutV3 u z [(true, va, n)] k (byteWrites va v k)
  have halfWidth : readHalf n = 1 ∨ readHalf n = 2 ∨ readHalf n = 4 ∨ readHalf n = 8 ∨
      readHalf n = 16 := by rcases width with rfl | rfl <;> decide
  have lt : readHalf n < n := by rcases width with rfl | rfl <;> decide
  have al : isAligned va (readHalf n) = true := by rwa [IsaWitness.Std.Mem.Store.readHalf_eq]
  have q1 := sp.inQuantity16_of_aligned halfWidth al
  have q2 := IsaWitness.Std.Mem.Store.readSecond_quantity (va := va) width aligned
  have nf : (accessOf acc true).fetch = false := by unfold accessOf; rw [gpr]; rfl
  have result := set2_alignedPairCross_with_terminal (terminal := stop)
    scope store memory gpr v width aligned crosses little
    (fun t => ExecInvW W sX t ∧ NoSveData u t ∧ progress u va true v (readHalf n) t ∧
      ∃ lo, StorePost u (translate c (memOf u) (accessOf acc true) va) c.ee (readHalf n) lo t)
    ?_ ?_
  case refine_1 =>
    intro lo t frame vals
    have here := IsaWitness.Std.Translate.Proof.inScope_same_regs_mem scope frame.1 frame.2.1
    have sameMem : memOf t = memOf u := by unfold memOf; rw [frame.2.1]
    have hT := execInvW_same frame.1 frame.2.1 frame.2.2.2.2.2.2 h
    rcases half_run hT here store host lo (simdHalf_memPremises scope memory frame.1)
        halfWidth q1 (by rw [sameMem]; exact firstRam) with
        ⟨⟨⟩, after, completed, post⟩ | ⟨after, bad, cfg, p, tr, a, ha, mem⟩
    · obtain ⟨p, ns, trace⟩ := one t after lo frame completed
      rw [sameMem] at post
      have ready := IsaWitness.Std.Mem.Store.StorePost.before frame post
      have pair : PairPost u (translate c (memOf u) (accessOf acc true) va)
          c.ee (readHalf n) (Sail.BitVec.castWidth lo) after := by
        obtain ⟨b, hb, pa, atts, g, gp, ok, r, m, _, _, rest⟩ := ready
        exact ⟨b, hb, pa, atts, g, gp, ok, r, m, rest⟩
      have bytes : ∀ j < readHalf n,
          (Sail.BitVec.castWidth (m := 8 * readHalf n) lo).extractLsb' (8*j) 8 =
          v.extractLsb' (8*j) 8 := by
        intro j hj
        rw [IsaWitness.Std.Mem.Store.extractLsb'_castWidth (Nat.mul_comm _ _), vals j hj]
      obtain ⟨hu, clean, pre⟩ := Halves.low_progress hB h scope.cfg store halfWidth
        (beq_iff_eq.mp al) lt sep low inj bytes pair frame p ns trace
      obtain ⟨_, _, _, _, _, _, _, r, _⟩ := pair
      exact .inl ⟨(), after, completed, r, hu, clean, pre, _, ready⟩
    · have base := carry (start u va true v) frame.2.1 frame.2.2.2.2.2.2 frame.2.2.1
      obtain ⟨clean, cut⟩ := Halves.abort base frame.1
        (by simp [NoSveData, eventDelta, frame.2.2.1]) (by omega) sep low here.cfg
        nf cfg p tr ha mem
      exact .inr ⟨after, bad, clean, 0, by omega, .inl rfl, cut⟩
  case refine_2 =>
    intro high t regs stable
    obtain ⟨hT, ns, pre, lo, post⟩ := stable
    obtain ⟨here, ram⟩ := secondRam lo t post
    rcases half_run hT here store host high (simdHalf_memPremises scope memory regs)
        halfWidth q2 ram with
        ⟨out, after, ok, post2⟩ | ⟨after, bad, cfg, p, tr, a, ha, mem⟩
    · obtain ⟨_, _, _, _, _, _, _, r, _⟩ := post2
      exact .inl ⟨out, after, ok, r.trans regs⟩
    obtain ⟨clean, cut⟩ := Halves.abort pre regs ns lt sep low here.cfg nf cfg p tr ha mem
    exact .inr ⟨after, bad, clean, _, lt, .inr rfl, cut⟩
  change Mem_set__1 va n acc true v u = _ at ab
  unfold Mem_set__1 at ab
  have eq : Sail.BitVec.castWidth (m := n * 8) v = v := by simp
  rw [eq] at ab
  rcases result with ⟨_, _, ok, _⟩ | ⟨_, err, final⟩
  · rw [ab] at ok; cases ok
  rw [ab] at err
  cases err
  exact final
end CertiFFI.Card.Execution.Std.Leak
