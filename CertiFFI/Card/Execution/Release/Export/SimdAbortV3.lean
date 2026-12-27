/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StorePair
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

omit [IsaWitness.ModelIface.Step.S3DataAbort.Facts] ft
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [IsaWitness.ModelIface.Step.S3WriteP.Facts] in
private theorem simd_write_laneV3 {W : Footprint} {sX s : State}
    (h : Cycle.Proof.ExecInvW W sX s) {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} (host : c.regime = .Regime_EL20) (scope : InScope s va acc c) (store : StoreAcc acc)
      (memory : MemPremises s)
    (simd : acc.acctype = .AccessType_ASIMD) (aligned pair : Bool) (value : BitVec 64)
    (pairAligned : pair = true → aligned = true) (quantity : inQuantity16 va 8)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56) :
    NormalOrTakenWith (fun u => (∀ q, cfgAt u q = cfgAt s q) ∧ EventsPrefix s u ∧ dataVATraceV3
      (eventDelta s u) = [] ∧
        ∃ a ∈ (translate c (memOf s) (accessOf acc aligned) va).alts, u.mem = applyUpdate c.ee s.mem
          a.update) (AArch64_MemSingle_set__1 va 8 acc aligned pair value) s
      (fun _ t => PairPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee 8 value t) := by
  have noFetch : (accessOf acc aligned).fetch = false := by unfold accessOf; rw [simd]; rfl
  have width : (8 : Nat) = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16 := by decide
  rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va noFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have good : ∀ selected ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 := by
      intro selected hmem
      rw [singleton, List.mem_singleton] at hmem
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome,
        ram alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    cases pair
    · refine normalOrTakenWith_of_run ((pr.storeSingle_run (n := 8) aligned value scope store
      memory.lse2
        memory.noMTE2 width quantity good).mono ?_)
      intro _ t post
      obtain ⟨selected, hmem, p, a, ng, gp, ran, regs, mem, _, _, other⟩ := post
      exact ⟨selected, hmem, p, a, ng, gp, ran, regs, mem, other⟩
    · have h : aligned = true := pairAligned rfl
      subst aligned
      exact normalOrTakenWith_of_run (sp.storePair_run (n := 8) value scope store memory.lse2
        memory.noMTE2
        (.inl rfl) quantity good)
  · exact Or.inr (memSingleSet_fault_taken_with_terminal (fun u => (∀ q, cfgAt u q = cfgAt s q) ∧
    EventsPrefix s u ∧ dataVATraceV3 (eventDelta s u) = [] ∧
        ∃ a ∈ (translate c (memOf s) (accessOf acc aligned) va).alts, u.mem = applyUpdate c.ee s.mem
          a.update) s va 8 acc aligned pair
      value width quantity memory.lse2 memory.noMTE2
      (abort_terminal_cfgV3 (n := 8) h scope host store.gpr aligned faults))
theorem memSimd_store_abortCutV3 {W : Footprint} {sX s : State}
    (hB : Cycle.DataMemoryBacked sX) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (host : c.regime = .Regime_EL20) (scope : InScope s va acc c) (store : StoreAcc acc) (memory :
      MemPremises s)
    (pair : Bool) (eightAligned : va.toNat % 8 = 0) (simd : acc.acctype = .AccessType_ASIMD)
    (little : runVal (BigEndian acc.acctype) s = some false) (value : BitVec 128)
    (firstRam : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then 8 else
      16))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56)
    (secondRam : ∀ low t,
      PairPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then 8 else 16)))
        va) c.ee 8 low t →
      InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc (IsAligned__1 va (if pair then 8 else 16)))
          (BitVec.addInt va 8)).alts, ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56)
    (one : ∀ (x t : State) (lo : BitVec 64), Frame s x →
      AArch64_MemSingle_set__1 va 8 acc (IsAligned__1 va (if pair then 8 else 16)) pair lo x = .ok
        () t →
      EventsPrefix x t ∧ NoSveData x t ∧ dataVATraceV2 (eventDelta x t) = [(some va.toNat, 8,
        true)])
    (sep : ReadDescDisjoint s) (low : va.toNat + 16 ≤ 2^55)
    (inj : ReadPAInjOn s (fun q => va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + 16))
    {z : State} (ab : Mem_set__2 va 16 acc pair false value s = .error (.User (.Error_ExceptionTaken
      ())) z) :
    NoSveData s z ∧ ∃ k < 16, (k = 0 ∨ k = 8) ∧
      MemFaultCutV3 s z [(true, va, 16)] k (byteWrites va value k) := by
  let stop := fun u => NoSveData s u ∧ ∃ k < 16, (k = 0 ∨ k = 8) ∧
    MemFaultCutV3 s u [(true, va, 16)] k (byteWrites va value k)
  let aligned := IsAligned__1 va (if pair then 8 else 16)
  have pairAligned : pair = true → aligned = true := by
    intro hp
    subst pair
    exact IsaWitness.Std.Mem.Store.isAligned1_of va 8 (by decide) eightAligned
  obtain ⟨firstQuantity, secondQuantity⟩ := simdHalf_quantities eightAligned
  have noFetch : (accessOf acc aligned).fetch = false := by unfold accessOf; rw [simd]; rfl
  have width8 : (8 : Nat) = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16 := by decide

  have result := set2_simdHalves_normal_or_taken_with_terminal (terminal := stop)
    scope store memory pair eightAligned simd little value
    (fun t => ExecInvW W sX t ∧ NoSveData s t ∧ progress s va true (n := 16) value 8 t ∧
      ∃ lo : BitVec 64,
        PairPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee 8 lo t) ?_ ?_
  case refine_1 =>
    intro lo t frame vals
    have here := IsaWitness.Std.Translate.Proof.inScope_same_regs_mem scope frame.1 frame.2.1
    have sameMem : memOf t = memOf s := by unfold memOf; rw [frame.2.1]
    have hT := execInvW_same frame.1 frame.2.1 frame.2.2.2.2.2.2 h
    rcases simd_write_laneV3 hT host here store (simdHalf_memPremises scope memory frame.1)
        simd aligned pair lo pairAligned firstQuantity (by rw [sameMem]; exact firstRam) with
        ⟨⟨⟩, u, completed, post⟩ | ⟨u, bad, cfg, p, tr, a, ha, mem⟩
    · obtain ⟨p, ns, trace⟩ := one t u lo frame completed
      rw [sameMem] at post
      have ready := PairPost.before frame post
      obtain ⟨hu, clean, pre⟩ := Halves.low_progress (n := 16) (v := value)
        hB h scope.cfg store width8 eightAligned (by decide) sep low inj vals ready frame p ns trace
      have reg : u.regs = s.regs := by obtain ⟨_, _, _, _, _, _, _, r, _⟩ := ready; exact r
      exact .inl ⟨(), u, completed, reg, hu, clean, pre, lo, ready⟩
    · have base := carry (start s va true (n := 16) value)
        frame.2.1 frame.2.2.2.2.2.2 frame.2.2.1
      obtain ⟨clean, cut⟩ := Halves.abort base frame.1
        (by simp [NoSveData, eventDelta, frame.2.2.1]) (by decide) sep low here.cfg
        noFetch cfg p tr ha mem
      exact .inr ⟨u, bad, clean, 0, by decide, .inl rfl, cut⟩
  case refine_2 =>
    intro high t regs stable
    obtain ⟨hT, ns, pre, lo, post⟩ := stable
    obtain ⟨here, ram⟩ := secondRam lo t post
    rcases simd_write_laneV3 hT host here store (simdHalf_memPremises scope memory regs)
        simd aligned pair high pairAligned secondQuantity ram with
        ⟨v, u, ok, post2⟩ | ⟨u, bad, cfg, p, tr, a, ha, mem⟩
    · obtain ⟨_, _, _, _, _, _, _, r, _⟩ := post2
      exact .inl ⟨v, u, ok, r.trans regs⟩
    obtain ⟨clean, cut⟩ := Halves.abort pre regs ns (by decide) sep low here.cfg
      noFetch cfg p tr ha mem
    exact .inr ⟨u, bad, clean, 8, by decide, .inr rfl, cut⟩
  rcases result with ⟨_, _, ok, _⟩ | ⟨_, err, final⟩
  · rw [ab] at ok; cases ok
  rw [ab] at err
  cases err
  exact final
end CertiFFI.Card.Execution.Std.Leak
