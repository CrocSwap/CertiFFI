/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.Internal.MemoryStoreTerminal
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Atomic.AtomicVisible
public import CertiFFI.Card.Execution.Release.Export.FaultWalk

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)
open IsaWitness.Release.Instruction.Atomic IsaWitness.Std.Release
namespace CertiFFI.Card.Execution.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable [IsaWitness.ModelIface.Step.StepFacts]
  [asf : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [sl : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
  [sp : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
  [db : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]

omit db in
theorem fault_update_frame {s e t : State} (inv : TakenInv s e) (sep : ReadDescDisjoint s)
    {va : BitVec 64} {c : Cfg} (cfg : cfgAt s va = some c)
    {acc : Access} (data : acc.fetch = false) {a : Alt}
    (ha : a ∈ (translate c (memOf e) acc va).alts)
    (mem : t.mem = applyUpdate c.ee e.mem a.update)
    {q : BitVec 64} (same : cfgAt t q = cfgAt s q) {b : BitVec 8}
    (seen : el0ReadByte? t q = some b) :
    ∃ pa, el0ReadPA? s q = some pa ∧ e.mem.get? pa = some b ∧
      el0ReadByte? s q = s.mem.get? pa := by
  have final : TakenInv s { t with tags := s.tags } := by
    cases hu : a.update with
    | none =>
      rw [hu] at mem
      exact takenInv_congr' mem inv.1.symm inv
    | some u =>
      rw [hu] at mem
      exact takenInv_update_at' inv cfg ha hu inv.1.symm mem
  obtain ⟨pa, addr, value, old⟩ := visible_after_taken final sep same seen
  refine ⟨pa, addr, ?_, old⟩
  have away : OutsideLeafWrite a.update pa := by
    intro u hu i hi
    obtain ⟨_, rd, _⟩ := asf.walkUpdateIsFlags c (memOf e) acc va a u ha hu
    rw [(takenInv_translate' inv cfg acc).1, sl.reads_acc_irrel c (memOf s) acc readAccess va data]
      at rd
    exact Ne.symm (sep q va c pa cfg addr u.addr rd i hi)
  rw [mem] at value
  exact (asf.applyUpdate_get?_outside c.ee e.mem a.update pa away).symm.trans value

omit db in
theorem single_frame {s t : State} {va : BitVec 64} {c : Cfg}
    (cfg : cfgAt s va = some c) {acc : Access} (data : acc.fetch = false)
    (sep : ReadDescDisjoint s) {alt : Alt}
    (ha : alt ∈ (translate c (memOf s) acc va).alts)
    (mem : t.mem = applyUpdate c.ee s.mem alt.update)
    {q : BitVec 64} (same : cfgAt t q = cfgAt s q) {b : BitVec 8}
    (seen : el0ReadByte? t q = some b) : el0ReadByte? s q = some b := by
  have base : TakenInv s s :=
    ⟨rfl, fun _ h => (h rfl).elim, fun _ _ _ _ _ _ =>
      ⟨fun _ _ _ => rfl, id, fun _ => rfl, .inr rfl⟩, fun _ h => h⟩
  obtain ⟨_, _, val, eq⟩ := fault_update_frame base sep cfg data ha mem same seen
  exact eq.trans val

variable {W : Footprint} {sX s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c :
  Cfg}

theorem store_quantity_frameV3
    (inv : ExecInvW W sX s) (scope : InScope s va acc c) (host : c.regime = .Regime_EL20)
    (store : StoreAcc acc) (memory : MemPremises s)
    (whole : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false) (v : BitVec (n * 8))
    (sep : ReadDescDisjoint s)
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∃ k l, alt.outcome = .fault k l) :
    ∃ t, Mem_set__2 va n acc false false v s = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
      ∀ q b, el0ReadByte? t q = some b → el0ReadByte? s q = some b := by
  have ht := abort_terminal_cfgV3 (n := n) inv scope host store.gpr (IsAligned__1 va n) faults
  have res := memSet2_data_quantity_fault_taken_with_terminal (terminal := fun t =>
    (∀ q, cfgAt t q = cfgAt s q) ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
    ∃ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts, t.mem = applyUpdate
      c.ee s.mem alt.update)
    scope store memory whole v false width quantity little
    ht
  obtain ⟨t, ab, cfg, pref, trace, a, ha, mem⟩ := res
  refine ⟨t, ab, pref, trace, ?_⟩
  intro q b seen
  have data : (accessOf acc (IsAligned__1 va n)).fetch = false := by
    rcases store.gpr with e | e <;> unfold accessOf <;> rw [e] <;> rfl
  exact single_frame scope.cfg data sep ha mem (cfg q) seen

/-- A single-quantity plain load aborts before its first data byte. -/
theorem read_quantity_frameV3
    (inv : ExecInvW W sX s) (scope : InScope s va acc c) (host : c.regime = .Regime_EL20)
    (load : DataLoadAcc acc) (memory : MemPremises s)
    (whole : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (sep : ReadDescDisjoint s)
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∃ k l, alt.outcome = .fault k l) :
    ∃ t, Mem_read__2 va n acc false false s = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
      ∀ q b, el0ReadByte? t q = some b → el0ReadByte? s q = some b := by
  have ht := abort_terminal_cfgV3 (n := n) inv scope host load.data (IsAligned__1 va n) faults
  have res := memRead2_data_quantity_fault_taken_with_terminal (terminal := fun t =>
    (∀ q, cfgAt t q = cfgAt s q) ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
    ∃ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts, t.mem = applyUpdate
      c.ee s.mem alt.update)
    memory width whole false (readAlignmentGuard_of_unordered scope load memory unordered) quantity
      ht
  obtain ⟨t, ab, cfg, pref, trace, a, ha, mem⟩ := res
  refine ⟨t, ab, pref, trace, ?_⟩
  intro q b seen
  have data : (accessOf acc (IsAligned__1 va n)).fetch = false := by
    rcases load.data with e | e <;> unfold accessOf <;> rw [e] <;> rfl
  exact single_frame scope.cfg data sep ha mem (cfg q) seen
end CertiFFI.Card.Execution.Std.Leak
