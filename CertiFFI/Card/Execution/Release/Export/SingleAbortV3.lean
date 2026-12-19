/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.Internal.PairTerminal
public import CertiFFI.Card.Execution.Release.Export.FaultQuantity
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.TypedAbortCut
public import IsaWitness.ModelIface.Step.Export.UserMonitorWalk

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


theorem single_quantity_readV3 {W : Footprint} {sX : State} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (dataAcc : DataLoadAcc acc)
    (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (quantity : inQuantity16 va n) (memory : MemPremises s)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : ReadDescDisjoint s)
    {z : State} (ab : Mem_read__2 va n acc false false s = .error (.User (.Error_ExceptionTaken ()))
      z) :
    EventsPrefix s z ∧ dataVATraceV3 (eventDelta s z) = [] ∧
      ∀ q b, el0ReadByte? z q = some b → el0ReadByte? s q = some b := by
  have data : (accessOf acc (IsAligned__1 va n)).fetch = false := by
    unfold accessOf
    rcases dataAcc.data with kind | kind <;> rw [kind] <;> rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc (IsAligned__1 va n)) va data with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have readyChunks : ∀ selected ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n))
    va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((applyUpdate c.ee s.mem selected.update).get? (pa + i)).isSome := by
      intro selected hmem
      rw [singleton, List.mem_singleton] at hmem
      subst selected
      have covered := backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp
        outcome
      exact ⟨pa, attrs, ng, gp, outcome, covered.1, covered.2.1, covered.2.2⟩
    obtain ⟨value, final, completed, post⟩ :=
      memRead2_quantitySingle_run false scope dataAcc memory width quantity noHalves little
        (by intro ordered; rw [notOrdered] at ordered; cases ordered) readyChunks
    rw [ab] at completed
    cases completed
  · obtain ⟨t, bad, frame⟩ :=
      read_quantity_frameV3 inv scope host dataAcc memory noHalves width quantity notOrdered sep
        faults
    rw [ab] at bad
    cases bad
    exact frame

theorem single_quantity_writeV3 {W : Footprint} {sX : State} {s : State} {va : BitVec 64} {n : Nat}
  {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (store : StoreAcc acc) (memory : MemPremises s)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) (value :
      BitVec (n * 8))
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : ReadDescDisjoint s)
    {z : State} (ab : Mem_set__2 va n acc false false value s = .error (.User (.Error_ExceptionTaken
      ())) z) :
    EventsPrefix s z ∧ dataVATraceV3 (eventDelta s z) = [] ∧
      ∀ q b, el0ReadByte? z q = some b → el0ReadByte? s q = some b := by
  have data : (accessOf acc (IsAligned__1 va n)).fetch = false := by
    unfold accessOf
    rcases store.gpr with kind | kind <;> rw [kind] <;> rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc (IsAligned__1 va n)) va data with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have chunks : ∀ selected ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
      intro selected hmem
      rw [singleton, List.mem_singleton] at hmem
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome,
        ram alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    cases aligned : isAligned va n
    · have modelAligned := isAligned1_false va n width aligned
      obtain ⟨_, final, completed, post⟩ := memSet2_unalignedQ_run false value scope store memory
        width aligned quantity
        little (by simpa only [modelAligned] using chunks) noHalves
      rw [ab] at completed
      cases completed
    · have modelAligned : IsAligned__1 va n = true :=
        isAligned1_of va n (by omega) (by unfold isAligned at aligned; simpa using aligned)
      obtain ⟨_, final, completed, post⟩ := memSet2_alignedTransfer_run false false value scope
        store.gpr
        store.plain.2.1 memory width aligned quantity (by simp)
        little (by simpa only [modelAligned] using chunks) noHalves
      rw [ab] at completed
      cases completed
  · obtain ⟨t, bad, frame⟩ :=
      store_quantity_frameV3 inv scope host store memory noHalves width quantity little value sep
        faults
    rw [ab] at bad
    cases bad
    exact frame


omit asf sl sp db [IsaWitness.ModelIface.Step.StepFacts] in
theorem strict_zero {s t : State} {va : BitVec 64} {n : Nat} {w : Bool}
    (hn : 0 < n) (h : EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
      ∀ q b, el0ReadByte? t q = some b → el0ReadByte? s q = some b) :
    NoSveData s t ∧ MemFaultCutV3 s t [(w, va, n)] 0 [] ∧ 0 < (accBytes [(w, va, n)]).length := by
  obtain ⟨base, cut, _⟩ := zero_abortCutV3 (va := va) (w := w) hn h.1 h.2.1
    (fun q _ => h.2.2 q)
  have len := dataVATraceV3_length (eventDelta s t)
  rw [h.2.1, List.length_nil] at len
  have empty := List.length_eq_zero_iff.mp (show (dataVATraceV2 (eventDelta s t)).length = 0 by
    omega)
  exact ⟨noSveData_of_traceEq (h.2.1.trans empty.symm), cut, base.2⟩

theorem memSingle_store_abortCutV3 {W : Footprint} {sX : State} {s : State} {va : BitVec 64} {n :
  Nat}
    {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (store : StoreAcc acc) (memory : MemPremises s)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) (value :
      BitVec (n * 8))
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : ReadDescDisjoint s)
    {z : State} (ab : Mem_set__2 va n acc false false value s = .error (.User (.Error_ExceptionTaken
      ())) z) :
    NoSveData s z ∧ MemFaultCutV3 s z [(true, va, n)] 0 [] ∧ 0 < (accBytes [(true, va, n)]).length
      := by
  exact strict_zero (by omega) (single_quantity_writeV3 scope store memory noHalves value width
    quantity little ram inv host sep ab)

theorem memSingle_load_abortCutV3 {W : Footprint} {sX : State} {s : State} {va : BitVec 64} {n :
  Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (dataAcc : DataLoadAcc acc)
    (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (quantity : inQuantity16 va n) (memory : MemPremises s)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : ReadDescDisjoint s)
    {z : State} (ab : Mem_read__2 va n acc false false s = .error (.User (.Error_ExceptionTaken ()))
      z) :
    NoSveData s z ∧ MemFaultCutV3 s z [(false, va, n)] 0 [] ∧ 0 < (accBytes [(false, va, n)]).length
      := by
  exact strict_zero (by omega) (single_quantity_readV3 scope noHalves width dataAcc notOrdered
    quantity memory little backed inv host sep ab)


theorem single_abortCutsV3 {W : Footprint} {sX s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (memory : MemPremises s)
    (whole : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (little : runVal (BigEndian acc.acctype) s = some false)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : ReadDescDisjoint s) :
    (∀ (v : BitVec (n * 8)) (z : State), StoreAcc acc →
      (∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) →
      Mem_set__2 va n acc false false v s = .error (.User (.Error_ExceptionTaken ())) z →
      NoSveData s z ∧ MemFaultCutV3 s z [(true, va, n)] 0 [] ∧
        0 < (accBytes [(true, va, n)]).length) ∧
    (∀ z, DataLoadAcc acc → (acc.acqsc || acc.acqpc || acc.relsc) = false →
      (∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome) →
      Mem_read__2 va n acc false false s = .error (.User (.Error_ExceptionTaken ())) z →
      NoSveData s z ∧ MemFaultCutV3 s z [(false, va, n)] 0 [] ∧
        0 < (accBytes [(false, va, n)]).length) :=
  ⟨fun v _ st ram => memSingle_store_abortCutV3 scope st memory whole v width quantity little
    ram inv host sep,
   fun _ load unordered backed => memSingle_load_abortCutV3 scope whole width load unordered
    quantity memory little backed inv host sep⟩

variable {H : Handler} {s f g t : State}
theorem CutCoupled.single_store_abort {va : BitVec 64} {n : Nat} {a : AccessDescriptor} {w : BitVec
  (n * 8)}
    {op : State → Call Unit} {cont : Unit → Prog} {W : Footprint} {sX : State} {c : Cfg}
    (hs : op s = .mem (.writePO va n a false false w)) (hf : op f = .mem (.writePO va n a false
      false w))
    (flat : H (op f) f = .ok () g)
    (scope : InScope s va a c) (store : StoreAcc a) (memory : MemPremises s)
    (noHalves : (a.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (little : runVal (BigEndian a.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf a (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : ReadDescDisjoint s)
    (ab : Mem_set__2 va n a false false w s = .error (.User (.Error_ExceptionTaken ())) t) :
    CutCoupled H plainAccsR plainWritesR (.call op cont) s f := by
  have cut := memSingle_store_abortCutV3 scope store memory noHalves w width quantity little ram inv
    host sep ab
  refine CutCoupled.store_abort (i := 0) (.inr (.inr ⟨false, false, hf⟩)) flat (by rw [hs]; exact
    ab) ?_
    (Nat.zero_le _)
  rw [byteWrites_zero]; exact ⟨cut.2.1.1, cut.2.2⟩

theorem CutCoupled.single_load_abort {va : BitVec 64} {n : Nat} {a : AccessDescriptor}
    {op : State → Call (BitVec (n * 8))} {cont : BitVec (n * 8) → Prog} {Wf : WriteFnR} {v : BitVec
      (n * 8)}
    {W : Footprint} {sX : State} {c : Cfg}
    (hs : op s = .mem (.read va n a)) (hf : op f = .mem (.read va n a))
    (flat : H (op f) f = .ok v g)
    (scope : InScope s va a c)
    (noHalves : (a.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (dataAcc : DataLoadAcc a)
    (notOrdered : (a.acqsc || a.acqpc || a.relsc) = false)
    (quantity : inQuantity16 va n) (memory : MemPremises s)
    (little : runVal (BigEndian a.acctype) s = some false)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf a (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : ReadDescDisjoint s)
    (ab : Mem_read__2 va n a false false s = .error (.User (.Error_ExceptionTaken ())) t) :
    CutCoupled H plainAccsR Wf (.call op cont) s f := by
  have cut := memSingle_load_abortCutV3 scope noHalves width dataAcc notOrdered quantity memory
    little backed inv
    host sep ab
  refine CutCoupled.call_abort (t := t) (i := 0) (wr := []) flat ?_ ?_ (List.nil_prefix)
  · rw [hs]; exact mem_read_error width ab
  · rw [hf]; exact ⟨cut.2.1.1, cut.2.2⟩

theorem pair_quantity_writeV3 {W : Footprint} {sX : State} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (store : StoreAcc acc)
    (gpr : acc.acctype = .AccessType_GPR) (memory : MemPremises s) (value : BitVec (n * 8))
    (width : n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : ReadDescDisjoint s)
    {z : State} (ab : Mem_set__2 va n acc true false value s = .error (.User (.Error_ExceptionTaken
      ())) z) :
    EventsPrefix s z ∧ dataVATraceV3 (eventDelta s z) = [] ∧
      ∀ q b, el0ReadByte? z q = some b → el0ReadByte? s q = some b := by
  have size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by omega
  have notFetch : (accessOf acc (isAligned va (n / 2))).fetch = false := by
    unfold accessOf; rw [gpr]; rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc (isAligned va (n / 2))) va notFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
      rw [gpr]; rfl
    have chunks : ∀ selected ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2)))
      va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
      intro selected hmem
      rw [singleton, List.mem_singleton] at hmem
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome,
        ram alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    cases aligned : isAligned va (n / 2)
    · obtain ⟨_, final, completed, post⟩ :=
        memSet2_unalignedPairQ_run false value scope store memory
        width aligned quantity little (by simpa only [aligned] using chunks) noHalves
      rw [ab] at completed
      cases completed
    · have natural : va.toNat % (n / 2) = 0 := by
        unfold isAligned at aligned; simpa using aligned
      obtain ⟨_, final, completed, post⟩ :=
        memSet2_pairQ_run false value scope store memory
        width natural quantity little (by simpa only [aligned] using chunks) noHalves
      rw [ab] at completed
      cases completed
  · let stop := fun t =>
       (∀ q, cfgAt t q = cfgAt s q) ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
      ∃ a ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts, t.mem =
        applyUpdate c.ee s.mem a.update
    have ht := abort_terminal_cfgV3 (n := n) inv scope host store.gpr (isAligned va (n / 2)) faults
    obtain ⟨t, bad, cfg, pref, tr, a, ha, mem⟩ := memSet2_data_quantity_fault_taken_with_terminal
      (terminal := stop) scope store memory (by rw [gpr]; rfl) value true size quantity little
      (by simpa only [ite_true, pairAlign width] using ht)
    rw [ab] at bad
    cases bad
    exact ⟨pref, tr, fun q _ seen => single_frame scope.cfg notFetch sep ha mem (cfg q) seen⟩

theorem CutCoupled.pair_store_abort {va : BitVec 64} {n : Nat} {a : AccessDescriptor} {w : BitVec (n
  * 8)}
    {op : State → Call Unit} {cont : Unit → Prog} {W : Footprint} {sX : State} {c : Cfg}
    (hs : op s = .mem (.writePO va n a true false w)) (hf : op f = .mem (.writePO va n a true false
      w))
    (flat : H (op f) f = .ok () g)
    (scope : InScope s va a c) (store : StoreAcc a) (gpr : a.acctype = .AccessType_GPR) (memory :
      MemPremises s)
    (width : n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (little : runVal (BigEndian a.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf a (isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : ReadDescDisjoint s)
    (ab : Mem_set__2 va n a true false w s = .error (.User (.Error_ExceptionTaken ())) t) :
    CutCoupled H plainAccsR plainWritesR (.call op cont) s f := by
  have result := pair_quantity_writeV3 scope store gpr memory w width quantity little ram inv host
    sep ab
  have cut := strict_zero (va := va) (w := true) (n := n) (by omega) result
  exact CutCoupled.single_store_abortV3 (.inr (.inr ⟨true, false, hf⟩)) flat
    (by rw [hs]; exact ab) ⟨cut.2.1.1, cut.2.2⟩

theorem CutCoupled.store_aborts {va : BitVec 64} {n : Nat} {a : AccessDescriptor}
    {w : BitVec (n * 8)} {op : State → Call Unit} {cont : Unit → Prog}
    {W : Footprint} {sX : State} {c : Cfg} (pair : Bool)
    (hs : op s = .mem (.writePO va n a pair false w))
    (hf : op f = .mem (.writePO va n a pair false w)) (flat : H (op f) f = .ok () g)
    (scope : InScope s va a c) (store : StoreAcc a) (memory : MemPremises s)
    (single : pair = false →
      (a.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16))
    (paired : pair = true → a.acctype = .AccessType_GPR ∧ (n = 8 ∨ n = 16))
    (quantity : inQuantity16 va n) (little : runVal (BigEndian a.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s)
      (accessOf a (if pair then isAligned va (n / 2) else IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : ReadDescDisjoint s)
    (ab : Mem_set__2 va n a pair false w s = .error (.User (.Error_ExceptionTaken ())) t) :
    CutCoupled H plainAccsR plainWritesR (.call op cont) s f := by
  cases pair
  · exact single_store_abort hs hf flat scope store memory (single rfl).1 (single rfl).2
      quantity little ram inv host sep ab
  · exact pair_store_abort hs hf flat scope store (paired rfl).1 memory (paired rfl).2
      quantity little ram inv host sep ab

end CertiFFI.Card.Execution.Std.Leak
