/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.Internal.L3A.TreeBacked
public import CertiFFI.Card.Execution.Release.Export.MappedLayout

@[expose] public noncomputable section
open IsaWitness
open IsaWitness.Std
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint ReadPAInjOn)
open IsaWitness.Release.Instruction.Atomic CertiFFI.Card.Execution.Memory.Atomic IsaWitness.Std.Release
namespace CertiFFI.Card.Execution.Std.Leak
open StoreLoop TypedMem
open IsaWitness.Cycle.Proof.User.Translation (data_backed_at_call)
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TypedMem
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start config memory)
open IsaWitness.Std.Leak.V3Scope
set_option maxRecDepth 30000

variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts (hMF := instForArch)]



open IsaWitness.ModelIface.Arch.L3A.Chain CertiFFI.Card.Execution.Memory.Atomic.MappedLayout
open IsaWitness.Cycle.Proof.User.Translation (okResult_some)
open IsaWitness.ModelIface.Arch.ArchFacts
omit [IsaWitness.ModelIface.Step.StepFacts] in
include hAS in
theorem mapped_frame {t : State} (regs : t.regs = start.regs)
    (mem : t.mem = storeBytes (n := 1) start.mem 0x20000 2#8)
    (q : BitVec 64) (hq : q.toNat < 2^55) (b : BitVec 8) (seen : el0ReadByte? t q = some b) :
    if 0 ≤ q.toNat ∧ q.toNat < 1 then
      (2#8).extractLsb' (8 * (q.toNat - 0)) 8 = b else el0ReadByte? start q = some b := by
  have out (x : Nat) (h : 0x20000 ≠ x) : t.mem[x]? = start.mem[x]? := by
    rw [mem]
    exact Memory.Internal.StorePair.Facts.storeBytes_getElem?_out (hMF := inferInstance)
      (n := 1) _ _ _ _ (by intro i hi; omega)
  unfold el0ReadByte? at *
  rw [Fetch.FetchTransport.Facts.cfgAt_regs_only (hMF := inferInstance) start t q regs] at seen
  cases hc : cfgAt start q with
  | none => simp [hc] at seen
  | some c =>
    have rd := chain_reads (layout q c hc) IsaWitness.Std.Release.readAccess q
    have eq : translate c (memOf t) IsaWitness.Std.Release.readAccess q =
        translate c (memOf start) IsaWitness.Std.Release.readAccess q := by
      apply IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.readSetLocal
        (hMF := inferInstance)
      intro a ha i hi
      obtain ⟨l, hl, _, hu, _⟩ := rd a ha
      unfold tbM at hu
      simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, out (a + i) (by omega)]
    simp only [hc, Option.bind_eq_bind, Option.bind_some, ← show IsaWitness.Std.Release.readAccess =
        {fetch := false, read := true, write := false, aligned := true} from rfl,
      eq] at seen ⊢
    cases hr : okResult (translate c (memOf start) IsaWitness.Std.Release.readAccess q) with
    | none => simp [hr] at seen
    | some r =>
      obtain ⟨pa,u⟩ := r
      obtain ⟨attrs,ng,gp,alts⟩ := okResult_some hr
      let a : Alt := ⟨.ok pa attrs ng gp,u⟩
      have ha : a ∈ (translate c (memOf start) IsaWitness.Std.Release.readAccess q).alts :=
        by rw [alts]; exact List.mem_cons_self
      have hp := offset hq hc ha (show a.outcome = .ok pa attrs ng gp from rfl)
      have away : OutsideLeafWrite u pa := by
        intro w hw i hi
        obtain ⟨_, h, _⟩ := hAS.walkUpdateIsFlags c (memOf start)
          IsaWitness.Std.Release.readAccess q a w ha hw
        obtain ⟨l, hl, _, hu, _⟩ := rd w.addr h
        unfold tbM at hu
        omega
      cases hn : need (!isMMIO pa) with
      | none => simp [hr, hn] at seen
      | some z =>
        simp only [hr, hn, Option.bind_some, Std.ExtHashMap.get?_eq_getElem?,
          applyUpdate_get?_outside _ _ _ _ away] at seen ⊢
        split
        · have hq0 : q.toNat = 0 := by omega
          have val := storeBytes_get_inside (n := 1) start.mem 0x20000 2#8 0 (by decide)
          rw [Std.ExtHashMap.get?_eq_getElem?] at val
          rw [hq0]
          rw [mem, show pa = 0x20000 + 0 by omega, val] at seen
          exact Option.some.inj seen
        · rw [out pa (by omega)] at seen
          exact seen

theorem mapped_success :
    ∃ t, (Mem.Call.atomic 0#64 0#8 2#8 mappedCas).run start = .ok 0#8 t ∧
      MemFaultCutV3 start t [(false, 0#64, 1), (true, 0#64, 1)]
        (accBytes [(false, 0#64, 1), (true, 0#64, 1)]).length (byteWrites 0#64 2#8 1) ∧
      dataVATraceV3 (eventDelta start t) = [(some 0, 1, false), (some 0, 1, true)] := by
  obtain ⟨t,run,regs,mem,pref,t3,eq⟩ := mapped_compare 0
  change t.mem = storeBytes (n := 1) start.mem 0x20000 2#8 at mem
  change dataVATraceV3 (eventDelta start t) = [(some 0,1,false),(some 0,1,true)] at t3
  refine ⟨t,run,?_,t3⟩
  apply atomic_write_done (v := 2#8) (n := 1) (va := 0#64) (by decide) pref
    (runBytesV3_eq_iff_of_traceEq eq).2 _ (mapped_frame regs mem)
  intro b
  simp [runBytesV3,t3,traceBytes,accBytes]

theorem cas_success_satV3 :
    ∃ (s t : State) (acc : AccessDescriptor), acc.modop = .MemAtomicOp_CAS ∧
      (Mem.Call.atomic 0#64 0#8 2#8 acc).run s = .ok 0#8 t ∧
      MemFaultCutV3 s t [(false, 0#64, 1), (true, 0#64, 1)]
        (accBytes [(false, 0#64, 1), (true, 0#64, 1)]).length (byteWrites 0#64 2#8 1) ∧
      dataVATraceV3 (eventDelta s t) = [(some 0, 1, false), (some 0, 1, true)] := by
  obtain ⟨t,h⟩ := mapped_success
  exact ⟨start,t,mappedCas,rfl,h⟩

end TypedMem
end CertiFFI.Card.Execution.Std.Leak
