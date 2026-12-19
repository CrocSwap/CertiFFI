/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.MappedAtomicWalk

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
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start config memory)
open IsaWitness.Std.Leak.V3Scope
set_option maxRecDepth 30000

variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]


theorem mapped_compare (cmp : BitVec 8) :
    ∃ t, (Mem.Call.atomic 0#64 cmp 2#8 mappedCas).run start = .ok 0#8 t ∧
      t.regs = start.regs ∧
      t.mem = (if cmp = 0 then storeBytes (n := 1) start.mem 0x20000 2#8 else start.mem) ∧
      EventsPrefix start t ∧
      dataVATraceV3 (eventDelta start t) =
        (some 0,1,false) :: (if cmp = 0 then [(some 0,1,true)] else []) ∧
      dataVATraceV3 (eventDelta start t) = dataVATraceV2 (eventDelta start t) := by
  obtain ⟨v,t,hr,post,path⟩ := Atomic.memAtomic_path (n := 1) cmp 2#8 mappedCasScope rfl rfl
    memory.noMTE2 (by decide +kernel) (by decide +kernel) (.inl rfl) (by decide) mapped_chunks
  obtain ⟨alt,ha,pa,a,g,p,ok,vals,hm,regs,_⟩ := post
  obtain ⟨⟨_,_,_,ho⟩,hu⟩ := mappedCasLeaf ha
  rw [ho] at ok
  cases ok
  have h := vals 0 (by decide)
  rw [hu, applyUpdate, IsaWitness.ModelIface.Step.Leak.L3A.Mapped.start_get] at h
  have zero : IsaWitness.ModelIface.Step.Leak.L3A.Mapped.lookup (0x20000 + 0) = some 0 :=
    by decide +kernel
  rw [zero] at h
  have hv : v = 0#8 := by simpa using (Option.some.inj h).symm
  subst v
  have ax : Access 0#64 1 mappedCas true :=
    ⟨mappedCasScope.el0, ⟨.inl rfl,mappedCasScope.nonsecure,mappedCasScope.plain⟩,rfl,
      .inl rfl,by decide⟩
  obtain ⟨pref,t3,t2,_⟩ := atomic_events_local mapped_atomic_walk ax path
  refine ⟨t,hr,regs,?_,pref,?_,t3.trans t2.symm⟩
  · rw [hu] at hm
    simpa [Atomic.result,mappedCas,applyUpdate,bne_iff_ne,ite_not] using hm
  · simpa [IsaWitness.Std.Leak.TypedMem.atomicCmpFail,mappedCas,bne_iff_ne,ite_not] using t3

theorem cas_fail_satV3 :
    ∃ (s t : State) (acc : AccessDescriptor) (old : BitVec 8),
      acc.modop = .MemAtomicOp_CAS ∧ 1#8 ≠ old ∧
      (Mem.Call.atomic 0#64 1#8 2#8 acc).run s = .ok old t ∧
      MemFaultCutV3 s t [(false, 0#64, 1)] (accBytes [(false, 0#64, 1)]).length [] ∧
      dataVATraceV3 (eventDelta s t) = [(some 0, 1, false)] := by
  obtain ⟨t,run,regs,mem,pref,t3,eq⟩ := mapped_compare 1
  change t.mem = start.mem at mem
  change dataVATraceV3 (eventDelta start t) = [(some 0,1,false)] at t3
  refine ⟨start,t,mappedCas,0,rfl,by decide,run,?_,t3⟩
  refine (atomicFail_cutV3_of_trace (va := 0#64) (n := 1) pref t3 (eq.symm.trans t3) ?_).1
  intro q _ b seen
  have same : memOf t = memOf start := by unfold memOf; rw [mem]
  unfold el0ReadByte? at *
  rw [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
    (hMF := inferInstance) start t q regs, same, mem] at seen
  exact seen

end TypedMem
end CertiFFI.Card.Execution.Std.Leak
