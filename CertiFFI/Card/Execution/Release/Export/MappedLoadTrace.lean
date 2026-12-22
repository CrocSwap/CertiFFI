/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.ReadSingleTrace
public import CertiFFI.Card.Execution.Release.Export.MappedLoadWalk
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Leak CertiFFI.Card.Execution.Std.Leak IsaWitness.Std.Leak.TypedMem CertiFFI.Card.Execution.Std.Leak.TypedMem IsaWitness.Std.Leak.V3Scope
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
namespace CertiFFI.Card.Execution.Release.Export.MappedLoad
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

theorem load_trace :
    ∃ v t, (Mem.Call.read 0#64 8 loadAcc).run start = .ok v t ∧
      t.regs = start.regs ∧ t.mem = start.mem ∧
      (∀ i < 8, start.mem.get? (0x20000 + i) = some (v.extractLsb' (8 * i) 8)) ∧
      EventsPrefix start t ∧ dataVATraceV3 (eventDelta start t) = [(some 0,8,false)] ∧
      dataVATraceV2 (eventDelta start t) = [(some 0,8,false)] := by
  have data : DataLoadAcc loadAcc := ⟨.inl rfl,rfl,rfl,rfl,rfl,rfl⟩
  have chunks : ∀ alt ∈ (translate config (memOf start) (accessOf loadAcc true) 0#64).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < 8, isMMIO (pa + i) = false) ∧
        pa + 8 ≤ 2 ^ 56 ∧ ∀ i < 8, ((applyUpdate config.ee start.mem alt.update).get?
          (pa + i)).isSome := by
    intro alt ha
    obtain ⟨⟨a,g,p,ok⟩, hu⟩ := load_leaf ha
    refine ⟨_, _, _, _, ok, by decide +kernel, by decide, ?_⟩
    intro i hi
    rw [hu, applyUpdate, start_get]
    have backed : ∀ j : Fin 8, (lookup (0x20000 + j.val)).isSome := by decide +kernel
    exact backed ⟨i,hi⟩
  obtain ⟨v,t,run,q,u,w,fr,single,events⟩ :=
    IsaWitness.ModelIface.Step.Export.UserLoadSteps.alignedRead loadScope data memory rfl chunks
  obtain ⟨v',t',run',alt,ha,pa,a,g,p,ok,hr,hm,vals,_⟩ :=
    IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.LoadRead2.Facts.memRead2_quantitySingle_run
      (hMF := inferInstance) (n := 8) false loadScope data memory (by decide)
      (by unfold inQuantity16; decide) rfl little (fun _ => rfl) chunks
  cases run.symm.trans run'
  obtain ⟨⟨_,_,_,ho⟩,hu⟩ := load_leaf ha
  rw [ho] at ok
  cases ok
  rw [hu] at hm vals
  have ax : TypedMem.Access 0#64 8 loadAcc false :=
    ⟨loadScope.el0, ⟨.inl rfl,loadScope.nonsecure,loadScope.plain⟩,rfl,.inr (.inr
      (.inr (.inl rfl))),by decide⟩
  have mt : featureAt q.regs .FEAT_MTE2 = false := by rw [fr.1]; exact memory.noMTE2
  have tm : featureAt q.regs .FEAT_TME = false := by rw [fr.1]; decide +kernel
  have sp : Register.SPESampleInFlight.get q.regs = false := by rw [fr.1]; exact loadScope.noSPE
  obtain ⟨pref,h3⟩ := singleReadTrace IsaWitness.ModelIface.Arch.readCtrlAfterWalk
    dataVATraceV3 (.inr rfl) dataVATraceV3_append _ _ _ _ _ _ _ _ ax mt tm sp
    (fun y z ad r m => load_walk y z ad (r.trans fr.1) (m.trans fr.2.1)) single
  obtain ⟨_,h2⟩ := singleReadTrace IsaWitness.ModelIface.Arch.readCtrlAfterWalk
    dataVATraceV2 (.inl rfl) dataVATraceV2_append _ _ _ _ _ _ _ _ ax mt tm sp (by
    intro y z ad r m tr good
    obtain ⟨pr,quiet,rest⟩ := load_walk y z ad (r.trans fr.1) (m.trans fr.2.1) tr good
    exact ⟨pr,quietV2_of_quietV3 quiet,rest⟩) single
  refine ⟨_,_,read_eight_ok run,hr,hm,vals,?_,?_⟩
  · unfold EventsPrefix at *
    rw [events, ← fr.2.2.1]
    exact pref
  · have ed : eventDelta start t = eventDelta q u := by
      unfold eventDelta
      rw [events, fr.2.2.1]
    rw [ed]
    exact ⟨h3,h2⟩

end CertiFFI.Card.Execution.Release.Export.MappedLoad
