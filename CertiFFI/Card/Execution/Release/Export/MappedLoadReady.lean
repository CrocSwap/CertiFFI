/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.MappedLoadBytes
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

private def plan : List (Nat × Option LeafUpdate) :=
  (List.range 8).map fun i => (0x20000 + i, none)

private theorem plan_eq : readPlan start 0#64 8 = some plan := by
  have aux (xs : List Nat) (bound : ∀ i ∈ xs, i < 8) :
      xs.mapM (fun i => readAt? start (0#64 + BitVec.ofNat 64 i) true) =
        some (xs.map (fun i => (0x20000 + i, none))) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      have hi := bound i List.mem_cons_self
      have one : readAt? start (0#64 + BitVec.ofNat 64 i) true =
          some (0x20000 + i, none) := by
        rw [BitVec.zero_add]
        unfold readAt?
        rw [byte_cfg i hi]
        exact (byte_walk i hi).2
      rw [List.mapM_cons, one, ih (fun j hj => bound j (List.mem_cons_of_mem _ hj))]
      rfl
  exact aux (List.range 8) (fun _ hi => List.mem_range.mp hi)

private theorem byte_scope (i : Nat) (hi : i < 8) :
    InScope start (0#64 + BitVec.ofNat 64 i) loadAcc config := by
  rw [BitVec.zero_add]
  refine ⟨byte_cfg i hi, loadScope.el0, loadScope.nonsecure, loadScope.kind,
    loadScope.plain, loadScope.s1on, loadScope.execEL0, loadScope.aarch64, loadScope.aa64el0,
    loadScope.noA32, loadScope.curSS, loadScope.noSPE, loadScope.debugQuiet, ?_⟩
  rw [(byte_walk i hi).1, ← show (translate config (memOf start) (accessOf loadAcc true)
    0#64).reads = [0,4096,8192,12288] from (byte_walk 0 (by decide)).1]
  exact loadScope.descMem

private theorem plan_ok : ArchExport.Mem.Store.PlanOk start 0#64 loadAcc 8 plan := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have ram : ∀ j : Fin 8, isMMIO (0x20000 + j.val) = false := by decide +kernel
    exact ram ⟨i,List.mem_range.mp hi⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have h := List.mem_range.mp hi
    change 0x20000 + i + 1 ≤ 2 ^ 56
    omega
  · intro i hi c hc a ha j hj p hp
    rw [BitVec.zero_add, byte_cfg i hi] at hc
    cases hc
    rw [BitVec.zero_add, (byte_walk i hi).1] at ha
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hp
    change 0x20000 + k ≠ a + j
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    omega

private theorem plan_backed (i : Nat) (hi : i < 8) :
    ((planUpd config.ee plan start.mem (i+1)).get? (plan.getD i (0,none)).1).isSome := by
  have noUpd : ∀ j : Fin 8, ((plan.take (j.val + 1)).all (fun p => p.2.isNone)) = true :=
    by decide +kernel
  have preserve (xs : List (Nat × Option LeafUpdate)) (h : xs.all (fun p => p.2.isNone) = true) :
      xs.foldl (fun m p => applyUpdate config.ee m p.2) start.mem = start.mem := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.all_cons] at h
      obtain ⟨hx,ht⟩ := Bool.and_eq_true_iff.mp h
      rw [List.foldl_cons, Option.isNone_iff_eq_none.mp hx]
      exact ih ht
  unfold planUpd
  rw [preserve _ (noUpd ⟨i,hi⟩), start_get]
  have ok : ∀ j : Fin 8, (lookup (plan.getD j.val (0,none)).1).isSome := by decide +kernel
  exact ok ⟨i,hi⟩

theorem ready : ReadReady start 0#64 loadAcc 8 false :=
  ⟨config,plan,loadScope,⟨.inl rfl,rfl,rfl,rfl,rfl,rfl⟩,memory,by decide,by simp,
    byte_scope,plan_eq,plan_ok,plan_backed,little,fun _ => rfl,by decide,by decide⟩

end CertiFFI.Card.Execution.Release.Export.MappedLoad
