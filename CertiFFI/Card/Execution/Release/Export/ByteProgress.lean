/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.ByteProgress
public import CertiFFI.Card.Execution.Release.Export.SingleAbortV3
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.Internal.MemoryCrossTerminal

open IsaWitness.Std.Leak.StoreLoop (progress)
@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)
open IsaWitness.Release.Instruction.Atomic IsaWitness.Std.Release
namespace CertiFFI.Card.Execution.Std.Leak.StoreLoop
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {s t u : State} {va : BitVec 64} {w : Bool} {n i : Nat} {v : BitVec (n*8)}

theorem carry (h : progress s va w v i t)
    (hm : u.mem = t.mem) (ht : u.tags = t.tags) (he : u.events = t.events) :
    progress s va w v i u := by
  obtain ⟨inv, ⟨d, hd⟩, tr, mem⟩ := h
  refine ⟨takenInv_congr' hm ht inv, ⟨d, by rw [he, hd]⟩, ?_, ?_⟩
  · unfold runBytes eventDelta
    rw [he]
    exact tr
  · rw [hm]
    exact mem

theorem log_step (h : progress s va w v i t) (p : EventsPrefix t u)
    (one : dataVATraceV2 (eventDelta t u) = [(some (va + BitVec.ofNat 64 i).toNat, 1, w)]) :
    ∀ b, b ∈ runBytes s u ↔ VaRange w va (i+1) b := by
  intro b
  have eq : runBytes s u = runBytes s t ++ traceBytes [(some (va + BitVec.ofNat 64 i).toNat, 1, w)]
    := by
    unfold runBytes
    rw [h.2.1.eventDelta_append p, dataVATraceV2_append, one]
    simp only [traceBytes, List.flatMap_append]
  rw [eq, List.mem_append, h.2.2.1, traceBytes_one]
  constructor
  · rintro (⟨d,j,hj,e⟩ | ⟨d,j,hj,e⟩)
    · exact ⟨d, j, by omega, e⟩
    · obtain rfl : j = 0 := by omega
      exact ⟨d, i, by omega, by simpa using e⟩
  · rintro ⟨d,j,hj,e⟩
    by_cases j = i
    · subst j
      exact .inr ⟨d, 0, by decide, by simpa using e⟩
    · exact .inl ⟨d, j, by omega, e⟩

variable [IsaWitness.ModelIface.Step.StepFacts]
  [asf : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [sl : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
  [sp : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
end CertiFFI.Card.Execution.Std.Leak.StoreLoop
