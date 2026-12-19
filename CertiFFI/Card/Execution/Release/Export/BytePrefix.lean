/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.ByteStep
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.AtomicCouple
public import IsaWitness.Cycle.Export.UserCallBacking
public import CertiFFI.Card.Execution.Release.Export.SingleNoSve

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint ReadPAInjOn)
open IsaWitness.Release.Instruction.Atomic IsaWitness.Std.Release
namespace CertiFFI.Card.Execution.Std.Leak.StoreLoop
set_option autoImplicit false
set_option maxHeartbeats 1000000
theorem accBytes_single_take (w : Bool) (va : BitVec 64) {k n : Nat} (hk : k ≤ n) :
    (accBytes [(w, va, n)]).take k = accBytes [(w, va, k)] := by
  simp [accBytes, ← List.map_take, List.take_range, Nat.min_eq_left hk]

theorem writeVAs_accBytes_write (va : BitVec 64) (k : Nat) :
    writeVAs (accBytes [(true, va, k)]) = (List.range k).map fun i => some (va + BitVec.ofNat 64
      i).toNat := by
  simp [writeVAs, accBytes, List.filterMap_map, Function.comp_def]

theorem abortCut_of_bytePrefix {s z : State} {va : BitVec 64} {n k : Nat} {m : Nat} {v : BitVec m}
    (low : va.toNat + n ≤ 2 ^ 55) (hk : k < n) (pre : EventsPrefix s z)
    (hb : ∀ b, b ∈ runBytes s z ↔ b ∈ accBytes [(true, va, k)])
    (fr : ∀ q : BitVec 64, q.toNat < 2^55 → ∀ b, el0ReadByte? z q = some b →
      if va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + k then
        v.extractLsb' (8 * (q.toNat - va.toNat)) 8 = b else el0ReadByte? s q = some b) :
    MemAbortCut s z [(true, va, n)] k (byteWrites va v k) := by
  refine ⟨⟨pre, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [accBytes]; omega
  · intro b; rw [accBytes_single_take _ _ (Nat.le_of_lt hk)]; exact hb b
  · rw [accBytes_single_take _ _ (Nat.le_of_lt hk), writeVAs_accBytes_write]
    simp [byteWrites]
  · intro q hq b hz
    have h := fr q hq b hz
    rw [TypedMem.lastWrite_byteWrites va v q k (by omega)]
    by_cases r : va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + k
    · rw [if_pos r] at h ⊢; exact h
    · rw [if_neg r] at h ⊢; exact h
  · simp [accBytes]; exact hk

end CertiFFI.Card.Execution.Std.Leak.StoreLoop
