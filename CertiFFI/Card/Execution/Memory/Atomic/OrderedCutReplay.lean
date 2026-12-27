/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Memory.Atomic.OrderedCutReplayDefs
public import CertiFFI.Card.Execution.Memory.Atomic.OrderedCutWrites

open IsaWitness.Std.Leak (replayWrites)
@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User.Translation CertiFFI.Card.Execution.Memory.Translation
namespace CertiFFI.Card.Execution.Std.Leak
set_option autoImplicit false

/-- The final flat value is sound at written addresses exactly when the last
committed value there agrees with it. No condition is imposed on unwritten bytes. -/
theorem MemFaultCut.replay_iff {s t L n wr} (h : MemFaultCut s t L n wr)
    (old new : BitVec 64 → BitVec 8) (q : BitVec 64) :
    (replayWrites old wr q = if (true, q) ∈ (flatAccessBytes L).take n then new q else old q) ↔
      ∀ b, lastWrite wr q = some b → new q = b := by
  unfold replayWrites
  cases e : lastWrite wr q with
  | none =>
    have hn := mt (MemFaultCut.write_mem h q).mp (lastWrite_none e)
    simp [hn]
  | some b =>
    have hy := (MemFaultCut.write_mem h q).mpr ⟨b, lastWrite_mem e⟩
    simp [hy, eq_comm]

theorem MemFaultCut.replay {s t L n wr} (h : MemFaultCut s t L n wr)
    (old : BitVec 64 → BitVec 8) (q : BitVec 64) (hl : q.toNat < 2 ^ 55)
    (ha : ∀ b, Translate.el0ReadByte? s q = some b → old q = b)
    {b : BitVec 8} (hb : Translate.el0ReadByte? t q = some b) :
    replayWrites old wr q = b := by
  have frame := h.frame q hl b hb
  unfold replayWrites
  cases e : lastWrite wr q with
  | none => rw [e] at frame; exact ha _ frame
  | some v => rw [e] at frame; exact frame

theorem MemFaultCut.prefix_agrees {s t L n wr} (h : MemFaultCut s t L n wr)
    (old new : BitVec 64 → BitVec 8) (q : BitVec 64) (hl : q.toNat < 2 ^ 55)
    (ha : ∀ b, Translate.el0ReadByte? s q = some b → old q = b)
    (hw : ∀ b, lastWrite wr q = some b → new q = b)
    {b : BitVec 8} (hb : Translate.el0ReadByte? t q = some b) :
    (if (true, q) ∈ (flatAccessBytes L).take n then new q else old q) = b :=
  ((MemFaultCut.replay_iff h old new q).mpr hw).symm.trans (MemFaultCut.replay h old q hl ha hb)

end CertiFFI.Card.Execution.Std.Leak
