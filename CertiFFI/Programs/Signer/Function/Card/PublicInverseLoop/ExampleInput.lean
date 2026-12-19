/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ResourceDefs
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ExampleArguments
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ExampleResume

/-! A joint model for the loop's ABI data only. The entry instruction and
system setup, execution, and postconditions are separate obligations. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Draft
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Leak IsaWitness.Std.Cycle
open IsaWitness.Std.UserView
set_option autoImplicit false

def data (lb : BitVec 64) (h : LiveHeap) (m : ByteMap) (s : State) : Prop :=
  relocated lb ∧ continuation lb s ∧ Mem.FrameOk s.regs.SP_EL0 ∧
  HeapAt h m s ∧ arguments lb h s ∧ resources lb h m s

open Example

theorem sample_resources : resources 0 heap reading initial := by
  constructor
  · intro r hr mode
    simp only [heap, incoming, retained, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      try contradiction
    · exact ⟨root 19 0 .owned, by simp [heap, incoming, retained],
        by simp [survivor, root]; decide, rfl, rfl⟩
    · exact ⟨root 21 1 .owned, by simp [heap, incoming, retained],
        by simp [survivor, root]; decide, rfl, rfl⟩
  · left
    refine ⟨by decide +kernel, ?_, ?_⟩
    · exact ⟨root 3 2 .owned, by simp [heap, incoming], rfl,
        objectAt 2 0x10080 false, by simp [heap, objects], rfl,
        .inr ⟨root 22 2 .owned, by simp [heap, incoming, retained],
          by simp [survivor, root]; decide, rfl, rfl⟩⟩
    · exact ⟨root 4 0 .owned, by simp [heap, incoming], rfl,
        objectAt 0 0x10000 false, by simp [heap, objects], rfl,
        .inr ⟨root 19 0 .owned, by simp [heap, incoming, retained],
          by simp [survivor, root]; decide, rfl, rfl⟩⟩

/-- Joint witness fragment only. The remaining entry facts, the 45-cycle
execution and all generated guarded-clause exercises are outstanding. -/
theorem sample_data : data 0 heap reading initial :=
  ⟨by unfold relocated; decide, entry_continuation, by unfold Mem.FrameOk; decide +kernel,
    heap_at, args, sample_resources⟩

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Draft
