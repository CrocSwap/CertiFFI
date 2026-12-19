/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Lanes.PrefixMult
public import CertiFFI.Card.Execution.Memory.Lanes.PrefixLane

@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.SimdStructure
open IsaWitness.Cycle.Proof.User.Lanes (structureTargets targetReg formsStructureLoads)
namespace CertiFFI.Card.Execution.Memory.Lanes.Prefix
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

/-- All structure loads, including both BTI cases of each instruction. -/
theorem allChecked {f : Form} (hf : f ∈ formsStructureLoads) : CheckedForm f := by
  simp only [formsStructureLoads, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkLd1
  · exact checkLd1MultiplePost
  · exact checkLd2
  · exact checkLd2MultiplePost
  · exact checkLd3
  · exact checkLd3MultiplePost
  · exact checkLd4
  · exact checkLd4MultiplePost
  · exact checkLd1Lane
  · exact checkLd1LanePost
  · exact checkLd1Replicate
  · exact checkLd1ReplicatePost
  · exact checkLd2Lane
  · exact checkLd2LanePost
  · exact checkLd2Replicate
  · exact checkLd2ReplicatePost
  · exact checkLd3Lane
  · exact checkLd3LanePost
  · exact checkLd3Replicate
  · exact checkLd3ReplicatePost
  · exact checkLd4Lane
  · exact checkLd4LanePost
  · exact checkLd4Replicate
  · exact checkLd4ReplicatePost

end CertiFFI.Card.Execution.Memory.Lanes.Prefix
