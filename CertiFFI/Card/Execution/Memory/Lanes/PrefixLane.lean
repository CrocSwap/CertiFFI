/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Lanes.PrefixDecode
public import CertiFFI.Card.Execution.Release.Export.SimdStructL5AP4

@[expose] public noncomputable section
open IsaWitness.Release.Instruction.Lanes
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.SimdStructure
open IsaWitness.Cycle.Proof.User.Lanes (structureTargets targetReg formsStructureLoads)
namespace CertiFFI.Card.Execution.Memory.Lanes.Prefix
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

theorem checkLd1Lane : CheckedForm Ld1Lane.form := by
  apply ofData Ld1Lane.data rfl
  refine bti Ld1Lane.exec Ld1Lane.form.seeIndex [7, 4338] Ld1Lane.encode ?_
  intro x
  change Prefix _ (Ld1Lane.program x)
  rw [ld1Lane_schedule, Ld1Lane.program]
  split
  · exact fail
  · exact single _ _ _ _

theorem checkLd1LanePost : CheckedForm Ld1LanePost.form := by
  apply ofData Ld1LanePost.data rfl
  refine bti Ld1LanePost.exec Ld1LanePost.form.seeIndex [4339] Ld1LanePost.encode ?_
  intro x
  change Prefix _ (Ld1LanePost.program x)
  rw [ld1LanePost_schedule, Ld1LanePost.program]
  split
  · exact fail
  · exact singleN 1 _ _ _ _

theorem checkLd1Replicate : CheckedForm Ld1Replicate.form := by
  apply ofData Ld1Replicate.data rfl
  refine bti Ld1Replicate.exec Ld1Replicate.form.seeIndex [7, 4340] Ld1Replicate.encode ?_
  intro x
  change Prefix _ (Ld1Replicate.program x)
  rw [ld1Replicate_schedule, Ld1Replicate.program]
  split
  · exact fail
  · exact singleN 1 _ _ _ _

theorem checkLd1ReplicatePost : CheckedForm Ld1ReplicatePost.form := by
  apply ofData Ld1ReplicatePost.data rfl
  refine bti Ld1ReplicatePost.exec Ld1ReplicatePost.form.seeIndex [4341] Ld1ReplicatePost.encode ?_
  intro x
  change Prefix _ (Ld1ReplicatePost.program x)
  rw [ld1ReplicatePost_schedule, Ld1ReplicatePost.program]
  split
  · exact fail
  · exact singleN 1 _ _ _ _

theorem checkLd2Lane : CheckedForm Ld2Lane.form := by
  apply ofData Ld2Lane.data rfl
  refine bti Ld2Lane.exec Ld2Lane.form.seeIndex [7, 4342] Ld2Lane.encode ?_
  intro x
  change Prefix _ (Ld2Lane.program x)
  rw [ld2Lane_schedule, Ld2Lane.program]
  split
  · exact fail
  · exact singleN 2 _ _ _ _

theorem checkLd2LanePost : CheckedForm Ld2LanePost.form := by
  apply ofData Ld2LanePost.data rfl
  refine bti Ld2LanePost.exec Ld2LanePost.form.seeIndex [4343] Ld2LanePost.encode ?_
  intro x
  change Prefix _ (Ld2LanePost.program x)
  rw [ld2LanePost_schedule, Ld2LanePost.program]
  split
  · exact fail
  · exact singleN 2 _ _ _ _

theorem checkLd2Replicate : CheckedForm Ld2Replicate.form := by
  apply ofData Ld2Replicate.data rfl
  refine bti Ld2Replicate.exec Ld2Replicate.form.seeIndex [7, 4344] Ld2Replicate.encode ?_
  intro x
  change Prefix _ (Ld2Replicate.program x)
  rw [ld2Replicate_schedule, Ld2Replicate.program]
  split
  · exact fail
  · exact singleN 2 _ _ _ _

theorem checkLd2ReplicatePost : CheckedForm Ld2ReplicatePost.form := by
  apply ofData Ld2ReplicatePost.data rfl
  refine bti Ld2ReplicatePost.exec Ld2ReplicatePost.form.seeIndex [4345] Ld2ReplicatePost.encode ?_
  intro x
  change Prefix _ (Ld2ReplicatePost.program x)
  rw [ld2ReplicatePost_schedule, Ld2ReplicatePost.program]
  split
  · exact fail
  · exact singleN 2 _ _ _ _

theorem checkLd3Lane : CheckedForm Ld3Lane.form := by
  apply ofData Ld3Lane.data rfl
  refine bti Ld3Lane.exec Ld3Lane.form.seeIndex [7, 4346] Ld3Lane.encode ?_
  intro x
  change Prefix _ (Ld3Lane.program x)
  rw [ld3Lane_schedule, Ld3Lane.program]
  split
  · exact fail
  · exact singleN 3 _ _ _ _

theorem checkLd3LanePost : CheckedForm Ld3LanePost.form := by
  apply ofData Ld3LanePost.data rfl
  refine bti Ld3LanePost.exec Ld3LanePost.form.seeIndex [4347] Ld3LanePost.encode ?_
  intro x
  change Prefix _ (Ld3LanePost.program x)
  rw [ld3LanePost_schedule, Ld3LanePost.program]
  split
  · exact fail
  · exact singleN 3 _ _ _ _

theorem checkLd3Replicate : CheckedForm Ld3Replicate.form := by
  apply ofData Ld3Replicate.data rfl
  refine bti Ld3Replicate.exec Ld3Replicate.form.seeIndex [7, 4348] Ld3Replicate.encode ?_
  intro x
  change Prefix _ (Ld3Replicate.program x)
  rw [ld3Replicate_schedule, Ld3Replicate.program]
  split
  · exact fail
  · exact singleN 3 _ _ _ _

theorem checkLd3ReplicatePost : CheckedForm Ld3ReplicatePost.form := by
  apply ofData Ld3ReplicatePost.data rfl
  refine bti Ld3ReplicatePost.exec Ld3ReplicatePost.form.seeIndex [4349] Ld3ReplicatePost.encode ?_
  intro x
  change Prefix _ (Ld3ReplicatePost.program x)
  rw [ld3ReplicatePost_schedule, Ld3ReplicatePost.program]
  split
  · exact fail
  · exact singleN 3 _ _ _ _

theorem checkLd4Lane : CheckedForm Ld4Lane.form := by
  apply ofData Ld4Lane.data rfl
  refine bti Ld4Lane.exec Ld4Lane.form.seeIndex [7, 4350] Ld4Lane.encode ?_
  intro x
  change Prefix _ (Ld4Lane.program x)
  rw [ld4Lane_schedule, Ld4Lane.program]
  split
  · exact fail
  · exact singleN 4 _ _ _ _

theorem checkLd4LanePost : CheckedForm Ld4LanePost.form := by
  apply ofData Ld4LanePost.data rfl
  refine bti Ld4LanePost.exec Ld4LanePost.form.seeIndex [4351] Ld4LanePost.encode ?_
  intro x
  change Prefix _ (Ld4LanePost.program x)
  rw [ld4LanePost_schedule, Ld4LanePost.program]
  split
  · exact fail
  · exact singleN 4 _ _ _ _

theorem checkLd4Replicate : CheckedForm Ld4Replicate.form := by
  apply ofData Ld4Replicate.data rfl
  refine bti Ld4Replicate.exec Ld4Replicate.form.seeIndex [7, 4352] Ld4Replicate.encode ?_
  intro x
  change Prefix _ (Ld4Replicate.program x)
  rw [ld4Replicate_schedule, Ld4Replicate.program]
  split
  · exact fail
  · exact singleN 4 _ _ _ _

theorem checkLd4ReplicatePost : CheckedForm Ld4ReplicatePost.form := by
  apply ofData Ld4ReplicatePost.data rfl
  refine bti Ld4ReplicatePost.exec Ld4ReplicatePost.form.seeIndex [4353] Ld4ReplicatePost.encode ?_
  intro x
  change Prefix _ (Ld4ReplicatePost.program x)
  rw [ld4ReplicatePost_schedule, Ld4ReplicatePost.program]
  split
  · exact fail
  · exact singleN 4 _ _ _ _

end CertiFFI.Card.Execution.Memory.Lanes.Prefix
