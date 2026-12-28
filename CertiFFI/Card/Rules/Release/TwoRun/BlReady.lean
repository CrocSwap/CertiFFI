/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.BlPair
public import IsaWitness.Release.Export.TwoRunDecodeNoErrRetK

open IsaWitness.Release.TwoRun (btiStep_decode_ok_at)
public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl
open IsaWitness.Std (State UserReady btiFault featureAt ProfOp)
open IsaWitness.Std.UserView (StepReady)
set_option autoImplicit false

theorem bl_decode_ok_ready {real : Type} [SailReal real] [SailReal.Laws real]
    (x : BitVec 26) (pc : Int) {s : State} (hu : UserReady Forms.Branch.BL.form s)
    (hbf : ∀ s2 : State, s2.regs =
      Register.SEE.set Forms.Branch.BL.form.seeIndex s.regs → btiFault s2 = false)
    (hsr : StepReady s) (hg : featureAt s.regs .FEAT_GCS = false) :
    ∃ t, (__DecodeA64 (real := real) pc (Forms.Branch.BL.data.encode x) : SailM Unit) s =
      .ok () t := by
  haveI := IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
  haveI := IsaWitness.Std.SveV1.stepSupplier
  refine btiStep_decode_ok_at rfl IsaWitness.Release.FormsStep.BranchGcs.step_bl_form x pc hu
    hbf ?_
  intro s2 hr hm
  have hWK := IsaWitness.Export.BranchWriteKeep.stepReady_link s Forms.Branch.BL.form.seeIndex
    (Forms.Branch.BL.returnAddress s.regs) hsr
  obtain ⟨t, hok, -⟩ := IsaWitness.Release.Export.KitBranch.bl_prog_run_K x s2
    (by rw [hr]; exact IsaWitness.Release.Export.ExcCallOk.gcsPushAtOff hg) StepReady
    (fun st h1 _ => IsaWitness.Export.RetWriteKeep.stepReady_same_regs (by rw [h1, hr]; rfl) hWK)
    (fun st op hs => by
      obtain ⟨t, run, mem, tags, ev, -, rest⟩ :=
        IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff st op hs.off hs.user
      have dbg := IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.call_profile_readinessDebug_of_off
        hs.off op run
      exact ⟨t, run, IsaWitness.Std.UserView.CycleExecuteFrames.stepReady_of_quiet hs mem tags
        ev rest dbg⟩)
  exact ⟨t, hok⟩

end CertiFFI.Card.Rules.Release.TwoRun
