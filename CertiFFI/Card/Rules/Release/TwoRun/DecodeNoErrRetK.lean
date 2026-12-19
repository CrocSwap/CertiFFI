/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.DecodeNoErrRet
public import CertiFFI.Card.Rules.Release.Export.SvebRetArm
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed

/-!
# `Release.TwoRun.DecodeNoErrRetK`: `RET`'s decode cannot fail, from `StepReady`

`ret_decode_ok_ready`: the card's `RET Xn` decode returns normally from a `UserReady`,
`StepReady` state with no branch-target fault after the `SEE` write and the guarded control stack
not implemented (`FEAT_GCS = false`, part of `ProfInv`). The profiling calls are discharged by the
closed `S3ProfileOff` facts carrying `StepReady` (`SvebRetArm.ret_prog_run_K`), with no claim
that profiling keeps every register. This supersedes `ret_decode_ok`, whose `hprof` (every
profiling call keeps all registers) is likely unsatisfiable when the PMU counts (`SvebRetStep`).
Not a CT0 claim.
-/

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl
open IsaWitness.Std (State UserReady btiFault featureAt ProfOp)
open IsaWitness.Std.UserView (StepReady)
set_option autoImplicit false

/-- `RET Xn`'s decode returns normally from a `StepReady` state with GCS not implemented. -/
theorem ret_decode_ok_ready {real : Type} [SailReal real] [SailReal.Laws real]
    (x : Forms.Branch.RET.Fields) (pc : Int) {s : State} (hu : UserReady Forms.Branch.RET.form s)
    (hbf : ∀ s2 : State, s2.regs =
      Register.SEE.set Forms.Branch.RET.form.seeIndex s.regs → btiFault s2 = false)
    (hsr : StepReady s) (hg : featureAt s.regs .FEAT_GCS = false) :
    ∃ t, (__DecodeA64 (real := real) pc (Forms.Branch.RET.data.encode x) : SailM Unit) s =
      .ok () t := by
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3ProfileOff
  haveI := IsaWitness.Std.SveV1.stepSupplier
  refine btiStep_decode_ok_at rfl IsaWitness.Release.FormsStep.BranchGcs.step_ret_form x pc hu
    hbf ?_
  intro s2 hr hm
  have hWK := IsaWitness.Export.RetWriteKeep.stepReady_ret s Forms.Branch.RET.form.seeIndex hsr
  obtain ⟨t, hok, -⟩ := CertiFFI.Card.Rules.Release.Export.SvebM1b.ret_prog_run_K x.Rn s2
    (by rw [hr]; exact CertiFFI.Card.Rules.Release.Export.ExcCallOk.gcsPushAtOff hg) StepReady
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
