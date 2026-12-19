/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.DecodeNoErrRetK
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.RetOffRWitness
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
import CertiFFI.Card.Bridge.ModelIface.Core.Export.TwoRunFacts

/-!
# `Release.TwoRun.DecodeNoErrRetWitness`: `ret_decode_ok_ready`'s premises are satisfiable

Non-vacuity (D2049) for `ret_decode_ok_ready` at the CT0 witness entry states
`LtbCt0Witness.stK k`: `UserReady RET.form`, `StepReady`, `BTYPE = 0` (so `hbf`, by
`btiFault_of_btype`) and `FEAT_GCS = false`.
-/

public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Forms IsaWitness.Forms.Impl
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
set_option autoImplicit false

/-- `ret_decode_ok_ready`'s premises hold at the CT0 witness entry states. -/
theorem retDecodeNoErr_nonvacuous (k : Bool) :
    UserReady Impl.Forms.Branch.RET.form (stK k) ∧ StepReady (stK k) ∧
      (stK k).regs.PSTATE.BTYPE = 0#2 ∧ featureAt (stK k).regs .FEAT_GCS = false := by
  refine ⟨(retR_nonvacuous k).1, ⟨off k, ⟨el, nRW, (chip k).noAArch32Above,
      (chip k).securityEncoding, (chip k).aa64el0, census.pmuCounters⟩, ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [regs_stK]; unfold EmulatorTerminationOff; decide +kernel
  · rw [regs_stK]; unfold EdesrZero; decide +kernel
  · rw [regs_stK]; unfold BttNotReset; intro h; cases h
  · rw [regs_stK]; decide +kernel
  · rw [regs_stK]; decide +kernel

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun
