/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CoreFrameOff
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness

/-!
# `Release.TwoRun.CoreFrameWitness`: the `debugOff_*` premises are satisfiable

Non-vacuity (D2049) for `debugOff_seeSet` / `debugOff_writeX64`: the CT0 witness entry states
`LtbCt0Witness.stK k` meet `Debug.Off`, `Debug.UserCtx`, `NonSecureCycle` and
`KernelMaintainedCfg`. (The other `CoreFrame` lemmas have only equality hypotheses.)
-/

public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.Std.UserView
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
set_option autoImplicit false

theorem coreFrame_nonvacuous (k : Bool) :
    Debug.Off (stK k) ∧ Debug.UserCtx (stK k) ∧ NonSecureCycle (stK k).regs ∧
      IsaWitness.Std.Cycle.KernelMaintainedCfg (stK k).regs :=
  ⟨off k, user k, (chip k).nonSecure, software⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun
