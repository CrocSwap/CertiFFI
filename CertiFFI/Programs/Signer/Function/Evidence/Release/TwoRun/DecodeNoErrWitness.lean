/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.DecodeNoErrWitnessFields
public import CertiFFI.Card.Bridge.Release.TwoRun.DecodeNoErrAlu
public import CertiFFI.Card.Rules.Release.TwoRun.DecodeNoErrRet
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.RetOffRWitness
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
import CertiFFI.Card.Bridge.ModelIface.Core.Export.TwoRunFacts

/-!
# `Release.TwoRun.DecodeNoErrWitness`: the decode `hnoerr` premises are satisfiable

Non-vacuity (D2049) for `ornShift_decode_ok`, `ubfm_decode_ok` and `ret_decode_ok` at the CT0
witness entry states `LtbCt0Witness.stK k`: they are `UserReady` for `ORN` (shifted register) and
`UBFM`; `BTYPE = 0` (so `hbf`, by `btiFault_of_btype`); the card words `ORN X12, X8, X9`
(`0xaa29010c`) and `LSR X0, X8, #63` (`UBFM`, `0xd37ffd00`) have valid fields; and for `RET` the
guarded control stack is off for the access after the `SEE` write, with `ProfOffInv`
(`retR_nonvacuous`).
-/

public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Forms IsaWitness.Forms.Impl
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
set_option autoImplicit false

theorem ornX_encode : Impl.Forms.LogicalShift.Orn.data.encode ornX = 0xaa29010c#32 := by decide

theorem ubfmX_encode : Impl.Forms.Bitfield.Ubfm.data.encode ubfmX = 0xd37ffd00#32 := by decide

/-- The decode `hnoerr` premises hold at the CT0 witness entry states. -/
theorem decodeNoErr_nonvacuous (k : Bool) :
    UserReady Impl.Forms.LogicalShift.Orn.form (stK k) ∧
      UserReady Impl.Forms.Bitfield.Ubfm.form (stK k) ∧ (stK k).regs.PSTATE.BTYPE = 0#2 ∧
      Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Orn.operands ornX) = false ∧
      Impl.Forms.Bitfield.wrongFields ubfmX = false ∧
      (Impl.Forms.Bitfield.masks ubfmX).isSome = true ∧
      Impl.Forms.Branch.gcsPushAt
        (Register.SEE.set Impl.Forms.Branch.RET.form.seeIndex (stK k).regs) = false ∧
      ProfOffInv (stK k).regs := by
  have hsee : Register.SEE.get regsK = -1 := by decide +kernel
  refine ⟨⟨el, nRW, (chip k).aa64el0, ?_, ?_, (chip k).noAArch32Above,
      (chip k).implementationParameters, (chip k).securityEncoding, census⟩,
    ⟨el, nRW, (chip k).aa64el0, ?_, ?_, (chip k).noAArch32Above,
      (chip k).implementationParameters, (chip k).securityEncoding, census⟩, ?_, by decide,
    by decide, by decide +kernel, ?_, (retR_nonvacuous k).2.2⟩
  · show Register.SEE.get regsK < _
    rw [hsee]; decide
  · intro fl h; cases h
  · show Register.SEE.get regsK < _
    rw [hsee]; decide
  · intro fl h; cases h
  · rw [regs_stK]; decide +kernel
  · rw [regs_stK]; decide +kernel

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun
