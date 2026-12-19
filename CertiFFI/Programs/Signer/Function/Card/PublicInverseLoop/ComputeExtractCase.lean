/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ComputeExtract

public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Compute
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.ModelIface.Model IsaWitness.Std
open CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

/-- Both decoder cases use this register effect, subject to their own BTI check. -/
theorem extractCases (x : Extract.Extr.Fields)
    (valid : Extract.bad (Extract.Extr.operands x) = false)
    (real : Type) [Sail.SailReal real] :
    ∀ c ∈ Extract.Extr.data.cases,
      RegShape Extract.Extr.form.seeIndex [] [] (extractWrite (Extract.Extr.operands x))
        (IsaWitness.Forms.Impl.GprResult.footprint x.Rd) (c.prog real x) := by
  apply btiCases_shape (Extract.execSpec Extract.Extr.operands) _ _ x
  change Extract.execProg (Extract.Extr.operands x) = _
  unfold Extract.execProg
  rw [valid]
  rfl

/-- An invalid selector has an undefined instruction program, even if the
total result function can be evaluated on those fields. -/
theorem extractRejected (x : Extract.Operands) (invalid : Extract.bad x = true) :
    Extract.execProg x = .raise (fun _ => IsaWitness.ModelIface.Model.exception.Error_Undefined ()) := by
  unfold Extract.execProg
  rw [invalid]
  rfl

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Compute
