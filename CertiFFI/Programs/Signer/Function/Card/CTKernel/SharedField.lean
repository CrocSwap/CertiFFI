/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryField
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryImage
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedFacts

/-! Field buffers and nested stack access on the two shared signer states. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
set_option autoImplicit false

/-- Each index selects its own secret and initial memory. The permissions
follow every execution prefix, including prefixes with DIT/SSBS changes. -/
theorem field (i : Fin 2) :
    FieldWorkspace (imageEnv witnessLayout args witnessImage) args (state i) ∧
    FieldCalls (imageEnv witnessLayout args witnessImage) args (state i) :=
  (x i).fieldWorkspace (acc i) rfl

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
end
