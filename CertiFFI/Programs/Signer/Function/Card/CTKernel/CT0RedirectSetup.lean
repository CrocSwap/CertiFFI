/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Redirect
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZeroCert
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedFacts

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
open CertiFFI.Card.Walk CT0ScIsZero
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 40000

/-- Standalone entry uses its own initial register bank. Redirecting the
instruction pointer and GPRs leaves the feature and encoding fields intact. -/
theorem setupRedirect (i : Fin 2) (pc : BitVec 64) (g : Vector (BitVec 64) 31) :
    Setup (redirect (state i) pc g).regs (seeReset (redirect (state i) pc g)) :=
  ⟨⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    (system i).featOff.2.2,(system i).featOff.2.1,(system i).a64,(system i).btype⟩

theorem setupRedirectAt (i : Fin 2) (pc : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64) :
    Setup (redirectAt (state i) pc g sp).regs (seeReset (redirectAt (state i) pc g sp)) :=
  ⟨⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    (system i).featOff.2.2,(system i).featOff.2.1,(system i).a64,(system i).btype⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
end
