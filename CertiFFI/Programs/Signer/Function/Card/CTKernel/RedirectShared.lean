/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.RedirectCursor
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryImage
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedFacts
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtEcdsaSignEnvelope

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem redirectText : EntryText layout image (imageEnv layout args image) := by
  apply imageEnv_text
  have eq := Symbols.ctEcdsaSignEnvelope.wordsAt 0 (by decide)
  simp only [Nat.mul_zero,Nat.add_zero] at eq
  exact eq.symm ▸ Symbols.ctEcdsaSignEnvelope.static 0 (by decide)

theorem atRedirect (i : Fin 2) (pc : BitVec 64) (g : Vector (BitVec 64) 31)
    (sp : BitVec 64) {w : BitVec 32} (site : (imageEnv layout args image).code pc w) :
    At (imageEnv layout args image) pc (redirectAt (state i) pc g sp) :=
  (x i).atRedirect pc g sp (core i).facts redirectText (imageEnv_safe (system i).disjoint) site

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
end
