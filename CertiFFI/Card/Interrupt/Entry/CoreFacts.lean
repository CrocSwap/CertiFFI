/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Chip.Interface.GB10

@[expose] public section
namespace CertiFFI.Card.Interrupt.Entry
open IsaWitness.Chip IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

/-- The feature answers that the proofs of the entry claims take from the core. -/
def claimRows : List (Feature × Bool) :=
  [(.FEAT_AA64EL3, true), (.FEAT_BTI, true), (.FEAT_DIT, true), (.FEAT_SSBS, true),
   (.FEAT_SB, true), (.FEAT_RME, false), (.FEAT_LS64, false), (.FEAT_LS64_V, false),
   (.FEAT_LS64_ACCDATA, false), (.FEAT_THE, false), (.FEAT_TME, false), (.FEAT_MTE2, false),
   (.FEAT_SME, false), (.FEAT_SME2, false), (.FEAT_GCS, false), (.FEAT_MOPS, false),
   (.FEAT_BRBE, false)]

/-- The registers give all these answers. -/
def CoreFacts (r : Regs) : Prop := ∀ p ∈ claimRows, featureAt r p.1 = p.2

theorem CoreFacts.get {r : Regs} (c : CoreFacts r) {f : Feature} {v : Bool}
    (h : (f, v) ∈ claimRows) : featureAt r f = v := c (f, v) h

end CertiFFI.Card.Interrupt.Entry
end
