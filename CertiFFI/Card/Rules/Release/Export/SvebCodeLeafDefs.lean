/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionData.Shims

@[expose] public section

open IsaWitness.Std IsaWitness.Std.Translate
namespace CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf
set_option autoImplicit false

/-- The line's word `j` address. -/
abbrev lineVA (base : BitVec 64) (j : Nat) : BitVec 64 := base + BitVec.ofNat 64 (4 * j)

/-- **The code-leaf invariant** (residency-free): at each of the line's 35 words, the EL0 fetch
translation has no residual, and a successful fetch reaches 4 non-MMIO bytes present in `u.mem`. -/
def CodeLeafOK (base : BitVec 64) (u : State) : Prop :=
  ∀ j, j < 35 → ∀ c, cfgAt u (lineVA base j) = some c →
    (translate c (memOf u) ⟨true, false, false, true⟩ (lineVA base j)).residuals = [] ∧
    ∀ pa up, okResult (translate c (memOf u) ⟨true, false, false, true⟩ (lineVA base j)) =
        some (pa, up) →
      ∀ i, i < 4 → isMMIO (pa + i) = false ∧ (u.mem.get? (pa + i)).isSome

section Entry
end Entry
end CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf
