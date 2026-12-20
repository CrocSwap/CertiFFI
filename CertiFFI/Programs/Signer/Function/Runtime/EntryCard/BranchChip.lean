/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Chip.Interface.GB10

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open IsaWitness.Chip IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

/-- The two absent features used in branch replay are decided on both
GB10 core types. See IsaWitness docs/chip/GB10-EVIDENCE.md, part 2. -/
theorem gb10_branch_off : ∀ i : Fin 20,
    (GB10.core i).implemented .FEAT_BRBE = some false ∧
    (GB10.core i).implemented .FEAT_GCS = some false := by decide +kernel

theorem branchFeatures {i : Fin 20} {r : Regs} (chip : CoreMatches (GB10.core i) r) :
    featureAt r .FEAT_BRBE = false ∧ featureAt r .FEAT_GCS = false :=
  ⟨chip.2.2 _ _ (gb10_branch_off i).1,chip.2.2 _ _ (gb10_branch_off i).2⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
