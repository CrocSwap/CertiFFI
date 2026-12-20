/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.IscWitness
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.BootAccess

/-! The XI witness state also matches a core of the chip and satisfies the
entry access condition on the signer footprint. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical
open Seal Seal.ProgramWitness Seal.ArchWitness Seal.Evidence.Join
open OSWitness.Standard
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
set_option autoImplicit false

/-- XI is inhabited by a state on a core of the chip with entry access. -/
theorem iscEntryAccessWitness :
    ∃ r e k s, XI r e k s ∧
      (∃ i : Fin 20, IsaWitness.Chip.CoreMatches (IsaWitness.Chip.GB10.core i) s.regs) ∧
      EntryY.AccessOK (TagClosed (SignerFootprint r)) k s := by
  have regs : ∀ m : Memory, (Seal.ArchWitness.initial .canonical m).regs =
      (Seal.ArchWitness.initial .canonical ∅).regs := fun _ => rfl
  have chip : IsaWitness.Chip.CoreMatches
      (IsaWitness.Chip.GB10.core IsaWitness.ModelIface.Step.Leak.L3A.Mapped.witnessPe)
      cs.regs := by
    have eq : cs.regs = (Seal.ArchWitness.initial .canonical ∅).regs :=
      regs (Seal.ArchWitness.memoryOf .canonical)
    rw [eq]
    exact (Seal.ArchWitness.core (bt := .canonical)).1
  exact ⟨record,args,kernel,cs,iscEntryAt,⟨_,chip⟩,bootAccess (bt := .canonical)⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical
end
