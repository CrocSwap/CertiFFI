/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Template
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.ReadInventory
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Witness
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.IscWitness

/-! Capture the controls and guarded-page view on the same state as
each entry witness. The separate MRS proof does not use FormData. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt
set_option autoImplicit false
set_option maxRecDepth 40000

theorem decoderCovered : Covered decoderReads := by
  unfold Covered
  decide +kernel

theorem ltbTemplateWitness :
    ∃ r e k s, XL r e k s ∧ Template s s ∧ GuardTemplate s s := by
  obtain ⟨r,e,k,s,x⟩ := entryWitness
  exact ⟨r,e,k,s,x,templateEntry s,guardEntry s⟩

theorem iscTemplateWitness :
    ∃ r e k s, XI r e k s ∧ Template s s ∧ GuardTemplate s s := by
  obtain ⟨r,e,k,s,x⟩ := Canonical.iscEntryWitness
  exact ⟨r,e,k,s,x,templateEntry s,guardEntry s⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
