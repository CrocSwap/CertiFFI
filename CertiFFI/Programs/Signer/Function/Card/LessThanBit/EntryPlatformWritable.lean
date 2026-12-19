/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformMemoryExample
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscVarWAF

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform.WalkExample
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
set_option autoImplicit false

set_option maxRecDepth 20000 in
/-- A second, deliberately separate model state with a writable page.
The successful write translations prevent vacuous table separation on
the read-only example. No write or deployment trace is assumed. -/
theorem writableExample :
    DataMemoryBacked IscVarWAF.stAF ∧
    ∀ i < 8, (el0Write? IscVarWAF.stAF (0x140#64 + BitVec.ofNat 64 i)).isSome := by
  have ram : ModelRam IscVarWAF.stAF domain := by
    refine ⟨?_, fun a ha => (IscVarWAF.backed a ha).2, ?_⟩
    · intro a ha
      unfold domain at ha
      omega
    · intro a ha
      have h := (IscVarWAF.backed a ha).1
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.isSome_getElem?_iff_mem] at h
      exact h
  refine ⟨chainData ram ?_ IscVarWAF.layout (fun _ => rfl), IscVarWAF.writableAF⟩
  intro va
  rw [IscVarWAF.cfgAt_eq]
  exact IscVarW.total va

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform.WalkExample
