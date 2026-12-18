module
public import IsaWitness.Release.Export.FormInventory
public import CertiFFI.Card.Execution.Release.Export.Retry
public import IsaWitness.Forms.Export.Inventory

/-!
# The canonical inventory is the full User inventory

`Inventory.canon I hI` (any instance on the export data) and `FormInventory.fullInventory` are both
`Instance.inventory` of `Inventory.fullInstance`, whose `data` is `fullData` for every `I`; the
witnesses differ only in validity proofs. So a card stated over `canon I hI` meets the
`S3Rebuild.Start` bundle (over `fullInventory`) by rewriting (`canon_eq_full`).
-/

@[expose] public section
open IsaWitness.Release.Export.FormInventory
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std
set_option autoImplicit false

/-- **`canon = fullInventory`** for every instance on the export data. -/
theorem canon_eq_full {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V] :
    IsaWitness.Forms.Export.Inventory.canon I hI =
      IsaWitness.Release.Export.FormInventory.fullInventory := by
  funext f
  simp only [IsaWitness.Forms.Export.Inventory.canon,
    IsaWitness.Release.Export.FormInventory.fullInventory, IsaWitness.Release.Export.FormInventory.fullInstance,
    IsaWitness.Forms.Api.Instance.inventory, IsaWitness.Forms.Export.Inventory.fullInstance]
  split <;> rfl

end CertiFFI.Card.Rules.Release.Export.SvebM1b
