/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.CT1Lift

/-! Translate object-relative PCs after the linker has resolved the words.
Every listing keeps its own base. This is not a relocation of immediates. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.CT1Lift
open Listing TwoRunTable
set_option autoImplicit false

def rebase (base : BitVec 64) (t : Listing.Text) : Listing.Text :=
  { t with entry := base + t.entry }

private theorem shiftFlow (b : BitVec 64) (f : Flow Int) (t : Listing.Text) :
    (f.map t.addr).map (b + ·) = f.map (rebase b t).addr := by
  cases f <;> simp only [Flow.map, Listing.Text.addr, rebase, BitVec.add_assoc]

private theorem shiftOp (b pc : BitVec 64) (op : Op) :
    op.destinations (b + pc) = (op.destinations pc).map (b + ·) := by
  unfold Op.destinations
  split <;> simp only [Flow.map, Table.destination, BitVec.add_assoc]

theorem rebase_spec {t : Listing.Text} (b : BitVec 64) (h : CT1ListingSpec t) :
    CT1ListingSpec (rebase b t) := by
  refine ⟨fun i hi => ?_, h.admissible⟩
  have v := h.valid i hi
  refine ⟨v.classified, v.encoded, v.indices, ?_⟩
  change (t.op i).destinations ((rebase b t).addr i) = (t.flow i).map (rebase b t).addr
  have shift : (rebase b t).addr i = b + t.addr i := BitVec.add_assoc _ _ _
  rw [shift, shiftOp, v.targets, shiftFlow]

theorem CT1KernelCert.rebaseAll {ts : List Listing.Text} (h : CT1KernelCert ts)
    (base : Listing.Text → BitVec 64) :
    CT1KernelCert (ts.map fun t => rebase (base t) t) := by
  refine ⟨fun t ht => ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact rebase_spec _ (h.allSpec u hu)

end CertiFFI.Card.Walk.CT1Lift
end
