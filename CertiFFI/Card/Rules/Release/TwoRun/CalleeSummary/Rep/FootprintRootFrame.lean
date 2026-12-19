/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.FootprintStore
/-!
# `CalleeSummary.Rep.FootprintRootFrame`

Ported from lean-runtime cfc6ef4c `Representation/FootprintRootFrame.lean` (D2309).
-/
@[expose] public section

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
universe u
namespace Heap.FootprintRelated





/-- Root stack slots are private regions apart from allocated cells. An actual
cell-contained store therefore needs only register frames to preserve every
old physical root word. -/
theorem store_root_words (heap : Heap α) (before after : Mach) (old : heap.FootprintRelated before)
    (target : Cell α) (member : target ∈ heap.cells) (bytes : Nat) (address : BitVec 64)
    (bits : BitVec (bytes * 8)) (store : StoreEffect bytes address bits before after)
    (contains : (Heap.cellRegion target).Contains ⟨address, bytes⟩)
    (registers : ∀ root, root ∈ heap.roots → ∀ reg, root.location = .register reg →
      after.gpr.get reg = before.gpr.get reg) :
    ∀ root, root ∈ heap.roots → root.location.read after = root.location.read before := by
  intro root hr
  cases location : root.location with
  | register reg => exact registers root hr reg location
  | slot slot =>
      change readLE after.mem slot 8 = readLE before.mem slot 8
      obtain ⟨area, ha, _, slotContains⟩ := old.rootSlot root hr slot location
      have apart := old.cellsPrivate target member area ha
      have privateApart := Region.disjoint_subregions _ _ _ _ apart.symm
        ⟨Nat.le_refl _, Nat.le_refl _⟩ contains
      have admitted := old.rootAdmitted root hr
      rw [location] at admitted
      exact store.read_frame 8 slot admitted.1
        (Region.disjoint_subregions _ _ _ _ privateApart slotContains ⟨Nat.le_refl _,
            Nat.le_refl _⟩)


end Heap.FootprintRelated
end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
