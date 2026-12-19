/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.Heap

public section
set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
variable {α : Type} {m : Mach} {cs ds : List (Cell α)} {rs ss : List Root}

theorem credits_perm (p : rs.Perm ss) (mode : RootMode) (id : ObjectId) :
    credits rs mode id = credits ss mode id :=
  (p.filter _).length_eq

private theorem cell_perm {c : Cell α} (h : c.Related rs m) (p : rs.Perm ss) :
    c.Related ss m := by
  have count := h.counts
  unfold Cell.CountsRelated at count
  simp only [credits_perm p] at count
  exact { h with counts := count }

private theorem root_perm {r : Root} (h : RootRelated cs r m) (p : cs.Perm ds) :
    RootRelated ds r m := by
  unfold RootRelated at *
  cases hv : r.value <;> simp only [hv, p.mem_iff] at h ⊢ <;> exact h

private theorem page_perm {pg : Page} {perm : Permissions}
    (h : pg.Related cs perm m) (p : cs.Perm ds) : pg.Related ds perm m := by
  have alloc : (pg.allocated cs).Perm (pg.allocated ds) := p.filter _
  have bases : (pg.allocatedBases cs).Perm (pg.allocatedBases ds) := alloc.map _
  exact { h with
    partition := (bases.symm.append_left _).trans h.partition
    used := h.used.trans alloc.length_eq
    allocatedClass := fun c hc => h.allocatedClass c (p.mem_iff.mpr hc) }

/-- List order is a choice of presentation. Membership, physical bindings,
page free lists, ownership counts and the machine state stay fixed. -/
theorem Heap.Related.reorder {heap : Heap α} {ps : List Page}
    (h : heap.Related m) (cells : heap.cells.Perm cs) (roots : heap.roots.Perm rs)
    (pages : heap.pages.Perm ps) :
    ({heap with cells := cs, roots := rs, pages := ps} : Heap α).Related m := by
  have c := fun x => (cells.mem_iff (a := x)).mpr
  have r := fun x => (roots.mem_iff (a := x)).mpr
  have p := fun x => (pages.mem_iff (a := x)).mpr
  exact {
    cells := fun x hx => cell_perm (h.cells x (c x hx)) roots
    roots := fun x hx => root_perm (h.roots x (r x hx)) cells
    pages := fun x hx => page_perm (h.pages x (p x hx)) cells
    objectIds := (cells.map _).nodup h.objectIds
    objectBases := (cells.map _).nodup h.objectBases
    rootIds := (roots.map _).nodup h.rootIds
    rootLocations := (roots.map _).nodup h.rootLocations
    pageIds := (pages.map _).nodup h.pageIds
    privateIds := h.privateIds
    objectFresh := fun x hx => h.objectFresh x (c x hx)
    rootFresh := fun x hx => h.rootFresh x (r x hx)
    pageFresh := fun x hx => h.pageFresh x (p x hx)
    privateFresh := h.privateFresh
    rootAdmitted := fun x hx => h.rootAdmitted x (r x hx)
    rootSlot := fun x hx => h.rootSlot x (r x hx)
    rootSlotsApart := fun x hx y hy => h.rootSlotsApart x (r x hx) y (r y hy)
    cellPages := by simpa only [cells.mem_iff, pages.mem_iff] using h.cellPages
    unpagedPersistent := fun x hx => h.unpagedPersistent x (c x hx)
    pageMetadata := fun x hx => h.pageMetadata x (p x hx)
    privateBounds := h.privateBounds
    privateApart := h.privateApart
    cellsApart := fun x hx y hy => h.cellsApart x (c x hx) y (c y hy)
    cellsPrivate := fun x hx => h.cellsPrivate x (c x hx)
    blocksPrivate := fun x hx => h.blocksPrivate x (p x hx)
    pagesApart := fun x hx y hy => h.pagesApart x (p x hx) y (p y hy)
    freeCells := fun x hx b hb y hy => h.freeCells x (p x hx) b hb y (c y hy)
    cellReadable := fun x hx => h.cellReadable x (c x hx)
    cellWritable := fun x hx => h.cellWritable x (c x hx)
    privateReadable := h.privateReadable
    privateWritable := h.privateWritable }

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
