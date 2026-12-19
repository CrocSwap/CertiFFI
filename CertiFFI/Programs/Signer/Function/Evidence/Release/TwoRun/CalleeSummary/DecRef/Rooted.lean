/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.LocalFree
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.PrivateFrame
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.DecRef.Spec
/-!
# `Release.TwoRun.CalleeSummary.DecRef.Rooted`: the released heap from byte effects (D2309 C3)

From the cold-release `Entry`, the saved-register frame writes (private stack, `[sp - 64, sp)`)
and the three local-free stores (`LocalFreeEffects`), `freed heap …` is related at the final
machine (`released`): `private_frame_preserves`, then `Rep.Heap.local_free_preserves`.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.DecRef Rep
set_option autoImplicit false

variable {α : Type} {heap : Heap α} {pg : Page} {rest : List Page} {target : Cell α}
  {restCells : List (Cell α)} {value : α} {owner : Root} {tail : List Root} {M T : Mach}
  {sp mapSlot : BitVec 64}

/-- The saved-register frame writes miss every heap byte the relation reads. -/
theorem private_frame (entry : Entry heap pg rest target restCells value owner tail M sp mapSlot)
    (m : ByteMap) (frame : MemoryFrame [⟨sp - 64#64, 64⟩] M ⟨m, M.gpr⟩) :
    heap.Related ⟨m, M.gpr⟩ := by
  obtain ⟨rel, -, -, -, -, -, -, roots, -, -, ticket, stack, -, away, -⟩ := entry
  obtain ⟨r, hr, kr, cr⟩ := stack
  apply heap.private_frame_preserves M _ rel _ frame _ (fun _ _ _ _ => rfl)
  · intro x hx a ha w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    rw [roots] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [ticket] at ha
      cases ha
    · exact away x hx a ha
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    exact ⟨r, hr, cr, fun _ _ => by rw [kr]; exact PrivateKind.noConfusion⟩

/-- **The released heap**: the stack-frame writes, then the local-free stores. -/
theorem released (entry : Entry heap pg rest target restCells value owner tail M sp mapSlot)
    (m : ByteMap) (frame : MemoryFrame [⟨sp - 64#64, 64⟩] M ⟨m, M.gpr⟩)
    (body : LocalFreeEffects pg.base target.base (pg.localFree.headD 0#64)
      (pg.allocated restCells).length ⟨m, M.gpr⟩ T) :
    (freed heap pg rest target restCells tail).Related T := by
  have mid := private_frame entry m frame
  obtain ⟨-, pages, cells, onPage, live, unique, noBorrows, roots, owned, reference, -, -,
    tailStack, -⟩ := entry
  refine Heap.local_free_preserves heap ⟨m, M.gpr⟩ T mid pg rest pages target restCells cells
    onPage value live owner tail roots owned unique noBorrows reference body ?_
  intro root hr i hi
  obtain ⟨a, ha⟩ := tailStack root hr
  rw [ha] at hi
  cases hi

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
