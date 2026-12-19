/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Alloc.Spec
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.PrivateFrame
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.AllocationTransition
/-! Warm allocation at the entry and return cuts. The stack and TLS stores can be
accounted for with the entry register file, since all caller roots are restored at return. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Alloc Rep
set_option autoImplicit false

variable {α : Type} {heap : Heap α} {root : Root} {caller : List Root} {pg : Page}
  {rest : List Page} {spec : ScalarCtor α} {M T : Mach} {sp tls base : BitVec 64}
  {tail : List (BitVec 64)}

/-- Private writes to the frame and the TLS counter miss all caller slots. -/
theorem private_prefix (entry : Entry heap root caller pg rest spec M sp tls)
    (m : ByteMap)
    (frame : MemoryFrame [⟨sp - 32#64, 32⟩, ⟨tls + 32#64, 8⟩] M ⟨m, M.gpr⟩) :
    heap.Related ⟨m, M.gpr⟩ := by
  obtain ⟨rel, -, -, -, -, -, -, -, -, stack, thread, -, -, away⟩ := entry
  obtain ⟨r, hr, kr, cr⟩ := stack
  obtain ⟨t, ht, kt, ct⟩ := thread
  have c8 : t.region.Contains ⟨tls + 32#64, 8⟩ :=
    ⟨ct.1, Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 16) _) ct.2⟩
  apply heap.private_frame_preserves M _ rel _ frame _ (fun _ _ _ _ => rfl)
  · intro x hx a ha w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact away x hx a ha
    obtain ⟨u, hu, ku, cu⟩ := rel.rootSlot x hx a ha
    have diff : u.id ≠ t.id := by
      intro e
      have same := eq_of_nodup_keys PrivateRegion.id _ rel.privateIds u t hu ht e
      rw [same, kt] at ku
      cases ku
    exact Region.disjoint_subregions _ _ _ _ (rel.privateApart u hu t ht diff) cu c8
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨r, hr, cr, fun _ _ => by rw [kr]; exact PrivateKind.noConfusion⟩
    · exact ⟨t, ht, c8, fun _ _ => by rw [kt]; exact PrivateKind.noConfusion⟩

/-- The exact allocated heap, including the original X19 root, in the final machine view. -/
theorem rooted (entry : Entry heap root caller pg rest spec M sp tls)
    (active : pg.active = base :: tail) (m : ByteMap)
    (frame : MemoryFrame [⟨sp - 32#64, 32⟩, ⟨tls + 32#64, 8⟩] M ⟨m, M.gpr⟩)
    (body : AllocationEffects pg.base base tail (pg.allocated heap.cells).length
      spec.request ⟨m, M.gpr⟩ T)
    (abi : ∀ i : Fin 31, Stable i → T.gpr.get i = M.gpr.get i) :
    (heap.allocateAtHead pg rest base tail spec).Related T := by
  have mid := private_prefix entry m frame
  obtain ⟨-, roots, loc, pages, usable, size, al, -, -, -, -, -, kept, -⟩ := entry
  have stable : ∀ x ∈ heap.roots, ∀ i, x.location = .register i → Stable i := by
    rw [roots]
    intro x hx i hi
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [loc] at hi
      cases hi
      exact ⟨by decide, by decide⟩
    · exact kept x hx i hi
  refine heap.allocation_preserves _ _ mid pg rest pages base tail active spec usable size al
    body ?_ (fun x hx i hi => abi i (stable x hx i hi))
  intro x hx h
  exact absurd (stable x hx _ h).1 (by decide)

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc
