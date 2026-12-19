/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.HeapInputs
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc.Certificate

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
open CertiFFI.Card.Rules.Release.Export.CalleeSummary
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc
  (certificate warmMap)
open IsaWitness.Std (State)
variable {α : Type} {heap : Heap α} {m : ByteMap} {s t : State}
  {pg : Page} {rest : List Page} {root : Root} {caller : List Root} {spec : ScalarCtor α}
  {base : BitVec 64} {tail : List (BitVec 64)}

/-- The new cell occupies an old free block. Retain the original byte
coverage through the change from allocator storage to raw object. -/
theorem AllocInput.subset (h : AllocInput heap m s root caller pg rest spec)
    (active : pg.active = base :: tail) {x : BitVec 64}
    (hx : Push.bytesOf' (heap.allocateAtHead pg rest base tail spec) x) :
    Push.bytesOf' heap x := by
  obtain ⟨rel, _, _, pages, usable, _⟩ := h.2.2
  have member : pg ∈ heap.pages := by rw [pages]; exact List.mem_cons_self
  rcases hx with ⟨c, hc, range⟩ | ⟨p, hp, range⟩ | privateByte
  · change c ∈ heap.allocatedCell pg base spec :: heap.cells at hc
    rcases List.mem_cons.mp hc with rfl | old
    · have block := (rel.pages pg member).partition.mem_iff.mp (by simp [active] :
        base ∈ pg.active ++ pg.localFree ++ pg.allocatedBases heap.cells)
      refine .inr (.inl ⟨pg, member, .inr ⟨base, block, ?_⟩⟩)
      rw [← usable]
      exact range
    · exact .inl ⟨c, old, range⟩
  · change p ∈ {pg with active := tail} :: rest at hp
    rcases List.mem_cons.mp hp with rfl | old
    · exact .inr (.inl ⟨pg, member, range⟩)
    · exact .inr (.inl ⟨p, by rw [pages]; exact List.mem_cons_of_mem _ old, range⟩)
  · exact .inr (.inr privateByte)

/-- Warm post for this reading. The seven stores must actually mirror the
return state over the old extent. The caller supplies X0 and ABI preservation.
No run or post for other readings of the state is inferred. -/
theorem AllocInput.warm_heap (h : AllocInput heap m s root caller pg rest spec)
    (active : pg.active = base :: tail) (sp : 32 ≤ s.regs.SP_EL0.toNat)
    (result : t.regs.gpr[0] = base) (abi : AbiFrame s t)
    (mirror : Mirrors t (warmMap (machOf s m) s.regs.SP_EL0 (Alloc.tpidr s)) (Push.bytesOf' heap)) :
    HeapAt (heap.allocateAtHead pg rest base tail spec)
      (warmMap (machOf s m) s.regs.SP_EL0 (Alloc.tpidr s)) t ∧
    (∀ c ∈ heap.cells, c.id ≠ heap.nextObject ∧ c.base ≠ base) ∧
    (∀ c ∈ heap.cells, (heap.allocatedCell pg base spec).object.Disjoint c.object) ∧
    (∀ r ∈ caller, r ∈ (heap.allocateAtHead pg rest base tail spec).roots) := by
  obtain ⟨rel, roots, _, pages, usable, _, alignment, _⟩ := h.2.2
  have fresh := heap.allocation_fresh _ rel pg rest pages base tail active spec usable alignment
  refine ⟨⟨fun _ hx => h.1 _ (h.subset active hx), fun _ hx => mirror _ (h.subset active hx),
    certificate h.2.2 active sp rfl result ?_⟩, fresh.2.2.1, fresh.2.2.2.1, ?_⟩
  · exact fun i hi => abi.1 i.val i.isLt hi.1
  · intro r hr
    change r ∈ heap.storageRoot :: heap.roots
    rw [roots]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
