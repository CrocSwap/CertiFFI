/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.HeapSelection

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
open IsaWitness.Std (State)
variable {α : Type} {heap : Heap α} {m : ByteMap} {s : State} {c d : Cell α}
  {a b : Root} {id : ObjectId}

/-- Equal physical object addresses in a represented heap identify one cell. -/
theorem HeapAt.same_cell (h : HeapAt heap m s) (hc : c ∈ heap.cells) (hd : d ∈ heap.cells)
    (eq : c.base = d.base) : c = d := by
  obtain ⟨xs, ys, split⟩ := List.append_of_mem hc
  have p : heap.cells.Perm (c :: (xs ++ ys)) := by rw [split]; exact List.perm_middle
  rcases List.mem_cons.mp (p.mem_iff.mp hd) with rfl | mem
  · rfl
  have nodup := (p.map Cell.base).nodup h.2.2.objectBases
  exact False.elim ((List.nodup_cons.mp nodup).1
    (List.mem_map.mpr ⟨d, mem, eq.symm⟩))

/-- Two owned references at distinct locations do not permit consuming
the last credit, even if the register values are identical. -/
theorem alias_credits {roots : List Root} (ha : a ∈ roots) (hb : b ∈ roots)
    (diff : a.location ≠ b.location) (oa : a.mode = .owned) (ob : b.mode = .owned)
    (va : a.value = .object id) (vb : b.value = .object id) :
    2 ≤ credits roots .owned id := by
  obtain ⟨xs, ys, split⟩ := List.append_of_mem ha
  have p : roots.Perm (a :: (xs ++ ys)) := by rw [split]; exact List.perm_middle
  have mem : b ∈ xs ++ ys := by
    rcases List.mem_cons.mp (p.mem_iff.mp hb) with rfl | hh
    · exact False.elim (diff rfl)
    · exact hh
  have pos := credits_pos_of_member _ b mem .owned id ob vb
  rw [credits_perm p, credits_owned_cons a _ id id oa va .owned]
  simp
  omega

/-- A shared address in two object-bearing registers means a shared id.
The object interpretation comes from the two root facts, not from equality
of the bits alone. -/
theorem HeapAt.register_alias {i j : Fin 31} {other : ObjectId}
    (h : HeapAt heap m s) (ha : a ∈ heap.roots) (hb : b ∈ heap.roots)
    (oa : a.mode = .owned) (ob : b.mode = .owned)
    (va : a.value = .object id) (vb : b.value = .object other)
    (ra : a.location = .register i) (rb : b.location = .register j)
    (diff : i ≠ j) (eq : s.regs.gpr.get i = s.regs.gpr.get j) :
    id = other ∧ 2 ≤ credits heap.roots .owned id := by
  have x := h.2.2.roots a ha
  have y := h.2.2.roots b hb
  simp only [RootRelated, va, ra] at x
  simp only [RootRelated, vb, rb] at y
  obtain ⟨cx, hx, xid, ax, _⟩ := x
  obtain ⟨cy, hy, yid, ay, _⟩ := y
  have same := h.same_cell hx hy (ax.symm.trans (eq.trans ay))
  have ids : id = other := xid.symm.trans ((congrArg Cell.id same).trans yid)
  refine ⟨ids, alias_credits ha hb ?_ oa ob va (vb.trans (congrArg Value.object ids.symm))⟩
  rw [ra, rb]
  exact fun contra => diff (Location.register.inj contra)

/-- The cold release test cannot succeed on an owned alias of a live
object with another owned ticket. Persistent cells have RC zero instead. -/
theorem HeapAt.alias_not_cold (h : HeapAt heap m s)
    (ha : a ∈ heap.roots) (hb : b ∈ heap.roots) (diff : a.location ≠ b.location)
    (oa : a.mode = .owned) (ob : b.mode = .owned)
    (va : a.value = .object id) (vb : b.value = .object id)
    (reg : a.location = .register 0) (lt : (readLE m s.regs.gpr[0] 4).toInt < 2) :
    readLE m s.regs.gpr[0] 4 = 0 := by
  apply Classical.byContradiction
  intro nz
  obtain ⟨_, _, _, _, _, _, one, _⟩ := h.cold_owner ha oa va reg lt nz
  have two := alias_credits ha hb diff oa ob va vb
  omega

theorem HeapAt.persistent_zero (h : HeapAt heap m s) (hc : c ∈ heap.cells)
    {value : α} (phase : c.phase = .persistent value) : readLE m c.base 4 = 0 := by
  have count := (h.2.2.cells c hc).counts
  simp only [Cell.CountsRelated, phase] at count
  exact count.1

/-- Two register locations for the same object versus a repeated location. -/
theorem alias_control :
    ∃ a b : Root, a.location = .register 1 ∧ b.location = .register 4 ∧
      a.value = b.value ∧ credits [a, b] .owned 7 = 2 ∧
      ([a, b].map Root.location).Nodup ∧ ¬ ([a, a].map Root.location).Nodup := by
  refine ⟨⟨0, .register 1, .object 7, .owned⟩, ⟨1, .register 4, .object 7, .owned⟩, ?_⟩
  decide +kernel

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
