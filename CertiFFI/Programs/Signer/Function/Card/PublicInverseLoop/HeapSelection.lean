/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ColdOwner
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.HeapPermutation

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary
open IsaWitness.Std (State)
variable {α : Type} {heap : Heap α} {m : ByteMap} {s : State}

theorem HeapAt.reorder {cs : List (Cell α)} {rs : List Root} {ps : List Page}
    (h : HeapAt heap m s) (cells : heap.cells.Perm cs) (roots : heap.roots.Perm rs)
    (pages : heap.pages.Perm ps) :
    HeapAt {heap with cells := cs, roots := rs, pages := ps} m s := by
  have same : Push.bytesOf' {heap with cells := cs, roots := rs, pages := ps} =
      Push.bytesOf' heap := by
    funext x
    simp only [Push.bytesOf', cells.mem_iff, pages.mem_iff]
  exact ⟨same.symm ▸ h.1, same.symm ▸ h.2.1, h.2.2.reorder cells roots pages⟩

private theorem first {β : Type} {x : β} {xs : List β} (mem : x ∈ xs) :
    ∃ rest, xs.Perm (x :: rest) := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem mem
  exact ⟨l ++ r, List.perm_middle⟩

/-- Select the actual ticket, cell and page together. The returned lists
are permutations of the original inventory. No address, byte, or credit is
synthesized. Map lookup, reserves and caller frames remain separate. -/
theorem HeapAt.select_cold {owner : Root} {id : ObjectId}
    (h : HeapAt heap m s) (member : owner ∈ heap.roots)
    (owned : owner.mode = .owned) (obj : owner.value = .object id)
    (reg : owner.location = .register 0)
    (lt : (readLE m s.regs.gpr[0] 4).toInt < 2) (nz : readLE m s.regs.gpr[0] 4 ≠ 0)
    (apart : ∀ r ∈ heap.roots, r.mode = .borrowed → r.value ≠ .object id) :
    ∃ (target : Cell α) (value : α) (pg : Page) (cells : List (Cell α))
        (tail : List Root) (rest : List Page),
      heap.cells.Perm (target :: cells) ∧ heap.roots.Perm (owner :: tail) ∧
      heap.pages.Perm (pg :: rest) ∧
      HeapAt {heap with cells := target :: cells, roots := owner :: tail, pages := pg :: rest} m s ∧
      target.id = id ∧ target.base = s.regs.gpr[0] ∧ target.page = some pg.id ∧
      target.phase = .live value ∧ target.Exclusive (owner :: tail) := by
  obtain ⟨c, v, hc, hid, addr, live, one, _⟩ := h.cold_owner member owned obj reg lt nz
  have hasPage : ∃ pg ∈ heap.pages, c.page = some pg.id := by
    cases hp : c.page with
    | none =>
      obtain ⟨_, other⟩ := h.2.2.unpagedPersistent c hc hp
      rw [live] at other
      cases other
    | some n =>
      obtain ⟨pg, hpg, eq⟩ := h.2.2.cellPages c hc n hp
      exact ⟨pg, hpg, congrArg some eq.symm⟩
  obtain ⟨pg, hpg, onPage⟩ := hasPage
  obtain ⟨cells, cp⟩ := first hc
  obtain ⟨tail, rp⟩ := first member
  obtain ⟨rest, pp⟩ := first hpg
  refine ⟨c, v, pg, cells, tail, rest, cp, rp, pp, h.reorder cp rp pp, hid, addr,
    onPage, live, ⟨v, live⟩, ?_, ?_⟩
  · rw [← credits_perm rp, hid]; exact one
  · rw [← credits_perm rp, hid]; exact no_borrow_iff.mpr apart

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
