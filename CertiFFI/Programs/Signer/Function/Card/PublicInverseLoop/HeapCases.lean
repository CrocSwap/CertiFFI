/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.HeapInputs

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary
open IsaWitness.Std (State)
variable {α : Type} {heap : Heap α} {m : ByteMap} {s : State} {mapSlot : BitVec 64}
  {pg : Page} {rest : List Page} {root : Root} {tail : List Root} {spec : ScalarCtor α}
  {target : Cell α} {cells : List (Cell α)} {value : α}

theorem AllocInput.heapAt (h : AllocInput heap m s root tail pg rest spec) :
    HeapAt heap m s := ⟨h.1, h.2.1, h.2.2.1⟩

theorem ReleaseInput.heapAt (h : ReleaseInput heap m s mapSlot pg rest target cells value root tail) :
    HeapAt heap m s := ⟨h.1, h.2.1, h.2.2.1⟩

/-- Split only on this selected page. PreAt is existential, so the other
PreAt cannot be negated without ruling out alternative readings. -/
theorem AllocInput.split (h : AllocInput heap m s root tail pg rest spec) :
    (pg.active ≠ [] ∧ Alloc.PreAt α Alloc.Warm s) ∨
    (pg.active = [] ∧ Alloc.PreAt α Alloc.Empty s) := by
  cases ha : pg.active with
  | nil => exact .inr ⟨rfl, heap, root, tail, pg, rest, spec, m, h.1, h.2.1, h.2.2, ha⟩
  | cons b bs => exact .inl ⟨List.cons_ne_nil _ _, heap, root, tail, pg, rest, spec, m,
      h.1, h.2.1, h.2.2, b, bs, ha⟩

/-- Preserve the full TLS comparison and count the other blocks on the page,
not the total number of cells elsewhere in the heap. -/
theorem ReleaseInput.split (h : ReleaseInput heap m s mapSlot pg rest target cells value root tail) :
    (readLE m pg.base 8 = Alloc.tpidr s ∧ 0 < (pg.allocated cells).length ∧
      DecRef.PreAt α mapSlot (DecRef.Local α) s) ∨
    (readLE m pg.base 8 = Alloc.tpidr s ∧ (pg.allocated cells).length = 0 ∧
      DecRef.PreAt α mapSlot (DecRef.Retire α) s) ∨
    (readLE m pg.base 8 ≠ Alloc.tpidr s ∧ DecRef.PreAt α mapSlot (DecRef.Remote α) s) := by
  by_cases tls : readLE m pg.base 8 = Alloc.tpidr s
  · rcases Nat.eq_zero_or_pos (pg.allocated cells).length with zero | pos
    · exact .inr (.inl ⟨tls, zero, heap, pg, rest, target, cells, value, root, tail, m,
        h.1, h.2.1, h.2.2, tls, zero⟩)
    · exact .inl ⟨tls, pos, heap, pg, rest, target, cells, value, root, tail, m,
        h.1, h.2.1, h.2.2, tls, pos⟩
  · exact .inr (.inr ⟨tls, heap, pg, rest, target, cells, value, root, tail, m,
      h.1, h.2.1, h.2.2, tls⟩)

/-- A surviving register root, even a callee-saved one, contradicts this
particular DecRef.Entry. An ABI frame alone cannot produce a slot witness. -/
theorem no_release_register {r : Root} {i : Fin 31} (mem : r ∈ tail)
    (reg : r.location = .register i) :
    ¬ ReleaseInput heap m s mapSlot pg rest target cells value root tail := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, slots, _⟩ := h.2.2
  obtain ⟨a, ha⟩ := slots r mem
  rw [reg] at ha
  cases ha

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
