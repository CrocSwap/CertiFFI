/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.HeapInputs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.RootCredits

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary
open IsaWitness.Std (State)
variable {α : Type} {heap : Heap α} {m : ByteMap} {s : State}
  {owner : Root} {id : ObjectId}

/-- With an owned object in X0 the heap representation excludes signed
negative counts and storage tickets. A nonzero count excludes persistent
cells. This yields one owned credit, still compatible with a borrow. -/
theorem HeapAt.cold_owner (h : HeapAt heap m s) (member : owner ∈ heap.roots)
    (owned : owner.mode = .owned) (obj : owner.value = .object id)
    (reg : owner.location = .register 0)
    (lt : (readLE m s.regs.gpr[0] 4).toInt < 2) (nz : readLE m s.regs.gpr[0] 4 ≠ 0) :
    ∃ (c : Cell α) (v : α), c ∈ heap.cells ∧ c.id = id ∧ c.base = s.regs.gpr[0] ∧
      c.phase = .live v ∧ credits heap.roots .owned id = 1 ∧
      readLE m c.base 4 = 1 ∧ readLE m (c.base + 6#64) 1 = 0 ∧
      (readLE m (c.base + 7#64) 1).toNat ≤ 243 := by
  have hr := h.2.2.roots owner member
  simp only [RootRelated, obj, reg, owned] at hr
  obtain ⟨c, hc, rfl, addr, mode⟩ := hr
  change s.regs.gpr[0] = c.base at addr
  rw [addr] at lt nz
  have rel := h.2.2.cells c hc
  have count := rel.counts
  have live : ∃ v, c.phase = .live v := by
    cases hp : c.phase with
    | live v => exact ⟨v, rfl⟩
    | persistent _ =>
      simp only [Cell.CountsRelated, hp] at count
      exact False.elim (nz count.1)
    | _ => simp [Cell.ModeAllowed, hp] at mode
  obtain ⟨v, hp⟩ := live
  simp only [Cell.CountsRelated, hp] at count
  have val : (readLE m c.base 4).toNat = credits heap.roots .owned c.id := count.1
  have lo := count.2.1
  have hi := count.2.2.1
  rw [BitVec.toInt_eq_toNat_of_lt (by omega)] at lt
  have one : credits heap.roots .owned c.id = 1 := by omega
  have tag := rel.tag
  simp only [hp] at tag
  refine ⟨c, v, hc, rfl, addr.symm, hp, one, ?_, rel.other, ?_⟩
  · exact BitVec.eq_of_toNat_eq (val.trans one)
  · change (Header.read c.base (machOf s m)).tag.toNat ≤ 243
    rw [tag]
    exact c.spec.ctorTag

/-- The remaining roots must separately rule out borrows of this object. -/
theorem no_borrow_iff {rs : List Root} :
    credits rs .borrowed id = 0 ↔
      ∀ r ∈ rs, r.mode = .borrowed → r.value ≠ .object id := by
  constructor
  · intro none r hr mode ref
    have pos := credits_pos_of_member rs r hr .borrowed id mode ref
    omega
  · intro apart
    unfold credits
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r mem
    obtain ⟨hr, both⟩ := List.mem_filter.mp mem
    obtain ⟨mode, ref⟩ := of_decide_eq_true both
    exact apart r hr mode ref

/-- Signed nonzero and less than two alone admits negative counts.
Two distinct register locations can also preserve a borrow alongside RC1. -/
theorem cold_controls :
    (0xffffffff#32).toInt < 2 ∧ 0xffffffff#32 ≠ 0 ∧ 0xffffffff#32 ≠ 1 ∧
    ∃ (a b : Root), a.location = .register 0 ∧ b.location = .register 19 ∧
      credits [a, b] .owned 7 = 1 ∧ credits [a, b] .borrowed 7 = 1 ∧
      credits [a] .borrowed 7 = 0 := by
  refine ⟨by decide, by decide, by decide,
    ⟨0, .register 0, .object 7, .owned⟩, ⟨1, .register 19, .object 7, .borrowed⟩, ?_⟩
  decide +kernel

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
