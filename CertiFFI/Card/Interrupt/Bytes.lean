/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Step

/-! Discharge virtual effects from bytewise physical changes. At a fault
only the completed bytes need agree with the reference store. Translation
is taken before entry, including for the aliases of the store. -/
open IsaWitness.Release.Export.KitMem (TagEq untag)
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open CertiFFI.Card.Rules.Release.Export.KitMem
open IsaWitness.Std (State)
set_option autoImplicit false

variable {P : VA → Prop} {k l : LinuxK} {p : RunStep} {s t : State} {v : VA}

theorem aliasEq {v w : VA} (h : TagAlias v w) : TagEq v w := by
  apply BitVec.eq_of_toNat_eq
  unfold untag
  have mask : (0x00ffffffffffffff#64).toNat = 2^56 - 1 := rfl
  rw [BitVec.toNat_and,BitVec.toNat_and,mask,Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod]
  exact h

theorem closedAlias {w : VA} (h : TagClosed P v) (eq : TagAlias v w) : TagClosed P w := by
  obtain ⟨z,hz,e⟩ := h
  exact ⟨z,hz,(aliasEq eq).symm.trans e⟩

/-- Byte facts needed at the start. No demand that a particular translation
succeeds, or that page tables stay fixed across a kernel interruption. -/
structure Access (P : VA → Prop) (l : LinuxK) (s : State) : Prop where
  backed : ∀ v a, TagClosed P v → translated s v a → content l s v = s.mem.get? a
  alias : ∀ v w a, TagClosed P v → IsaWitness.Std.Leak.el0WritePA? s v = some a →
    w.getLsbD 55 = false → translated s w a → TagAlias v w

/-- A change in readback comes from a byte in the original read mapping.
This obligation concerns an instruction, never the kernel transition. -/
def ReadFrame (s t : State) : Prop :=
  ∀ v : VA, v.getLsbD 55 = false → userMem s v ≠ userMem t v →
    ∃ a, IsaWitness.Std.Translate.el0ReadPA? s v = some a ∧ s.mem.get? a ≠ t.mem.get? a

/-- Every changed translated byte was actually written by an in-scope VA.
Descriptor-only changes do not have an EL0 data or fetch translation. -/
def LocalWrites (P : VA → Prop) (s t : State) : Prop :=
  ∀ w a, w.getLsbD 55 = false → translated s w a → s.mem.get? a ≠ t.mem.get? a →
    ∃ v, TagClosed P v ∧ IsaWitness.Std.Leak.el0WritePA? s v = some a

theorem physicalChange (frame : ReadFrame s t) (h : Changed s t v) :
    ∃ a, translated s v a ∧ s.mem.get? a ≠ t.mem.get? a := by
  obtain ⟨lo,h⟩ := h
  split at h
  · obtain ⟨a,read,diff⟩ := frame v lo h
    exact ⟨a,.inl read,diff⟩
  · exact h

theorem Access.impact (acc : Access P l s) (frame : ReadFrame s t)
    (writes : LocalWrites P s t)
    (value : ∀ v a, TagClosed P v → translated s v a → s.mem.get? a ≠ t.mem.get? a →
      t.mem.get? a = content k p.post v) : Impact P k p l s t := by
  intro v changed
  obtain ⟨a,tr,diff⟩ := physicalChange frame changed
  obtain ⟨w,hw,wr⟩ := writes v a changed.1 tr diff
  have hv := closedAlias hw (acc.alias w v a hw wr changed.1 tr)
  refine ⟨hv,?_⟩
  rw [acc.backed v a hv tr,← value v a hv tr diff]
  exact diff

theorem Access.readback (acc : Access P l s) (start : OpenStart P k p l s)
    (hv : TagClosed P v) (eq : userMem p.pre v = userMem p.post v) {a : Nat}
    (tr : translated s v a) : s.mem.get? a = content k p.pre v :=
  (acc.backed v a hv tr).symm.trans (start.clean hv eq)

/-- A no-write instruction, including an early fault, may touch descriptors
but cannot change a translated byte. -/
theorem untouched (frame : ReadFrame s t)
    (keep : ∀ v a, v.getLsbD 55 = false → translated s v a → s.mem.get? a = t.mem.get? a) :
    Impact P k p l s t := by
  intro v h
  obtain ⟨a,tr,diff⟩ := physicalChange frame h
  exact (diff (keep v a h.1 tr)).elim

end CertiFFI.Card.Interrupt
end
