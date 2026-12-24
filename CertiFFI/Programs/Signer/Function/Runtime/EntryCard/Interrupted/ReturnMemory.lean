/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.ReturnPage

/-! A memory that holds the return page. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.ReturnPage
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
def patchR (m : Mm) : Mm := (((m.insert 0x400510800 0xe0#8).insert 0x400510801 0x03#8).insert 0x400510802 0x9f#8).insert 0x400510803 0xd6#8
theorem slot0 : slot 0 = 0x500001003#64 := by decide +kernel
theorem slot1 : slot 512 = 0x500002003#64 := by decide +kernel
theorem slot2 : slot 1026 = 0x500006003#64 := by decide +kernel
theorem slot3 : slot 3344 = 0x400004005107c3#64 := by decide +kernel
theorem tabByte (bt : ProgramWitness.Boot) (a i : Nat) (hi : i < 8) (h : isTab a = true) :
    byteOf bt (a + i) = byteR (a + i) := by
  simp only [isTab, Bool.or_eq_true, beq_iff_eq] at h
  have hr : ¬ (a + i < root) := by unfold root; omega
  have hr' : ¬ (a + i < 0x500000000) := by omega
  unfold byteOf byteR
  rw [ite_eq_right hr, ite_eq_right hr']
  have e1 : (a + i - root) % 8 = (a + i) % 8 := by unfold root; omega
  have e2 : slot ((a + i - root) / 8) = wordR ((a + i) / 8 * 8) := by
    rcases h with ((rfl | rfl) | rfl) | rfl
    · rw [show (0x500000000 + i - root) / 8 = 0 by unfold root; omega, show (0x500000000 + i) / 8 * 8 = 0x500000000 by omega, slot0]; rfl
    · rw [show (0x500001000 + i - root) / 8 = 512 by unfold root; omega, show (0x500001000 + i) / 8 * 8 = 0x500001000 by omega, slot1]; rfl
    · rw [show (0x500002010 + i - root) / 8 = 1026 by unfold root; omega, show (0x500002010 + i) / 8 * 8 = 0x500002010 by omega, slot2]; rfl
    · rw [show (0x500006880 + i - root) / 8 = 3344 by unfold root; omega, show (0x500006880 + i) / 8 * 8 = 0x500006880 by omega, slot3]; rfl
  rw [e1, e2]
theorem holds (bt : ProgramWitness.Boot) (m : Mm) (hm : ∀ a, tables a → m.get? a = some (byteOf bt a)) :
    Hyp (patchR m) ramR byteR := by
  intro a h
  simp only [ramR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h1, h2⟩ | h
  · have : a = 0x400510800 ∨ a = 0x400510801 ∨ a = 0x400510802 ∨ a = 0x400510803 := by omega
    rcases this with rfl | rfl | rfl | rfl <;>
      simp only [patchR, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert] <;> simp <;> decide +kernel
  · have hb := tabByte bt (a / 8 * 8) (a % 8) (by omega) h
    rw [show a / 8 * 8 + a % 8 = a by omega] at hb
    simp only [isTab, Bool.or_eq_true, beq_iff_eq] at h
    have ht : tables a := by unfold tables root; omega
    have n0 : ¬ (0x400510800 = a) := by omega
    have n1 : ¬ (0x400510801 = a) := by omega
    have n2 : ¬ (0x400510802 = a) := by omega
    have n3 : ¬ (0x400510803 = a) := by omega
    rw [← hb, ← hm a ht]
    simp only [patchR, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, beq_iff_eq, n0, n1, n2, n3, ite_false]
theorem holdsBoot (bt : ProgramWitness.Boot) : Hyp (patchR (memoryOf bt)) ramR byteR := by
  apply holds bt
  intro a h
  have l := lookup (bt := bt) (x := a) (.inl h)
  have projection : ∀ m, (initial bt m).mem = m := fun _ => rfl
  rw [stateOf, projection] at l
  exact l
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.ReturnPage
end
