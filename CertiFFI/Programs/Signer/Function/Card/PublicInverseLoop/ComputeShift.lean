/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ComputeImm

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Compute
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false

variable {L : PublicBits} {r t : ArmFull.Regs}

theorem readBit (h : L.Agree r t) (n : BitVec 5) {j : Nat} (hj : j < 64)
    (pub : source L false n j) :
    (AddSubShift.rd64 n r).getLsbD j = (AddSubShift.rd64 n t).getLsbD j := by
  by_cases hn : n.toNat = 31
  · simp only [AddSubShift.rd64, hn, ↓reduceIte]
  have lt : n.toNat < 31 := by omega
  simp only [source, dite_eq_left lt] at pub
  simp only [AddSubShift.rd64, hn, ↓reduceIte, getElem?_pos r.gpr n.toNat lt, getElem?_pos t.gpr n.toNat lt, Option.getD_some]
  exact h.gpr ⟨n.toNat, lt⟩ j hj pub

theorem read64 (h : L.Agree r t) (n : BitVec 5) (pub : ∀ j < 64, source L false n j) :
    AddSubShift.rd64 n r = AddSubShift.rd64 n t :=
  BitVec.eq_of_getLsbD_eq fun j hj => readBit h n hj (pub j hj)

theorem read32 (h : L.Agree r t) (n : BitVec 5) (pub : ∀ j < 32, source L false n j) :
    AddSubShift.rd32 n r = AddSubShift.rd32 n t := by
  have eq (u : ArmFull.Regs) : AddSubShift.rd32 n u =
      (AddSubShift.rd64 n u).extractLsb' 0 32 := by
    unfold AddSubShift.rd32 AddSubShift.rd64
    split <;> rfl
  rw [eq, eq]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, readBit h n (by omega) (pub j hj)]

/-- Only retained source bits are needed, including the sign bit for ASR. -/
def shiftKnown (L : PublicBits) (x : AddSubShift.Fields) : Prop :=
  (∀ j < width x.sf, source L false x.Rn j) ∧
  (∀ j < width x.sf, (if x.shift = 0 then j + x.imm6.toNat < width x.sf
                     else x.imm6.toNat ≤ j) → source L false x.Rm j)

private theorem shiftAgree {w : Nat} (u v : BitVec w) (sh : BitVec 2) (n : Nat)
    (valid : sh ≠ 3#2) (lt : n < w)
    (eq : ∀ j < w, (if sh = 0 then j + n < w else n ≤ j) → u.getLsbD j = v.getLsbD j) :
    AddSubShift.shiftV (AddSubShift.decShift sh) u n =
      AddSubShift.shiftV (AddSubShift.decShift sh) v n := by
  have opts : sh = 0 ∨ sh = 1 ∨ sh = 2 :=
    (by decide : ∀ k : BitVec 2, k ≠ 3 → k = 0 ∨ k = 1 ∨ k = 2) sh valid
  rcases opts with rfl | rfl | rfl
  · change u <<< n = v <<< n
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
    by_cases small : j < n
    · simp [small]
    · rw [eq (j-n) (by omega) (by simp; omega)]
  · have right (a : BitVec w) :
        AddSubShift.shiftV (AddSubShift.decShift 1) a n = a >>> n := by
      cases n
      · change a <<< (0 : Nat) = a >>> (0 : Nat)
        simp
      · rfl
    rw [right, right]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
    by_cases bound : n + j < w
    · exact eq _ bound (by simp)
    · rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt bound),
        BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt bound)]
  · change u.sshiftRight n = v.sshiftRight n
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_sshiftRight]
    split
    · rename_i bound
      rw [eq _ bound (by simp)]
    · rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last,
        eq (w-1) (by omega) (by simp; omega)]

theorem shiftLegal (x : AddSubShift.Fields) :
    AddSubShift.bad x = false ↔ x.shift ≠ 3 ∧ x.imm6.toNat < width x.sf := by
  have bit : ∀ (sf : BitVec 1) (amt : BitVec 6),
      AddSubShift.bad ⟨sf, 0, 0, amt, 0, 0⟩ = false ↔ amt.toNat < width sf := by
    decide +kernel
  rw [← bit]
  simp only [AddSubShift.bad, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  simp

theorem shiftedValue (h : L.Agree r t) (op : Bool) (x : AddSubShift.Fields)
    (valid : AddSubShift.bad x = false) (pub : shiftKnown L x) :
    AddSubShift.result false op x r = AddSubShift.result false op x t := by
  obtain ⟨sh, bound⟩ := (shiftLegal x).mp valid
  obtain ⟨left, right⟩ := pub
  unfold AddSubShift.result
  by_cases wide : x.sf = 1#1
  · simp only [width, wide, ↓reduceIte] at bound left right
    have eq := shiftAgree (AddSubShift.rd64 x.Rm r) (AddSubShift.rd64 x.Rm t) x.shift
      x.imm6.toNat sh bound (fun j hj use => readBit h _ hj (right j hj use))
    rw [ite_eq_left wide, ite_eq_left wide, read64 h _ left, eq]
  · simp only [width, wide, ↓reduceIte] at bound left right
    have eq := shiftAgree (AddSubShift.rd32 x.Rm r) (AddSubShift.rd32 x.Rm t) x.shift
      x.imm6.toNat sh bound (by
        intro j hj use
        have eq (a : ArmFull.Regs) : AddSubShift.rd32 x.Rm a =
            (AddSubShift.rd64 x.Rm a).extractLsb' 0 32 := by
          unfold AddSubShift.rd32 AddSubShift.rd64
          split <;> rfl
        rw [eq, eq]
        simp only [BitVec.getLsbD_extractLsb', Nat.zero_add,
          readBit h _ (by omega) (right j hj use)])
    rw [ite_eq_right wide, ite_eq_right wide, read32 h _ left, eq]

/-- ADD/SUB shifted register. Flags and SP are preserved, including Rd=31. -/
theorem shifted_agree (h : L.Agree r t) (op : Bool) (x : AddSubShift.Fields)
    (valid : AddSubShift.bad x = false) :
    (write L false x.Rd (resultBits x.sf (shiftKnown L x))).Agree
      (AddSubShift.writeResult false op x r) (AddSubShift.writeResult false op x t) := by
  apply writeX_agree h
  intro j hj pub
  rcases pub with hi | hk
  · unfold width at hi
    unfold AddSubShift.result
    by_cases wide : x.sf = 1#1
    · rw [ite_eq_left wide] at hi
      omega
    · rw [ite_eq_right wide] at hi
      rw [ite_eq_right wide, ite_eq_right wide]
      exact high32 _ _ hi
  · rw [shiftedValue h op x valid hk]

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Compute
