/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ComputeShift

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Compute
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
variable {L : PublicBits} {r t : ArmFull.Regs}

/-- Concatenation is Rn above Rm. The W operation extracts before zero extension. -/
def slice (x : Extract.Operands) (r : ArmFull.Regs) (j : Nat) : Bool :=
  let i := x.lsb.toNat + j
  let w := width x.sf
  if j < w then
    if i < w then (AddSubShift.rd64 x.Rm r).getLsbD i
    else (AddSubShift.rd64 x.Rn r).getLsbD (i - w)
  else false

def sliceLabel (L : PublicBits) (x : Extract.Operands) (j : Nat) : Prop :=
  let i := x.lsb.toNat + j
  let w := width x.sf
  j < w → if i < w then source L false x.Rm i else source L false x.Rn (i - w)

theorem extractLegal (x : Extract.Operands) :
    Extract.bad x = false ↔ x.N = x.sf ∧ x.lsb.toNat < width x.sf := by
  have bit : ∀ (sf : BitVec 1) (amt : BitVec 6),
      (sf == 0#1 && amt.getLsbD 5) = false ↔ amt.toNat < width sf := by decide +kernel
  simp only [Extract.bad, Bool.or_eq_false_iff, bne_eq_false_iff_eq, bit]

private theorem low (n : BitVec 5) (r : ArmFull.Regs) {j : Nat} (hj : j < 32) :
    (AddSubShift.rd32 n r).getLsbD j = (AddSubShift.rd64 n r).getLsbD j := by
  have eq : AddSubShift.rd32 n r = (AddSubShift.rd64 n r).extractLsb' 0 32 := by
    unfold AddSubShift.rd32 AddSubShift.rd64
    split <;> rfl
  simp [eq, hj]

theorem extractBit (x : Extract.Operands) (valid : Extract.bad x = false)
    (r : ArmFull.Regs) (j : Nat) (hj : j < 64) :
    (Extract.result x r).getLsbD j = slice x r j := by
  have lt := ((extractLegal x).mp valid).2
  have repr : Extract.result x r =
      if x.sf == 1#1 then ((AddSubShift.rd64 x.Rn r) ++ (AddSubShift.rd64 x.Rm r)).extractLsb' x.lsb.toNat 64
      else (((AddSubShift.rd32 x.Rn r) ++ (AddSubShift.rd32 x.Rm r)).extractLsb' x.lsb.toNat 32).setWidth 64 := rfl
  rw [repr]
  by_cases wide : x.sf = 1#1
  · simp only [slice, width, beq_iff_eq, wide, ↓reduceIte, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_append, hj, decide_true, Bool.true_and]
  · simp only [width, wide, ↓reduceIte] at lt
    simp only [slice, width, beq_iff_eq, wide, ↓reduceIte, BitVec.getLsbD_setWidth, hj,
      decide_true, Bool.true_and, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    by_cases lo : j < 32
    · simp only [lo, decide_true, Bool.true_and, ↓reduceIte]
      split
      · exact low _ _ (by omega)
      · exact low _ _ (by omega)
    · simp [lo]

def extractWrite (x : Extract.Operands) (r : ArmFull.Regs) : ArmFull.Regs :=
  AddSubShift.writeX64 x.Rd (Extract.result x r) r

theorem extract_agree (h : L.Agree r t) (x : Extract.Operands) (valid : Extract.bad x = false) :
    (write L false x.Rd (sliceLabel L x)).Agree (extractWrite x r) (extractWrite x t) := by
  apply writeX_agree h
  intro j hj pub
  rw [extractBit x valid r j hj, extractBit x valid t j hj]
  have lt := ((extractLegal x).mp valid).2
  have bound : width x.sf ≤ 64 := by unfold width; split <;> decide
  unfold slice
  dsimp only
  split
  · rename_i hw
    have use := pub hw
    split
    · rename_i small
      rw [ite_eq_left small] at use
      exact readBit h _ (by omega) use
    · rename_i big
      rw [ite_eq_right big] at use
      exact readBit h _ (by omega) use
  · rfl

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Compute
