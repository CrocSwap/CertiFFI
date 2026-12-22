/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Layout

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Layout
open CertiFFI.Card.Walk
set_option autoImplicit false

/-- Decode the pair at its actual page. Match the full operands, including
the ADD width, its shift and both register indices. -/
def AddressPair.check (a : AddressPair) (base : BitVec 64) (t : Listing.Text)
    (i : Nat) (addr : BitVec 64) : Bool :=
  decide (i+1 < t.count ∧ a.reg ≠ 31#5 ∧ a.target (pc base t i) = addr) &&
    (match t.op i with
     | .adrp ⟨lo, hi, rd⟩ => decide (lo = a.lo ∧ hi = a.hi ∧ rd = a.reg)
     | _ => false) &&
    (match t.op (i+1) with
     | .addImm ⟨sf, rd, rn, off, sh⟩ =>
       decide (sf = 1 ∧ rd = a.reg ∧ rn = a.reg ∧ off = a.offset ∧ sh = 0)
     | _ => false)

variable {a : AddressPair} {base addr : BitVec 64} {t : Listing.Text} {i : Nat}

theorem AddressPair.checked (ok : a.check base t i addr = true) :
    a.At base t i addr := by
  simp only [AddressPair.check, Bool.and_eq_true] at ok
  obtain ⟨⟨h,page⟩,add⟩ := ok
  obtain ⟨fit,gpr,resolved⟩ := of_decide_eq_true h
  refine ⟨fit,gpr,?_,?_,resolved⟩
  · split at page
    · rename_i lo hi rd op
      obtain ⟨x,y,z⟩ := of_decide_eq_true page
      rw [op,x,y,z]
    · contradiction
  · split at add
    · rename_i sf rd rn off sh op
      obtain ⟨v,w,x,y,z⟩ := of_decide_eq_true add
      rw [op,v,w,x,y,z]
    · contradiction

/-- The symbolic transfer after ADRP uses the named object's base minus
the low offset. The ADD then restores the exact first byte. -/
theorem AddressPair.At.origin (h : a.At base t i addr) :
    (pc base t i &&& 0xfffffffffffff000#64) +
      ((a.hi +++ a.lo).signExtend 64 <<< 12) = addr - a.offset.zeroExtend 64 := by
  rw [← h.resolved, AddressPair.target, BitVec.add_sub_cancel]

end CertiFFI.Card.Entry.CallSafety.Layout
end
