/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPage
public import CertiFFI.Card.Entry.CallSafety.TransferOps

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Layout
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false

private theorem shiftPage (x : BitVec 21) :
    (BitVec.append x 0#12).signExtend 64 = x.signExtend 64 <<< 12 := by
  ext j hj
  rw [BitVec.getElem_shiftLeft, BitVec.getElem_signExtend]
  by_cases field : j < 21 + 12
  · rw [dif_pos field]
    erw [BitVec.getElem_append (x := x) (y := 0#12) field]
    by_cases low : j < 12
    · simp [low]
    · simp [low, BitVec.getElem_signExtend, show j - 12 < 21 by omega]
  · rw [dif_neg field]
    erw [BitVec.msb_append (x := x) (y := 0#12)]
    simp [show ¬ j < 12 by omega, BitVec.getElem_signExtend, show ¬ j - 12 < 21 by omega]

variable {a : AddressPair} {base addr : BitVec 64} {t : Listing.Text} {i : Nat}

/-- The decoded page equation reduces the actual ADRP expression at an
arbitrary live snapshot, including negative offsets across a page. -/
theorem AddressPair.At.machine (h : a.At base t i addr)
    (g : Vector (BitVec 64) 31) (sp : BitVec 64) :
    IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands ⟨a.lo, a.hi, a.reg⟩)
      (snapRegs (pc base t i) g sp 0#4) = addr - a.offset.zeroExtend 64 := by
  change ((0xfffffffffffff000#64 &&& pc base t i) ||| 0#64) +
    (BitVec.append (BitVec.append a.hi a.lo) 0#12).signExtend 64 = _
  rw [BitVec.or_zero, BitVec.and_comm, shiftPage]
  exact h.origin

theorem AddressPair.At.index (h : a.At base t i addr) : a.reg.toNat < 31 := by
  have bound := a.reg.isLt
  apply Classical.byContradiction
  intro ge
  apply h.gpr
  apply BitVec.eq_of_toNat_eq
  change a.reg.toNat = 31
  omega

/-- A generated transfer uses this after applying the page write. The
live GPR file, not a reconstructed copy of the entry state, feeds ADD. -/
theorem AddressPair.At.finish (h : a.At base t i addr)
    (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (page : g[a.reg.toNat]'h.index = addr - a.offset.zeroExtend 64) :
    (IsaWitness.Release.Export.KitL1.addSubImmU false ⟨1, a.reg, a.reg, a.offset, 0⟩
      (snapRegs (pc base t (i+1)) g sp 0#4)).1 = addr := by
  rw [Transfer.addImm _ _ _ _ _ _ h.index, page]
  exact BitVec.sub_add_cancel _ _

end CertiFFI.Card.Entry.CallSafety.Layout
end
