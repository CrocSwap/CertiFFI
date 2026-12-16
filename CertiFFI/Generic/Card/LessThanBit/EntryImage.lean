/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.View
public import IsaWitness.Release.Export.AbiBytes
/-!
# CertiFFI.Generic.Card.LessThanBit.EntryImage

The card's code and data image `X` (surge, X entry piece; the join's kept predicate, l6-prove):
- `CodeImage base s`: the 35 body words are at `base + 4j` in the EL0 read view, and their bytes
  are EL0-fetchable (`CodeAtPC`, the form the next word's `NextWordFacts.hcode` takes).
- `DataImage pa pb a b s`: the two 32-byte limb objects (fields at `pa + 8 …`, `pb + 8 …`) read as
  the little-endian bytes of `a0..a3` and `b0..b3` in the EL0 read view.

`x_of_entry` establishes both at the launch state from the ABI entry facts:
- the code from `CodeAt (abiView s0) base img` with `img.code = codeBytes`;
- the data from the objects' field reads (`ObjAt`'s `read64` clause, via `AbiBytes.read64_bytes`).
-/
@[expose] public section
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Abi IsaWitness.Std.Translate
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release.Export.SvebAbiView
set_option autoImplicit false

namespace CertiFFI.Generic.Card.LessThanBit

/-- Byte `i` of body word `j`. -/
def cb (j i : Nat) : BitVec 8 := (words j).extractLsb' (8 * i) 8

/-- The body's code image at `base` in the EL0 view. -/
def CodeImage (base : BitVec 64) (s : State) : Prop :=
  ∀ j < 35, CodeAtPC s (base + BitVec.ofNat 64 (4 * j)) (cb j 0) (cb j 1) (cb j 2) (cb j 3)

/-- Byte `i < 32` of the little-endian limbs `w0 ‖ w1 ‖ w2 ‖ w3`. -/
def limbByte (w0 w1 w2 w3 : BitVec 64) (i : Nat) : BitVec 8 :=
  ([w0, w1, w2, w3].getD (i / 8) 0).extractLsb' (8 * (i % 8)) 8

/-- The two limb objects' field bytes in the EL0 read view. -/
def DataImage (pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (s : State) : Prop :=
  ∀ i < 32, el0ReadByte? s (addr pa (8 + i)) = some (limbByte a0 a1 a2 a3 i) ∧
    el0ReadByte? s (addr pb (8 + i)) = some (limbByte b0 b1 b2 b3 i)

theorem codeBytes_getD : ∀ j, j < 35 → ∀ i, i < 4 → codeBytes.getD (4 * j + i) 0 = cb j i := by
  decide +kernel

/-- Each body word is the `codeWord` of its bytes `cb j 0 … cb j 3`. -/
theorem codeWord_cb : ∀ j, j < 35 → codeWord (cb j 0) (cb j 1) (cb j 2) (cb j 3) = words j := by
  decide +kernel

theorem addr_addr (p : VA) (a b : Nat) : addr (addr p a) b = addr p (a + b) := by
  simp only [addr]; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

/-- **X at the launch state.** -/
theorem x_of_entry {s0 : State} {base : VA} {img : Image} {pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64}
    (hc : CodeAt (abiView s0) base img) (himg : img.code = codeBytes)
    (ha : ∀ i < 4, read64 (abiView s0) (addr pa (8 + 8 * i)) = some ([a0, a1, a2, a3].getD i 0))
    (hb : ∀ i < 4, read64 (abiView s0) (addr pb (8 + 8 * i)) = some ([b0, b1, b2, b3].getD i 0)) :
    CodeImage (img.start base) s0 ∧ DataImage pa pb a0 a1 a2 a3 b0 b1 b2 b3 s0 := by
  refine ⟨fun j hj => ?_, fun i hi => ?_⟩
  · have hlen : 4 * j + 3 < img.code.length := by rw [himg, codeBytes_length]; omega
    have e : ∀ i (hi : i < img.code.length), img.code[i] = codeBytes.getD i 0 := by
      intro i hi
      rw [List.getD_eq_getElem?_getD, ← himg, List.getElem?_eq_getElem hi]
      rfl
    have h := codeAtPC_of_codeAt (abiView_mem s0) (abiView_exec s0) hc hlen
    rw [e, e, e, e] at h
    have g := codeBytes_getD j hj
    rw [show 4 * j = 4 * j + 0 from rfl, g 0 (by omega), g 1 (by omega), g 2 (by omega),
      g 3 (by omega)] at h
    exact h
  · have hq : i / 8 < 4 := by omega
    have byteOf : ∀ (p : VA) (w0 w1 w2 w3 : BitVec 64),
        (∀ q < 4, read64 (abiView s0) (addr p (8 + 8 * q)) = some ([w0, w1, w2, w3].getD q 0)) →
        el0ReadByte? s0 (addr p (8 + i)) = some (limbByte w0 w1 w2 w3 i) := by
      intro p w0 w1 w2 w3 hr
      have hbytes := IsaWitness.Release.Export.AbiBytes.read64_bytes (hr (i / 8) hq) (i % 8)
        (by omega)
      rw [abiView_mem, addr_addr, show 8 + 8 * (i / 8) + i % 8 = 8 + i by omega] at hbytes
      exact hbytes
    exact ⟨byteOf pa a0 a1 a2 a3 ha, byteOf pb b0 b1 b2 b3 hb⟩

end CertiFFI.Generic.Card.LessThanBit
