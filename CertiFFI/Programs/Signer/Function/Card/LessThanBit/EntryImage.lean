/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.View
public import CertiFFI.Card.Rules.Release.Export.AbiBytes
/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryImage

The card's code and data image at the launch state (surge, X entry piece). `x_of_entry` gives
`CodeImage` (Defs: the 35 body words at `base + 4j`, readable and EL0-fetchable) and the limb
objects' field bytes (`pa + 8 + i ↦ limbByte a0..a3 i`, `pb + 8 + i ↦ limbByte b0..b3 i`; the
join's `DataImage`, and `XView`'s data clauses) from the ABI entry facts:
- the code from `CodeAt (abiView s0) base img` with `img.code = codeBytes`;
- the data from the objects' field reads (`ObjAt`'s `read64` clause, via `AbiBytes.read64_bytes`).
-/
open IsaWitness.Release.Export.CodeFetchView (codeAtPC_of_codeAt)
open IsaWitness.Release.Export.SvebAbiView (abiView abiView_exec abiView_mem)
open IsaWitness.Std.UserView.Abi (CodeAt)
open IsaWitness.Std.UserView.Abi (Image)
@[expose] public section
open IsaWitness.Std.UserView.Abi
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Abi IsaWitness.Std.Translate
open IsaWitness.Release.Export.CodeFetchView CertiFFI.Card.Rules.Release.Export.SvebAbiView
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit

theorem codeBytes_getD : ∀ j, j < 35 → ∀ i, i < 4 → codeBytes.getD (4 * j + i) 0 = cb j i := by
  decide +kernel

/-- Each body word is the `codeWord` of its bytes `cb j 0 … cb j 3`. -/
theorem codeWord_cb : ∀ j, j < 35 → codeWord (cb j 0) (cb j 1) (cb j 2) (cb j 3) = words j := by
  decide +kernel

theorem addr_addr (p : VA) (a b : Nat) : addr (addr p a) b = addr p (a + b) := by
  simp only [addr]; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

theorem addr_eq (p : VA) (i : Nat) : addr p (8 + i) = p + 8 + BitVec.ofNat 64 i := by
  simp only [addr]; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

/-- `limbByte` (Defs, the concatenated limbs) at byte `i < 32` is byte `i % 8` of limb `i / 8`. -/
theorem limbByte_getD (w0 w1 w2 w3 : BitVec 64) (i : Nat) (hi : i < 32) :
    limbByte w0 w1 w2 w3 i = ([w0, w1, w2, w3].getD (i / 8) 0).extractLsb' (8 * (i % 8)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [limbByte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk, decide_true,
    Bool.true_and]
  have hq : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
  rcases hq with h | h | h | h <;> rw [h] <;>
    simp only [List.getD_cons_zero, List.getD_cons_succ] <;> (repeat' split) <;>
    first
    | (exfalso; omega)
    | exact congrArg (BitVec.getLsbD _) (by omega)

/-- **X at the launch state.** -/
theorem x_of_entry {s0 : State} {base : VA} {img : Image}
    {pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64}
    (hc : CodeAt (abiView s0) base img) (himg : img.code = codeBytes)
    (ha : ∀ i < 4, read64 (abiView s0) (addr pa (8 + 8 * i)) = some ([a0, a1, a2, a3].getD i 0))
    (hb : ∀ i < 4, read64 (abiView s0) (addr pb (8 + 8 * i)) = some ([b0, b1, b2, b3].getD i 0)) :
    CodeImage (img.start base) s0 ∧
      ∀ i, i < 32 →
        el0ReadByte? s0 (pa + 8 + BitVec.ofNat 64 i) = some (limbByte a0 a1 a2 a3 i) ∧
        el0ReadByte? s0 (pb + 8 + BitVec.ofNat 64 i) = some (limbByte b0 b1 b2 b3 i) := by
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
        el0ReadByte? s0 (p + 8 + BitVec.ofNat 64 i) = some (limbByte w0 w1 w2 w3 i) := by
      intro p w0 w1 w2 w3 hr
      have hbytes := IsaWitness.Release.Export.AbiBytes.read64_bytes (hr (i / 8) hq) (i % 8)
        (by omega)
      rw [abiView_mem, addr_addr, show 8 + 8 * (i / 8) + i % 8 = 8 + i by omega, addr_eq]
        at hbytes
      rw [limbByte_getD w0 w1 w2 w3 i hi]
      exact hbytes
    exact ⟨byteOf pa a0 a1 a2 a3 ha, byteOf pb b0 b1 b2 b3 hb⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
