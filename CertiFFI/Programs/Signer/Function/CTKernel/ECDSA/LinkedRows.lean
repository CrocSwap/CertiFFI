/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Load
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedRow
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.KernelGeneratorRows

/-! The selection loop skips the identity at index zero. Check rows 1 through 15. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
open EC
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness

variable [Load]

def firstPoint := Load.layout.rodataBase + BitVec.ofNat 64 (Load.layout.gTableOff + 72)

/-- The constants of the program file, read at their place in memory. -/
def loadedByte (v : BitVec 64) : BitVec 8 :=
  virtualByte (witnessLayout.rodataBase + (v - Load.layout.rodataBase))

omit [Load] in
private theorem shift1 (p q x : BitVec 64) : q + (p + x - p) = q + x := by
  rw [BitVec.add_comm p x, BitVec.add_sub_cancel]

omit [Load] in
private theorem shift3 (p q x y z : BitVec 64) : q + (p + x + y + z - p) = q + x + y + z := by
  rw [BitVec.add_assoc p x y, BitVec.add_assoc p, shift1]
  simp only [BitVec.add_assoc]

theorem loadedByte_at (i : Nat) :
    witnessImage.rodataByte i = loadedByte (Load.layout.rodataBase + BitVec.ofNat 64 i) :=
  (congrArg virtualByte (shift1 Load.layout.rodataBase witnessLayout.rodataBase (BitVec.ofNat 64 i))).symm

private theorem shifted (x y : BitVec 64) (i : Nat) :
    loadedByte (Load.layout.rodataBase + x + y + BitVec.ofNat 64 i) =
      virtualByte (witnessLayout.rodataBase + x + y + BitVec.ofNat 64 i) :=
  congrArg virtualByte
    (shift3 Load.layout.rodataBase witnessLayout.rodataBase x y (BitVec.ofNat 64 i))

private theorem row {k : Nat} {p : GeVal} {f g : Nat → BitVec 8} {a b : BitVec 64}
    (point : ∀ i, i < 64 → virtualByte (a + BitVec.ofNat 64 i) = f i)
    (flag : ∀ i, i < 8 → virtualByte (b + BitVec.ofNat 64 i) = g i)
    (atPoint : witnessLayout.rodataBase + BitVec.ofNat 64 (witnessLayout.gTableOff + 72) +
      BitVec.ofNat 64 (72 * k) = a)
    (atFlag : witnessLayout.rodataBase + BitVec.ofNat 64 (witnessLayout.gTableOff + 72) +
      BitVec.ofNat 64 (72 * k) + 64#64 = b)
    (ok : rowMatches p f g = true) :
    rowAt loadedByte (firstPoint + BitVec.ofNat 64 (72 * k)) p := by
  refine selectedRow (f := f) (g := g) ?_ ?_ rfl rfl ok
  · intro i hi
    rw [← point i hi, ← atPoint]
    exact shifted _ _ i
  · intro i hi
    rw [← flag i hi, ← atFlag]
    have e (q : BitVec 64) : q + 64#64 + BitVec.ofNat 64 i = q + BitVec.ofNat 64 (64 + i) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [e, e]
    exact shifted _ _ (64 + i)

theorem deployedRow (k : Nat) (hk : k < 15) :
    rowAt loadedByte (firstPoint + BitVec.ofNat 64 (72 * k)) (ctGTableGeVal (k + 1)) := by
  match k with
  | 0 =>
    exact row virtual_gPoint1 virtual_gFlag1
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 1 =>
    exact row virtual_gPoint2 virtual_gFlag2
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 2 =>
    exact row virtual_gPoint3 virtual_gFlag3
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 3 =>
    exact row virtual_gPoint4 virtual_gFlag4
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 4 =>
    exact row virtual_gPoint5 virtual_gFlag5
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 5 =>
    exact row virtual_gPoint6 virtual_gFlag6
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 6 =>
    exact row virtual_gPoint7 virtual_gFlag7
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 7 =>
    exact row virtual_gPoint8 virtual_gFlag8
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 8 =>
    exact row virtual_gPoint9 virtual_gFlag9
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 9 =>
    exact row virtual_gPoint10 virtual_gFlag10
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 10 =>
    exact row virtual_gPoint11 virtual_gFlag11
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 11 =>
    exact row virtual_gPoint12 virtual_gFlag12
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 12 =>
    exact row virtual_gPoint13 virtual_gFlag13
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 13 =>
    exact row virtual_gPoint14 virtual_gFlag14
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | 14 =>
    exact row virtual_gPoint15 virtual_gFlag15
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | _ + 15 => omega

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
end
