/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Spec

/-! Memory transitions that change only descriptor access and dirty flags. -/
@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Std.Translate
set_option autoImplicit false

/-- Byte memory view of a raw `ExtHashMap`. -/
abbrev rawMemOf (m : Std.ExtHashMap Nat (BitVec 8)) : PhysMem :=
  fun a => m.getD a 0

/-- Memory `m₂` is reached from `m₁` by zero or more hardware AF/DBM leaf-descriptor updates
at walk endianness `ee`: backed bytes stay backed, all descriptor bits outside `{7, 10}` are
unchanged, AF (bit 10) only transitions `0 → 1`, AP[2] (bit 7) only transitions `1 → 0`, and
AP[2] is only cleared when DBM (bit 51) is set. -/
structure FlagStep (ee : Bool) (m₁ m₂ : Std.ExtHashMap Nat (BitVec 8)) : Prop where
  dom : ∀ a, (m₁.get? a).isSome → (m₂.get? a).isSome
  bits : ∀ a, a % 8 = 0 → ∀ k < 64, k ≠ 7 → k ≠ 10 →
    (readDesc (rawMemOf m₂) ee a).toNat.testBit k =
      (readDesc (rawMemOf m₁) ee a).toNat.testBit k
  afMono : ∀ a, a % 8 = 0 →
    (readDesc (rawMemOf m₁) ee a).toNat.testBit 10 = true →
    (readDesc (rawMemOf m₂) ee a).toNat.testBit 10 = true
  dbMono : ∀ a, a % 8 = 0 →
    (readDesc (rawMemOf m₁) ee a).toNat.testBit 7 = false →
    (readDesc (rawMemOf m₂) ee a).toNat.testBit 7 = false
  dbDbm : ∀ a, a % 8 = 0 →
    (readDesc (rawMemOf m₂) ee a).toNat.testBit 7 ≠
      (readDesc (rawMemOf m₁) ee a).toNat.testBit 7 →
    (readDesc (rawMemOf m₁) ee a).toNat.testBit 51 = true
  afDom : ∀ a, a % 8 = 0 →
    ((readDesc (rawMemOf m₂) ee a).toNat.testBit 10 ≠
        (readDesc (rawMemOf m₁) ee a).toNat.testBit 10 ∨
     (readDesc (rawMemOf m₂) ee a).toNat.testBit 7 ≠
        (readDesc (rawMemOf m₁) ee a).toNat.testBit 7) →
    ∀ j < 8, (m₂.get? (a + j)).isSome

/-- Stronger AF-only specialization: bit 7 (`AP[2]`) is also unchanged (holds for all
fetch/load/LDP updates where `acc.write = false`). -/
def AFOnlyFlagStep (ee : Bool) (m₁ m₂ : Std.ExtHashMap Nat (BitVec 8)) : Prop :=
  FlagStep ee m₁ m₂ ∧
  ∀ a, a % 8 = 0 →
    (readDesc (rawMemOf m₂) ee a).toNat.testBit 7 =
      (readDesc (rawMemOf m₁) ee a).toNat.testBit 7

end CertiFFI.Card.Rules.Release.TwoRun
