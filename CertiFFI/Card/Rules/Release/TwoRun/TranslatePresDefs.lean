/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TranslatePresDefs
public import IsaWitness.Arch.Interface.Translate.Spec

/-! Memory transitions that change only descriptor access and dirty flags. -/
open IsaWitness.Release.Export.FlagSteps (FlagStep rawMemOf)
@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Std.Translate
set_option autoImplicit false

/-- Stronger AF-only specialization: bit 7 (`AP[2]`) is also unchanged (holds for all
fetch/load/LDP updates where `acc.write = false`). -/
def AFOnlyFlagStep (ee : Bool) (m₁ m₂ : Std.ExtHashMap Nat (BitVec 8)) : Prop :=
  FlagStep ee m₁ m₂ ∧
  ∀ a, a % 8 = 0 →
    (readDesc (rawMemOf m₂) ee a).toNat.testBit 7 =
      (readDesc (rawMemOf m₁) ee a).toNat.testBit 7

end CertiFFI.Card.Rules.Release.TwoRun
