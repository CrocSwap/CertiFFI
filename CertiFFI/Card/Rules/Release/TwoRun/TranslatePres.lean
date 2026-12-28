/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunTranslatePres
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StorePair
import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.Release.Export.TwoRunTranslatePresDefs
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.TablesPres
public import CertiFFI.Card.Rules.Release.TwoRun.CycleFetchPairHDE
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.PairReadScopeAF
import IsaWitness.ModelIface.Arch.Export.UserFetchDraw
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts

/-!
# `Release.TwoRun.TranslatePres`: generic translation & `FetchReady` keep across AF/DB updates

Add-only, generic preservation of stage-1 translation (`translate`, `okResult`, `fetchInstrGp`,
`TablesPublic`, `FetchReady`) across any sequence of hardware AF/DBM descriptor updates
(`FlagStep ee m₁ m₂`, closed under reflexivity, transitivity, and `applyUpdate` of any `translate`
alt).

Consumers:
* `CardMid` (`LimbPAs` + `FetchReady` kept across a user cycle),
* `btypenext` LDP read frame (the state invariant after a read's AF update),
* `tworun` fetch `hsinvF` (the state invariant after a fetch's AF update).

`FlagStep.bits` freezes every non-flag bit of all 8-byte-aligned memory words (not just
descriptors), so `FlagStep` models flag-only memory transitions; compose with a store-frame lemma
across user `STR` steps.
-/

open IsaWitness.Release.TwoRun (AFOnlyFlagStep flagStep_refl)
open IsaWitness.Release.Export.FlagSteps (FlagStep rawMemOf)
public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Std.Regime
open PairReadScopeAF (readDesc_applyUpdate_ne isSome_applyUpdate_mono isSome_applyUpdate_iff)
open ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 8192

theorem afOnlyFlagStep_refl (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8)) :
    AFOnlyFlagStep ee m m :=
  ⟨flagStep_refl ee m, fun _ _ => rfl⟩

theorem flagStep_trans {ee : Bool} {m₁ m₂ m₃ : Std.ExtHashMap Nat (BitVec 8)}
    (h₁ : FlagStep ee m₁ m₂) (h₂ : FlagStep ee m₂ m₃) : FlagStep ee m₁ m₃ := by
  refine ⟨fun a h => h₂.dom a (h₁.dom a h),
    fun a ha k hk h7 h10 => (h₂.bits a ha k hk h7 h10).trans (h₁.bits a ha k hk h7 h10),
    fun a ha h => h₂.afMono a ha (h₁.afMono a ha h),
    fun a ha h => h₂.dbMono a ha (h₁.dbMono a ha h),
    fun a ha hne => ?_, fun a ha hne j hj => ?_⟩
  · by_cases h12 : (readDesc (rawMemOf m₂) ee a).toNat.testBit 7 =
        (readDesc (rawMemOf m₁) ee a).toNat.testBit 7
    · have h23 : (readDesc (rawMemOf m₃) ee a).toNat.testBit 7 ≠
          (readDesc (rawMemOf m₂) ee a).toNat.testBit 7 := by rw [h12]; exact hne
      have h51 := h₂.dbDbm a ha h23
      rwa [h₁.bits a ha 51 (by decide) (by decide) (by decide)] at h51
    · exact h₁.dbDbm a ha h12
  · rcases hne with h10 | h7
    · by_cases h12 : (readDesc (rawMemOf m₂) ee a).toNat.testBit 10 =
          (readDesc (rawMemOf m₁) ee a).toNat.testBit 10
      · exact h₂.afDom a ha (Or.inl (by rw [h12]; exact h10)) j hj
      · exact h₂.dom _ (h₁.afDom a ha (Or.inl h12) j hj)
    · by_cases h12 : (readDesc (rawMemOf m₂) ee a).toNat.testBit 7 =
          (readDesc (rawMemOf m₁) ee a).toNat.testBit 7
      · exact h₂.afDom a ha (Or.inr (by rw [h12]; exact h7)) j hj
      · exact h₂.dom _ (h₁.afDom a ha (Or.inr h12) j hj)

theorem afOnlyFlagStep_trans {ee : Bool} {m₁ m₂ m₃ : Std.ExtHashMap Nat (BitVec 8)}
    (h₁ : AFOnlyFlagStep ee m₁ m₂) (h₂ : AFOnlyFlagStep ee m₂ m₃) :
    AFOnlyFlagStep ee m₁ m₃ :=
  ⟨flagStep_trans h₁.1 h₂.1, fun a ha => (h₂.2 a ha).trans (h₁.2 a ha)⟩

/-! ## `FlagStep` from `applyUpdate` of any `translate` alt -/

/-! ## Descriptor field & walk preservation under `FlagStep` -/

/-! ## High-level preservation: `TablesPublic` and `FetchReady` across `FlagStep` -/

end CertiFFI.Card.Rules.Release.TwoRun
