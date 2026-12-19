/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit29

/-!
# `Release.Export.D2049.SvebKit29w`: the D2049 witness of `fetch_leaf_step` (D2376 3c-1)

Split from `SvebKit29` for rwcheck C4. The descriptor step is the hardware AF update of the fetch
leaf, `mClr → byteC` (`SvebKit29`): every descriptor the walk over `mClr` reads is unchanged except
the leaf (`clr_reads`), which gains AF (`SvebKit29.clr_leaf`). That the step is real and the walk
succeeds is `SvebKit29a`.
-/

@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit29w
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit6 (fa c0 descStep_refl)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit29 (leafA mClr ha0 clr_res clr_leaf)

theorem clr_reads : ((translate c0 mClr fa 0#64).reads.all fun y =>
    y == leafA || readDesc mClr c0.ee y == readDesc CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness.byteC
      c0.ee y) = true := by decide +kernel

/-- Setting AF is a `DescStep` when hardware AF is on. -/
private theorem descStep_setAF (c : Cfg) (d : BitVec 64) (hha : c.ha = true) :
    DescStep c d (d ||| (1#64 <<< 10)) := by
  have e : (1#64 <<< 10).toNat = 2 ^ 10 := by decide
  have tb : ∀ k,
      (d ||| (1#64 <<< 10)).toNat.testBit k = (d.toNat.testBit k || decide (10 = k)) := by
    intro k
    rw [BitVec.toNat_or, Nat.testBit_or, e, Nat.testBit_two_pow]
  refine ⟨fun k h7 h10 => ?_, fun _ => ?_, fun h => ?_, .inr ?_⟩
  · rw [tb]; simp [Ne.symm h10]
  · rw [tb]; simp
  · rw [hha] at h; cases h
  · rw [tb]; simp

/-- D2049 joint witness of: SvebFetchLeaf.fetch_leaf_step (a real AF step on the fetch leaf:
`mClr` to `stS`'s memory; the walk reaches the leaf and succeeds, with no residual). -/
theorem w_fetch_leaf_step : ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ∧
    ∃ (c : Cfg) (m m' : Nat → BitVec 8) (va : BitVec 64),
      (∀ y : Nat, y ∈ (translate c m ⟨true, false, false, true⟩ va).reads →
        DescStep c (readDesc m c.ee y) (readDesc m' c.ee y)) ∧
      (translate c m ⟨true, false, false, true⟩ va).residuals = [] := by
  refine ⟨CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch,
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk,
    c0, mClr, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness.byteC, 0#64, fun y hy => ?_, clr_res⟩
  have h := List.all_eq_true.1 clr_reads y hy
  rcases Bool.or_eq_true_iff.1 h with h | h
  · rw [beq_iff_eq.1 h, clr_leaf]; exact descStep_setAF c0 _ ha0
  · rw [beq_iff_eq.1 h]; exact descStep_refl _ _

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit29w
