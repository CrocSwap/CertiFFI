/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKitV2Defs
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2Start
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2Sys
/-!
# IsaWitness.Release.Export.D2049.SvebKitV2: D2049 joint witnesses for `IscSealWitnessV2`

The two state-specific rows of the v2 isCanonical seal witness (Step B), as `D2049.SvebKit6` does
for v1: `layout` and `readsBacked` at `IscSealWitnessV2.stS`'s configuration. The other rows
(`backed`, `byteC_tables`, `cfgAt_low`, `readByte`, `normalLeaf`) are generic in their numeric
hypotheses and cite `D2049.SvebKit2`.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKitV2
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
set_option autoImplicit false
open IsaWitness.Std IsaWitness.Std.Translate
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2 (stS)

theorem c0_eq : cfgAt stS 0#64 = some c0 := (Option.some_get _).symm

theorem fa_reads : (translate c0 (memOf stS) fa 0#64).reads.isEmpty = false := by
  rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessV2.mem]; decide +kernel

theorem w_layout : ∃ (va : BitVec 64) (c : Cfg), cfgAt stS va = some c := ⟨0#64, c0, c0_eq⟩

theorem w_readsBacked : ∃ (va : BitVec 64) (c : Cfg), cfgAt stS va = some c ∧
    ∃ (acc : Translate.Access) (a : Nat), a ∈ (translate c (memOf stS) acc va).reads ∧
      ∃ i : Nat, i < 8 := by
  refine ⟨0#64, c0, c0_eq, fa, ?_⟩
  have h := fa_reads
  revert h
  cases (translate c0 (memOf stS) fa 0#64).reads with
  | nil => intro h; cases h
  | cons a _ => intro _; exact ⟨a, List.mem_cons_self, 0, by decide⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKitV2
