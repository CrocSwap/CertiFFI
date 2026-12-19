/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.CardP1SealDefs
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2Start
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2Sys
public import CertiFFI.Card.Rules.Release.Export.OsMaintainedSeeReset
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step

/-!
# `Release.Export.D2049.CardP1Seal`: D2049 witnesses, card-interface rows at the seal state

Joint non-vacuity witnesses (C17) for the P1 card-interface rows of `LtbSealWitnessR2`
(and its `Start` / `Sys` parts) and `OsMaintainedSeeReset`, at the real seal witness state
`LtbSealWitnessR2.stS` (the W11 tables with the seal code page at VA 0x80):
* the range rows take a point of the range (and, for `backed`, one of each side's ranges is
  exercised by `backed_table_witness`);
* `layout` / `readsBacked` take VA 0, its real configuration, and a real walk read of it;
* `osMaintained_seeReset` takes `stS` with its maintained-OS, big-endian-check, user-context and
  Non-secure facts.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.CardP1Seal
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2

/-- `backed`: a table-page address (`0x100`, below `0x4000`). -/
theorem backed_witness : ∃ x : Nat, x < 16384 ∨ (131072 ≤ x ∧ x < 135168) :=
  ⟨0x100, .inl (by decide)⟩

/-- The other side of `backed`'s range: a code-page address (`0x20080`). -/
theorem backed_code_witness : ∃ x : Nat, x < 16384 ∨ (131072 ≤ x ∧ x < 135168) :=
  ⟨0x20080, .inr ⟨by decide, by decide⟩⟩

/-- `byteC_tables`: a table byte (`0x100`). -/
theorem byteC_tables_witness : ∃ x : Nat, x < 131072 := ⟨0x100, by decide⟩

/-- `cfgAt_low`: the entry VA `0x80`. -/
theorem cfgAt_low_witness : ∃ i : Nat, i < 384 := ⟨0x80, by decide⟩

/-- `readByte`: the entry VA `0x80`. -/
theorem readByte_witness : ∃ i : Nat, i < 384 := ⟨0x80, by decide⟩

/-- `normalLeaf`: the entry VA `0x80`. -/
theorem normalLeaf_witness : ∃ i : Nat, i < 384 := ⟨0x80, by decide⟩

/-- `stS` translates every VA (`LtbSealWitnessR2Sys.total`). -/
private theorem cfg0 : ∃ c : Cfg, cfgAt stS 0#64 = some c :=
  Option.isSome_iff_exists.mp (total 0#64)

/-- `layout`: VA 0 and its real configuration. -/
theorem layout_witness : ∃ (va : BitVec 64) (c : Cfg), cfgAt stS va = some c :=
  ⟨0#64, cfg0⟩

/-- The walk of VA 0 at `stS` reads descriptors (its read list is not empty). -/
private theorem reads0 :
    (cfgAt stS 0#64).map (fun c => (translate c byteC rdAcc 0#64).reads.isEmpty) = some false := by
  decide +kernel

/-- `readsBacked`: VA 0, its configuration, the data read access, a real walk read, and `i = 0`. -/
theorem readsBacked_witness :
    ∃ (va : BitVec 64) (c : Cfg), cfgAt stS va = some c ∧
      ∃ (acc : Access) (a : Nat), a ∈ (translate c (memOf stS) acc va).reads ∧
        ∃ i : Nat, i < 8 := by
  obtain ⟨c, hc⟩ := cfg0
  have h := reads0
  rw [hc] at h
  simp only [Option.map_some, Option.some.injEq, List.isEmpty_eq_false_iff] at h
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ h
  exact ⟨0#64, c, hc, rdAcc, a, by rw [mem]; exact ha, 0, by decide⟩

/-- `osMaintained_seeReset`: `stS` (maintained OS, EL0 AArch64 with AArch64 EL0, user context,
Non-secure). -/
theorem osMaintained_seeReset_witness :
    ∃ s : State, IsaWitness.Std.Release.OsMaintainedPremises s ∧
      IsaWitness.Std.LdstKit.BigEnd.bigEndPre s.regs ∧ IsaWitness.Std.Debug.UserCtx s ∧
      NonSecureCycle s.regs :=
  ⟨stS, maintained, ⟨el, rfl, chip.noAArch32Above, chip.aa64el0⟩,
    ⟨rfl, rfl, chip.noAArch32Above, chip.securityEncoding, chip.aa64el0, census.pmuCounters⟩,
    chip.nonSecure⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.CardP1Seal
