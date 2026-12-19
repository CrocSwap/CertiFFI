/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferLayout
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVSystem
public import CertiFFI.Card.Rules.Release.Export.LineCert.FetchReadyOfReady
public import CertiFFI.Card.Rules.Release.Export.OsMaintainedSeeReset

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Release.TwoRun
set_option autoImplicit false

/-- Truncating a run of one bits keeps the lower bits set. -/
private theorem ones (a b : Nat) (h : a ≤ b) :
    (2 ^ b - 1) % 2 ^ a = 2 ^ a - 1 := by
  have small := Nat.mod_lt (2 ^ b - 1) (Nat.two_pow_pos a)
  have zero : ((2 ^ b - 1) % 2 ^ a + 1) % 2 ^ a = 0 := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.two_pow_pos b),
      Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 h)]
  by_cases lt : (2 ^ b - 1) % 2 ^ a + 1 < 2 ^ a
  · rw [Nat.mod_eq_of_lt lt] at zero
    omega
  · omega

/-- With the exact two-operand label the card's read/descriptor separation
also covers every table byte at fetch. The walk may fail after reading it.
A TBID fetch can check more upper bits than a data read, never fewer. -/
theorem operand_tables {s : State} {base pa pb : BitVec 64}
    (entry : CardEntryS base pa pb s) :
    TablesPublic (fun p => ¬ operandPAs s pa pb p)
      { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none } := by
  rintro va c acc cfg a rd i hi ⟨o, _, n, _, read⟩
  rw [LineCert.FetchReadyOfReady.cfgAt_fetchInstrRegs_none] at cfg
  have mem : memOf (seeReset s) = memOf s := rfl
  have hpa : el0ReadPA? (seeReset s) (o + 8#64 + BitVec.ofNat 64 n) = some (a + i) := by
    simpa only [el0ReadPA?, cfgAt_seeReset, mem] using read
  refine entry.rdd _ va c (a + i) (by rwa [cfgAt_seeReset]) hpa a ?_ i hi rfl
  change a ∈ (translate c (memOf s) acc va).reads at rd
  rw [mem]
  let data : Access := ⟨false, true, false, true⟩
  change a ∈ (translate c (memOf s) data va).reads
  unfold translate at rd ⊢
  split at rd
  · cases rd
  rename_i walked
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at walked
  have valid : c.vaOutOfRange data va = false := by
    have top : c.addrTop data ≤ c.addrTop acc := by
      simp only [Cfg.addrTop, data, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      split <;> split <;> omega
    have more := walked.1.2
    unfold Cfg.vaOutOfRange at more ⊢
    dsimp only at more ⊢
    split
    · rfl
    rename_i width
    rw [ite_eq_right (show ¬ c.addrTop acc < c.iaBits by omega)] at more
    have bound : c.addrTop data + 1 - c.iaBits ≤ c.addrTop acc + 1 - c.iaBits := by omega
    unfold field at more ⊢
    rw [← Nat.mod_mod_of_dvd (va.toNat >>> c.iaBits) (Nat.pow_dvd_pow 2 bound)]
    cases sign : upperHalf va <;>
      simp only [sign, Bool.false_eq_true, ↓reduceIte, bne_eq_false_iff_eq] at more ⊢
    · rw [more, Nat.zero_mod]
    · rw [more, ones _ _ bound]
  simp only [walked.1.1, valid, walked.2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  cases h : c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {} with
  | mk rs w =>
    rw [h] at rd
    cases w <;> exact rd

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
