/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.Trajectory
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.StaticAvoid
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.Site
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Frame

/-!
# `DecRefV2.Words`: code-image fetch & alignment lemmas for all 46 fast-path steps (D2609 K)

Proves `pcAt_code` for all `k < 46` (`decImg` and `mfImg` fetch-backed, low, 4-byte aligned,
matching `words k`), using zero tracked image literals.
-/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false

theorem decEntry_bound : decEntry.toNat + decLen ≤ mapLimit := by decide
theorem mfEntry_bound  : mfEntry.toNat  + mfLen  ≤ mapLimit := by decide
theorem decEntry_al4   : decEntry.toNat % 4 = 0 := by decide
theorem mfEntry_al4    : mfEntry.toNat  % 4 = 0 := by decide

theorem dec_toNat {e : Ent} (hok : e.Ok) (i : Nat) (hi : i < decLen) :
    (e.b + decEntry + BitVec.ofNat 64 i).toNat = e.b.toNat + decEntry.toNat + i := by
  have hb := hok.bLo
  have hd := decEntry_bound
  have h1 : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem mf_toNat {e : Ent} (hok : e.Ok) (i : Nat) (hi : i < mfLen) :
    (e.b + mfEntry + BitVec.ofNat 64 i).toNat = e.b.toNat + mfEntry.toNat + i := by
  have hb := hok.bLo
  have hm := mfEntry_bound
  have h1 : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem codeDec_low {e : Ent} (hok : e.Ok) (i : Nat) (hi : i < decLen) :
    (e.b + decEntry + BitVec.ofNat 64 i).getLsbD 55 = false := by
  apply Push.bit55_of_lt
  rw [dec_toNat hok i hi]
  have := hok.bLo; have := decEntry_bound; omega

theorem codeMf_low {e : Ent} (hok : e.Ok) (i : Nat) (hi : i < mfLen) :
    (e.b + mfEntry + BitVec.ofNat 64 i).getLsbD 55 = false := by
  apply Push.bit55_of_lt
  rw [mf_toNat hok i hi]
  have := hok.bLo; have := mfEntry_bound; omega

/-- Every fast-path step `k < 46` decodes its 4 little-endian bytes from either `decImg`
(`idx k < 100`) or `mfImg` (`100 ≤ idx k`). -/
theorem region (k : Nat) (hk : k < fastLen) :
    (idx k < 100 ∧ 4 * idx k + 3 < decLen ∧
      CodeFetchView.codeWord (decImg (4 * idx k)) (decImg (4 * idx k + 1))
        (decImg (4 * idx k + 2)) (decImg (4 * idx k + 3)) = words k) ∨
    (100 ≤ idx k ∧ 4 * (idx k - 100) + 3 < mfLen ∧
      CodeFetchView.codeWord (mfImg (4 * (idx k - 100))) (mfImg (4 * (idx k - 100) + 1))
        (mfImg (4 * (idx k - 100) + 2)) (mfImg (4 * (idx k - 100) + 3)) = words k) :=
  match k, hk with
  | 0,  _ => by decide +kernel | 1,  _ => by decide +kernel | 2,  _ => by decide +kernel
  | 3,  _ => by decide +kernel | 4,  _ => by decide +kernel | 5,  _ => by decide +kernel
  | 6,  _ => by decide +kernel | 7,  _ => by decide +kernel | 8,  _ => by decide +kernel
  | 9,  _ => by decide +kernel | 10, _ => by decide +kernel | 11, _ => by decide +kernel
  | 12, _ => by decide +kernel | 13, _ => by decide +kernel | 14, _ => by decide +kernel
  | 15, _ => by decide +kernel | 16, _ => by decide +kernel | 17, _ => by decide +kernel
  | 18, _ => by decide +kernel | 19, _ => by decide +kernel | 20, _ => by decide +kernel
  | 21, _ => by decide +kernel | 22, _ => by decide +kernel | 23, _ => by decide +kernel
  | 24, _ => by decide +kernel | 25, _ => by decide +kernel | 26, _ => by decide +kernel
  | 27, _ => by decide +kernel | 28, _ => by decide +kernel | 29, _ => by decide +kernel
  | 30, _ => by decide +kernel | 31, _ => by decide +kernel | 32, _ => by decide +kernel
  | 33, _ => by decide +kernel | 34, _ => by decide +kernel | 35, _ => by decide +kernel
  | 36, _ => by decide +kernel | 37, _ => by decide +kernel | 38, _ => by decide +kernel
  | 39, _ => by decide +kernel | 40, _ => by decide +kernel | 41, _ => by decide +kernel
  | 42, _ => by decide +kernel | 43, _ => by decide +kernel | 44, _ => by decide +kernel
  | 45, _ => by decide +kernel
  | k + 46, hk => by simp only [fastLen] at hk; omega

/-- At every fast-path step `k < 46`, `e.pcAt k` is fetch-backed, low, 4-byte aligned, and
holds `words k` in `seeReset u`. -/
theorem pcAt_code {e : Ent} (hok : e.Ok) {s0 u : State} {m : Nat} (hInv : Inv e s0 m u)
    (k : Nat) (hk : k < fastLen) :
    ∃ e0 e1 e2 e3 : BitVec 8, CodeFetchView.codeWord e0 e1 e2 e3 = words k ∧
      CodeFetchView.CodeAtPC (seeReset u) (e.pcAt k) e0 e1 e2 e3 ∧
      Step.FetchBacked (seeReset u) (e.pcAt k) ∧ (e.pcAt k).getLsbD 55 = false ∧
      (e.pcAt k).toNat % 4 = 0 := by
  have hba := hok.bAl
  rcases region k hk with ⟨h100, hl, hw⟩ | ⟨h100, hl, hw⟩
  · have hp : e.pcAt k = e.b + decEntry + BitVec.ofNat 64 (4 * idx k) := by
      simp only [Ent.pcAt, hk, ↓reduceIte, pcOf, h100, BitVec.add_assoc]
    have hal : (e.pcAt k).toNat % 4 = 0 := by
      rw [hp, dec_toNat hok _ (by omega)]
      have := decEntry_al4; omega
    refine ⟨_, _, _, _, hw, ?_, ?_, ?_, hal⟩
    · rw [hp]; exact hInv.codeDec.codeAt hl
    · rw [hp]; exact hInv.codeDec.backed (by omega)
    · rw [hp]; exact codeDec_low hok _ (by omega)
  · have hp : e.pcAt k = e.b + mfEntry + BitVec.ofNat 64 (4 * (idx k - 100)) := by
      have hn : ¬ idx k < 100 := by omega
      simp only [Ent.pcAt, hk, ↓reduceIte, pcOf, hn, BitVec.add_assoc]
    have hal : (e.pcAt k).toNat % 4 = 0 := by
      rw [hp, mf_toNat hok _ (by omega)]
      have := mfEntry_al4; omega
    refine ⟨_, _, _, _, hw, ?_, ?_, ?_, hal⟩
    · rw [hp]; exact hInv.codeMf.codeAt hl
    · rw [hp]; exact hInv.codeMf.backed (by omega)
    · rw [hp]; exact codeMf_low hok _ (by omega)

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
