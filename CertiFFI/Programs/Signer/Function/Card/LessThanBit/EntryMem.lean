/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVSystem
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVResident

/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryMem (D2592 M3/M4/M5 -> T7)

Pointwise memory/mapping/residency lemmas for `CardEntryS` (`rdd`, `leafA`, `leafB`) and
`ResidentX`, plus negative controls:
- `rdd_refuted_by_one_byte_overlap` (1-byte PA overlap between a readable byte and a walk
  descriptor read)
- `leaf_refuted_by_device` (Device leaf at an object byte)
- `residentX_refuted_by_missing_last_code_byte` (missing `base + 139`)
- `residentX_refuted_by_denied_exec_on_readable_code` (present readable code page with denied X)
- `residentX_refuted_by_missing_objB_byte` (distinct second object `pb` missing a byte)

OSW `v0.4` adapters (`ReadDescDisj`, `NormalLeaf`, `SealResidency`, `Mapping.AtState`) layer
directly onto these pointwise lemmas once the repin lands.
-/

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
set_option autoImplicit false

/-- **M4 (`B33.rdd`)**: pointwise `ReadDescDisjoint (seeReset s)` from walk/read PA disjointness
across all readable aliases and all configured walk VAs (including faulting walks). -/
theorem rdd_of_pointwise {s : State}
    (h : ∀ x pa, el0ReadPA? (seeReset s) x = some pa →
      ∀ y c, cfgAt (seeReset s) y = some c →
        ∀ acc : Access, ∀ a ∈ (translate c (memOf (seeReset s)) acc y).reads, ∀ i < 8,
          pa ≠ a + i) :
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s) :=
  fun x y c pa hc hpa a ha i hi => h x pa hpa y c hc ⟨false, true, false, true⟩ a ha i hi

/-- Negative control (M4): a single-byte PA overlap (`pa = a + i` for `i < 8`) between an
EL0-readable byte and a page-table walk descriptor read refutes `ReadDescDisjoint (seeReset s)`. -/
theorem rdd_refuted_by_one_byte_overlap {s : State} {x y : BitVec 64} {pa a i : Nat}
    {c : Cfg}
    (hpa : el0ReadPA? (seeReset s) x = some pa)
    (hc : cfgAt (seeReset s) y = some c)
    (ha : a ∈ (translate c (memOf (seeReset s)) ⟨false, true, false, true⟩ y).reads)
    (hi : i < 8) (hov : pa = a + i) :
    ¬ IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s) :=
  fun hrdd => hrdd x y c pa hc hpa a ha i hi hov

/-- **M3 (`B33.leafA` / `B33.leafB`)**: pointwise `NormalLeaf` over all 32 bytes `[p + 8, p + 40)`
whenever EL0-readable at `seeReset s`. -/
theorem leafObj_of_pointwise {p : BitVec 64} {s : State}
    (h : ∀ i < 32, (el0ReadByte? (seeReset s) (p + 8 + BitVec.ofNat 64 i)).isSome →
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (p + 8 + BitVec.ofNat 64 i)) :
    ∀ i < 32, (el0ReadByte? (seeReset s) (p + 8 + BitVec.ofNat 64 i)).isSome →
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (p + 8 + BitVec.ofNat 64 i) :=
  h

/-- Negative control (M3): a Device-memory leaf at any readable object byte `p + 8 + i` (`i < 32`)
refutes the `leafA`/`leafB` obligation. -/
theorem leafObj_refuted_by_device {p : BitVec 64} {s : State} {i : Nat} (hi : i < 32)
    (hr : (el0ReadByte? (seeReset s) (p + 8 + BitVec.ofNat 64 i)).isSome)
    {c : Cfg} (hc : cfgAt (seeReset s) (p + 8 + BitVec.ofNat 64 i) = some c)
    {level a : Nat} {d : BitVec 64} {t : TablePerms}
    (hleaf : (translate c (memOf (seeReset s)) ⟨false, true, false, true⟩
      (p + 8 + BitVec.ofNat 64 i)).leaf = some (level, a, d, t))
    (hdev : (c.attrs ⟨false, true, false, true⟩ d.toNat).device = true) :
    ¬ (∀ i < 32, (el0ReadByte? (seeReset s) (p + 8 + BitVec.ofNat 64 i)).isSome →
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (p + 8 + BitVec.ofNat 64 i)) := by
  intro hall
  have hnorm := hall i hi hr c hc level a d t hleaf
  rw [hdev] at hnorm
  cases hnorm

/-- **M5 / M7 (`B33.ResidentX`)**: pointwise `ResidentX base pa pb s` from separate read
residency on code `[base, base + 140)` and both objects `pa`, `pb` plus fetch residency on code. -/
theorem residentX_of_pointwise {base pa pb : BitVec 64} {s : State}
    (hcodeR : ∀ j < 140, (el0ReadByte? s (base + BitVec.ofNat 64 j)).isSome)
    (hobjA : ∀ i < 32, (el0ReadByte? s (pa + 8 + BitVec.ofNat 64 i)).isSome)
    (hobjB : ∀ i < 32, (el0ReadByte? s (pb + 8 + BitVec.ofNat 64 i)).isSome)
    (hcodeX : ∀ j < 140, (el0FetchPA? s (base + BitVec.ofNat 64 j)).isSome) :
    ResidentX base pa pb s := by
  refine ⟨?_, hcodeX⟩
  rintro va (⟨j, hj, rfl⟩ | ⟨i, hi, rfl | rfl⟩)
  · exact hcodeR j hj
  · exact hobjA i hi
  · exact hobjB i hi

/-- Negative control (M5): a missing last code byte (`base + 139`) refutes `ResidentX`. -/
theorem residentX_refuted_by_missing_last_code_byte {base pa pb : BitVec 64} {s : State}
    (hnone : el0FetchPA? s (base + BitVec.ofNat 64 139) = none) :
    ¬ ResidentX base pa pb s := by
  intro hres
  have hsome := hres.2 139 (by decide)
  rw [hnone] at hsome
  cases hsome

/-- Negative control (M5): a present, readable code byte with denied execute permission
(`el0ReadByte?` is `some` but `el0FetchPA?` is `none`) still refutes `ResidentX`. -/
theorem residentX_refuted_by_denied_exec_on_readable_code {base pa pb : BitVec 64} {s : State}
    {j : Nat} (hj : j < 140)
    (_hread : (el0ReadByte? s (base + BitVec.ofNat 64 j)).isSome)
    (hnoexec : el0FetchPA? s (base + BitVec.ofNat 64 j) = none) :
    ¬ ResidentX base pa pb s := by
  intro hres
  have hsome := hres.2 j hj
  rw [hnoexec] at hsome
  cases hsome

/-- Negative control (M5): an unmapped byte in the second object `pb` (`pb + 8 + i`) refutes
`ResidentX`, even when `pa` and all code bytes are resident. -/
theorem residentX_refuted_by_missing_objB_byte {base pa pb : BitVec 64} {s : State}
    {i : Nat} (hi : i < 32)
    (hnone : el0ReadByte? s (pb + 8 + BitVec.ofNat 64 i) = none) :
    ¬ ResidentX base pa pb s := by
  intro hres
  have hsome := hres.1 (pb + 8 + BitVec.ofNat 64 i) (.inr ⟨i, hi, .inr rfl⟩)
  rw [hnone] at hsome
  cases hsome

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
