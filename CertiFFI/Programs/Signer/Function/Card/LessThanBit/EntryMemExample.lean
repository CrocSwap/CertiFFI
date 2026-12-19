/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryMem
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessMStart
import CertiFFI.Card.Rules.Release.Export.SveV1Closed

/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryMemExample (D2592 M -> T7 joint witness)

Concrete joint occupancy on `LtbSealWitnessM.stS` (shared state with F/R/T per runtime-arch
`cb32` and linecert-fam `cbb3`):
- `rdd_stM`, `leafObj_stM`, and `residentX_stM` all hold at `LtbSealWitnessM.stS`.
- Concrete denied-execute negative control `stMUxn`: mutates PA `0x3006` (bit 54 UXN of the L3
  page-table descriptor) on `LtbSealWitnessM.stS`, proving jointly that code byte `0x80` IS
  EL0-readable (`(el0ReadByte? stMUxn 0x80#64).isSome = true`), IS NOT EL0-fetchable
  (`el0FetchPA? stMUxn 0x80#64 = none`), and refutes `ResidentX 0x80#64 0#64 0#64 stMUxn`.
-/

public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
set_option autoImplicit false

private theorem objVA_M (i : Nat) (_hi : i < 32) :
    (0#64 : BitVec 64) + 8 + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + i) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

private theorem objVB_M (i : Nat) (_hi : i < 32) :
    (0x20#64 : BitVec 64) + 8 + BitVec.ofNat 64 i = BitVec.ofNat 64 (0x28 + i) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

private theorem codeVA_M (j : Nat) (_hj : j < 140) :
    (0x80#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (0x80 + j) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- Joint occupancy (M4) at `LtbSealWitnessM.stS`: `ReadDescDisjoint (seeReset stS)`. -/
theorem rdd_stM :
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset LtbSealWitnessM.stS) := by
  rw [LtbSealWitnessM.seeReset_stS]
  exact LtbSealWitnessM.readDescDisjoint

/-- Joint occupancy (M3) at `LtbSealWitnessM.stS`: `NormalLeaf` on all 32 bytes of object A/B. -/
theorem leafObj_stM :
    ∀ i < 32, (el0ReadByte? (seeReset LtbSealWitnessM.stS) (0#64 + 8 + BitVec.ofNat 64 i)).isSome →
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset LtbSealWitnessM.stS)
        (0#64 + 8 + BitVec.ofNat 64 i) := by
  intro i hi _
  rw [LtbSealWitnessM.seeReset_stS, objVA_M i hi]
  exact LtbSealWitnessM.normalLeaf (8 + i) (by omega)

/-- Joint occupancy (M5) at `LtbSealWitnessM.stS`: `ResidentX 0x80#64 0#64 0#64 stS`. -/
theorem residentX_stM : ResidentX 0x80#64 0#64 0#64 LtbSealWitnessM.stS :=
  residentX_of_pointwise
    (fun j hj => by rw [codeVA_M j hj, (LtbSealWitnessM.readByte (0x80 + j) (by omega)).1]; rfl)
    (fun i hi => by rw [objVA_M i hi, (LtbSealWitnessM.readByte (8 + i) (by omega)).1]; rfl)
    (fun i hi => by rw [objVA_M i hi, (LtbSealWitnessM.readByte (8 + i) (by omega)).1]; rfl)
    (fun j hj => by rw [codeVA_M j hj]; exact (LtbSealWitnessM.readByte (0x80 + j) (by omega)).2)

/-- Joint distinct-operand occupancy (M3/M5) at `LtbSealWitnessM.stS`: `pa = 0#64 ≠ pb = 0x20#64`
with disjoint 32-byte object intervals `[8, 40)` and `[40, 72)`, proving `leafB` on `pb` and
`ResidentX 0x80#64 0#64 0x20#64 stS`. -/
theorem leafB_stM_distinct :
    ∀ i < 32, (el0ReadByte? (seeReset LtbSealWitnessM.stS) (0x20#64 + 8 + BitVec.ofNat 64 i)).isSome →
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset LtbSealWitnessM.stS)
        (0x20#64 + 8 + BitVec.ofNat 64 i) := by
  intro i hi _
  rw [LtbSealWitnessM.seeReset_stS, objVB_M i hi]
  exact LtbSealWitnessM.normalLeaf (0x28 + i) (by omega)

theorem residentX_stM_distinct :
    (0#64 : BitVec 64) ≠ 0x20#64 ∧ ResidentX 0x80#64 0#64 0x20#64 LtbSealWitnessM.stS :=
  ⟨by decide, residentX_of_pointwise
    (fun j hj => by rw [codeVA_M j hj, (LtbSealWitnessM.readByte (0x80 + j) (by omega)).1]; rfl)
    (fun i hi => by rw [objVA_M i hi, (LtbSealWitnessM.readByte (8 + i) (by omega)).1]; rfl)
    (fun i hi => by rw [objVB_M i hi, (LtbSealWitnessM.readByte (0x28 + i) (by omega)).1]; rfl)
    (fun j hj => by rw [codeVA_M j hj]; exact (LtbSealWitnessM.readByte (0x80 + j) (by omega)).2)⟩

/-- Concrete denied-execute mutation of `LtbSealWitnessM.stS`: sets UXN (bit 54) in the L3 leaf
descriptor at PA `0x3006`, keeping the code page present and EL0-readable while denying fetch. -/
private def byteCUxn (x : Nat) : BitVec 8 :=
  if x == 0x3006 then LtbSealWitnessM.byteC 0x3006 ||| 0x40#8 else LtbSealWitnessM.byteC x

private def stMUxn : State :=
  { LtbSealWitnessM.stS with
    mem := LtbSealWitnessM.stS.mem.insert 0x3006 (LtbSealWitnessM.byteC 0x3006 ||| 0x40#8) }

private theorem memOf_stMUxn : memOf stMUxn = byteCUxn := by
  funext x
  unfold memOf stMUxn byteCUxn
  change (LtbSealWitnessM.stS.mem.insert 0x3006 (LtbSealWitnessM.byteC 0x3006 ||| 0x40#8)).getD x 0#8 = _
  rw [Std.ExtHashMap.getD_insert]
  by_cases hx : x = 0x3006
  · subst hx; simp
  · have hne : (0x3006 == x) = false := beq_false_of_ne (Ne.symm hx)
    have hne2 : (x == 0x3006) = false := beq_false_of_ne hx
    simp [hne, hne2]
    exact congrFun LtbSealWitnessM.mem x

private theorem cfgAt_stMUxn_80 : cfgAt stMUxn 0x80#64 = cfgAt LtbSealWitnessM.stS 0#64 := by
  have hregs : cfgAt stMUxn 0x80#64 = cfgAt LtbSealWitnessM.stS 0x80#64 :=
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
      (hMF := CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch)
      LtbSealWitnessM.stS stMUxn 0x80#64 rfl
  exact hregs.trans (LtbSealWitnessM.cfgAt_low 0x80 (by omega))

private def checkUxnReadAndNoFetch : Bool :=
  match cfgAt LtbSealWitnessM.stS 0#64 with
  | none => false
  | some c =>
    (match okResult (translate c byteCUxn ⟨false, true, false, true⟩ 0x80#64) with
     | some (pa, u) => !isMMIO pa && pa == 0x20080 && u.isNone
     | none => false) &&
    (okResult (translate c byteCUxn ⟨true, false, false, true⟩ 0x80#64)).isNone

private theorem checkUxnReadAndNoFetch_true : checkUxnReadAndNoFetch = true := by decide +kernel

/-- **Concrete joint readable + denied-X negative control (M5)**: at `stMUxn`, code byte `0x80`
is present and EL0-readable, yet EL0 instruction fetch is denied (`none`), refuting
`ResidentX 0x80#64 0#64 0#64 stMUxn`. -/
theorem residentX_denied_exec_joint_witness :
    ∃ s : State,
      (el0ReadByte? s 0x80#64).isSome = true ∧
      el0FetchPA? s 0x80#64 = none ∧
      ¬ ResidentX 0x80#64 0#64 0#64 s := by
  have hnf : el0FetchPA? stMUxn 0x80#64 = none := by
    have h := checkUxnReadAndNoFetch_true
    unfold checkUxnReadAndNoFetch at h
    unfold el0FetchPA?
    rw [cfgAt_stMUxn_80, memOf_stMUxn]
    cases hc : cfgAt LtbSealWitnessM.stS 0#64 with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Bool.and_eq_true] at h
      have hnone := Option.isNone_iff_eq_none.mp h.2
      simp [hnone]
  refine ⟨stMUxn, ?_, hnf, ?_⟩
  · have h := checkUxnReadAndNoFetch_true
    unfold checkUxnReadAndNoFetch at h
    unfold el0ReadByte?
    rw [cfgAt_stMUxn_80, memOf_stMUxn]
    cases hc : cfgAt LtbSealWitnessM.stS 0#64 with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Bool.and_eq_true] at h
      obtain ⟨hread, _⟩ := h
      cases hok : okResult (translate c byteCUxn ⟨false, true, false, true⟩ 0x80#64) with
      | none => simp [hok] at hread
      | some pu =>
        rcases pu with ⟨pa, u⟩
        simp only [hok, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Option.isNone_iff_eq_none] at hread
        obtain ⟨⟨hmmio, rfl⟩, rfl⟩ := hread
        have hmem : stMUxn.mem.get? 0x20080 = LtbSealWitnessM.stS.mem.get? 0x20080 := by
          unfold stMUxn
          change (LtbSealWitnessM.stS.mem.insert 0x3006 _)[0x20080]? = _
          rw [Std.ExtHashMap.getElem?_insert]
          simp
        have hbk : (LtbSealWitnessM.stS.mem.get? 0x20080).isSome = true :=
          (LtbSealWitnessM.backed 0x20080 (by omega)).1
        simp only [bind, Option.bind, hok, hmmio, Bool.not_false, IsaWitness.Std.Translate.need,
          applyUpdate, ↓reduceIte]
        rw [hmem]
        exact hbk
  · intro hres
    have hsome := hres.2 0 (by decide)
    simp only [show (0x80#64 : BitVec 64) + BitVec.ofNat 64 0 = 0x80#64 from rfl, hnf] at hsome
    cases hsome

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
