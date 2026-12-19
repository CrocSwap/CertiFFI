/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit29b
public import CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessR2Start

/-!
# `Release.Export.D2049.SvebKit30`: joint witnesses of `SvebCodeLeaf` (D2376 3c-2, sve-b)

* `codeLeafOK_of_code` at the REAL sealed entry state `LtbSealWitnessR2.stS` (the card at VA
  `0x80`, the state phasec's `WitnessR.stR` is): every line word's bytes EL0-readable and
  fetchable (`LtbSealWitnessR2.readByte`) and its `readDescDisjoint` (reviewer-2: the entry from
  the code image at the launch-or-seal state). `codeLeafOK_stR` is the conclusion there, and
  `fetch0_stR` records that word 0's fetch succeeds, so the successful branch is exercised.
* `codeLeafOK_of_taken` on SvebKit29b's NON-reflexive run `sC → IscSealWitness.stS` (the hardware
  AF update of the fetch leaf), configuration kept (`cfg_sC`), with `CodeLeafOK 0 sC` checked by
  kernel evaluation of the 35 fetch translations (`line_chk`) and presence from `stS`'s RAM.

The two witnesses are at different states and bases (0x80 at the sealed state, 0 on the AF run):
two separate witnesses, not one run (reviewer-2 LOW-1).
-/

@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit30
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit6 (fa c0 c0_eq)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit29 (mClr)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit29b (sC memC cfg_sC get_sC takenC)

/-! ### Entry at the sealed state -/

private theorem va_k (j k : Nat) (_hj : j < 35) (_hk : k < 4) :
    lineVA 0x80#64 j + BitVec.ofNat 64 k = BitVec.ofNat 64 (0x80 + (4 * j + k)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [lineVA, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Every line word's 4 bytes at the sealed state are EL0-readable and EL0-fetchable. -/
private theorem code_stR : ∀ j, j < 35 → ∃ b0 b1 b2 b3,
    IsaWitness.Release.Export.CodeFetchView.CodeAtPC LtbSealWitnessR2.stS (lineVA 0x80#64 j)
      b0 b1 b2 b3 := by
  intro j hj
  have e0 := va_k j 0 hj (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at e0
  have e1 := va_k j 1 hj (by decide)
  have e2 := va_k j 2 hj (by decide)
  have e3 := va_k j 3 hj (by decide)
  obtain ⟨r0, f0⟩ := LtbSealWitnessR2.readByte (0x80 + (4 * j + 0)) (by omega)
  obtain ⟨r1, f1⟩ := LtbSealWitnessR2.readByte (0x80 + (4 * j + 1)) (by omega)
  obtain ⟨r2, f2⟩ := LtbSealWitnessR2.readByte (0x80 + (4 * j + 2)) (by omega)
  obtain ⟨r3, f3⟩ := LtbSealWitnessR2.readByte (0x80 + (4 * j + 3)) (by omega)
  rw [← e0] at r0 f0
  rw [← e1] at r1 f1
  rw [← e2] at r2 f2
  rw [← e3] at r3 f3
  exact ⟨_, _, _, _, r0, r1, r2, r3, f0, f1, f2, f3⟩

section Closed
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch
  CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
  IsaWitness.Std.SveV1.stepSupplier

/-- `CodeLeafOK` at the sealed entry (the conclusion `codeLeafOK_of_code` gives there). -/
theorem codeLeafOK_stR : CodeLeafOK 0x80#64 LtbSealWitnessR2.stS :=
  codeLeafOK_of_code _ _ (by decide +kernel) (by decide +kernel) code_stR
    LtbSealWitnessR2.readDescDisjoint

end Closed

/-- Word 0's fetch at the sealed state succeeds (the successful branch of `CodeLeafOK`). -/
theorem fetch0_stR : (el0FetchPA? LtbSealWitnessR2.stS (lineVA 0x80#64 0)).isSome := by
  obtain ⟨_, _, _, _, -, -, -, -, f, -⟩ := code_stR 0 (by decide)
  exact f

/-- D2049 joint witness of: SvebCodeLeaf.codeLeafOK_of_code (the real sealed entry state,
card at `0x80`). -/
theorem w_codeLeafOK_of_code : ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    IsaWitness.ModelIface.Step.StepFacts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts ∧
    ∃ (base : BitVec 64) (u : State), base.toNat % 4 = 0 ∧ base.toNat + 140 ≤ 2 ^ 55 ∧
      (∀ j, j < 35 → ∃ b0 b1 b2 b3,
        IsaWitness.Release.Export.CodeFetchView.CodeAtPC u (lineVA base j) b0 b1 b2 b3) ∧
      IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u :=
  ⟨CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch, IsaWitness.Std.SveV1.stepSupplier,
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord, 0x80#64,
    LtbSealWitnessR2.stS, by decide +kernel, by decide +kernel, code_stR,
    LtbSealWitnessR2.readDescDisjoint⟩

/-! ### Kept along the non-reflexive run `sC → stS` -/

/-- The 35 fetch translations of the line at VA `0` over `sC`'s memory: no residual, and a
successful one reaches 4 bytes of `stS`'s RAM. -/
private theorem line_chk : (List.range 35).all (fun j =>
    (translate c0 mClr fa (BitVec.ofNat 64 (4 * j))).residuals.isEmpty &&
    (okResult (translate c0 mClr fa (BitVec.ofNat 64 (4 * j)))).all
      (fun x => decide (x.1 + 4 ≤ 0x4000 ∨ (0x20000 ≤ x.1 ∧ x.1 + 4 ≤ 0x21000)))) = true := by
  decide +kernel

/-- `CodeLeafOK` for the line at VA `0` at `sC` (the run's start). -/
theorem codeLeafOK_sC : CodeLeafOK 0#64 sC := by
  intro j hj c hc
  have hv : lineVA 0#64 j = BitVec.ofNat 64 (4 * j) := BitVec.zero_add _
  rw [hv] at hc ⊢
  rw [cfg_sC, IsaWitness.Std.UserView.cfgAt_sameVARange _ _ 0#64
    (by rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow (by omega : 4 * j < 2 ^ 55)]; simp),
    c0_eq] at hc
  obtain rfl := Option.some.inj hc
  rw [memC]
  have hk := List.all_eq_true.1 line_chk j (List.mem_range.2 hj)
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hk
  obtain ⟨hr, hp⟩ := hk
  refine ⟨hr, fun pa up h i hi => ?_⟩
  rw [h] at hp
  simp only [Option.all_some, decide_eq_true_eq] at hp
  obtain ⟨b1, b2⟩ := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness.backed (pa + i) (by omega)
  refine ⟨b2, ?_⟩
  rw [get_sC]
  by_cases hx : pa + i = 0x3001
  · rw [if_pos hx]; rfl
  · rw [if_neg hx]; exact b1

/-- D2049 joint witness of: SvebCodeLeaf.codeLeafOK_of_taken (the non-reflexive run
`sC → IscSealWitness.stS`, configuration kept, `CodeLeafOK` at `sC`). -/
theorem w_codeLeafOK_of_taken : ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ∧
    ∃ (base : BitVec 64) (s e : State), TakenInv s e ∧
      (∀ j, j < 35 → cfgAt e (lineVA base j) = cfgAt s (lineVA base j)) ∧
      CodeLeafOK base s :=
  ⟨CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch,
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk,
    0#64, sC, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness.stS, takenC,
    fun _ _ => (cfg_sC _).symm, codeLeafOK_sC⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit30
