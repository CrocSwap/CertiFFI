/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit30
public import CertiFFI.Card.Rules.Release.Export.SvebNextR

/-!
# `Release.Export.D2049.SvebKit31`: joint witnesses of `SvebNextR` (D2376 3c-3, sve-b)

Both at the REAL sealed entry state `LtbSealWitnessR2.stS` (the card at VA `0x80`, PC `0x80`,
line word `0`), as `SvebKit30`:

* `fetchWord_eq_of_reads`: the 4 read hypotheses hold there (each byte at `0x80 + i` is
  readable with its page byte); `fetch_stR`: the fetch at the PC succeeds, so the conclusion's
  antecedent is exercised;
* `hcfgR_of_codeLeaf`: `CodeLeafOK 0x80` (`SvebKit30.codeLeafOK_stR`), the PC tie, and the
  fetch configuration at the PC; the fetch walk there succeeds (`SvebKit30.fetch0_stR`).
-/

open IsaWitness.Release.Export.CodeFetchView (fetchWord_of_code)
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit31
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.CodeFetchView CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf
open CertiFFI.Card.Rules.Release.Export.SvebNextR

private theorem rd (i : Nat) (hi : i < 4) :
    (el0FetchPA? LtbSealWitnessR2.stS (0x80#64 + BitVec.ofNat 64 i)).isSome →
      el0ReadByte? LtbSealWitnessR2.stS (0x80#64 + BitVec.ofNat 64 i) =
        some (LtbSealWitnessR2.pageByte (0x80 + i)) := by
  intro _
  have e : (0x80#64 + BitVec.ofNat 64 i) = BitVec.ofNat 64 (0x80 + i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e]
  exact (LtbSealWitnessR2.readByte (0x80 + i) (by omega)).1

private theorem fp (i : Nat) (hi : i < 4) :
    (el0FetchPA? LtbSealWitnessR2.stS (0x80#64 + BitVec.ofNat 64 i)).isSome := by
  have e : (0x80#64 + BitVec.ofNat 64 i) = BitVec.ofNat 64 (0x80 + i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e]
  exact (LtbSealWitnessR2.readByte (0x80 + i) (by omega)).2

private theorem rd0 : (el0FetchPA? LtbSealWitnessR2.stS 0x80#64).isSome →
    el0ReadByte? LtbSealWitnessR2.stS 0x80#64 = some (LtbSealWitnessR2.pageByte (0x80 + 0)) := by
  have r0 := rd 0 (by decide)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at r0

private theorem fp0 : (el0FetchPA? LtbSealWitnessR2.stS 0x80#64).isSome := by
  have f0 := fp 0 (by decide)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at f0

/-- The fetch at the witness PC succeeds with the word of the 4 read bytes (the successful branch
of `fetchWord_eq_of_reads` is exercised). -/
theorem fetch_stR : fetchWord? LtbSealWitnessR2.stS 0x80#64 =
    some (codeWord (LtbSealWitnessR2.pageByte (0x80 + 0)) (LtbSealWitnessR2.pageByte (0x80 + 1))
      (LtbSealWitnessR2.pageByte (0x80 + 2)) (LtbSealWitnessR2.pageByte (0x80 + 3))) :=
  fetchWord_of_code ⟨rd0 fp0, rd 1 (by decide) (fp 1 (by decide)),
    rd 2 (by decide) (fp 2 (by decide)), rd 3 (by decide) (fp 3 (by decide)), fp0,
    fp 1 (by decide), fp 2 (by decide), fp 3 (by decide)⟩

/-- D2049 joint witness of: SvebNextR.fetchWord_eq_of_reads (the real sealed entry state, PC
`0x80`: the 4 read hypotheses, and a successful fetch there, `fetch_stR`). -/
theorem w_fetchWord_eq_of_reads : ∃ (u : State) (pc : BitVec 64) (b0 b1 b2 b3 : BitVec 8),
    ((el0FetchPA? u pc).isSome → el0ReadByte? u pc = some b0) ∧
    ((el0FetchPA? u (pc + 1)).isSome → el0ReadByte? u (pc + 1) = some b1) ∧
    ((el0FetchPA? u (pc + 2)).isSome → el0ReadByte? u (pc + 2) = some b2) ∧
    ((el0FetchPA? u (pc + 3)).isSome → el0ReadByte? u (pc + 3) = some b3) ∧
    ∃ x, fetchWord? u pc = some x :=
  ⟨LtbSealWitnessR2.stS, 0x80#64, _, _, _, _, rd0, rd 1 (by decide), rd 2 (by decide),
    rd 3 (by decide), _, fetch_stR⟩

private theorem pc_tie : LtbSealWitnessR2.stS.regs._PC = lineVA 0x80#64 0 := by
  rw [LtbSealWitnessR2.pc]; decide

/-- D2049 joint witness of: SvebNextR.hcfgR_of_codeLeaf (the real sealed entry state, line base
`0x80`, word `0`). `fetchWalk_stR` records that the fetch walk at the PC succeeds there. -/
theorem w_hcfgR_of_codeLeaf : ∃ (base : BitVec 64) (u : State) (k : Nat),
    CodeLeafOK base u ∧ k < 35 ∧ u.regs._PC = lineVA base k ∧
    ∃ (c : Cfg), cfgAt u u.regs._PC = some c := by
  obtain ⟨c, _, _, hIn, _⟩ := LtbSealWitnessR2.cfg0
  exact ⟨0x80#64, LtbSealWitnessR2.stS, 0, SvebKit30.codeLeafOK_stR, by decide, pc_tie, c,
    hIn.cfg⟩

/-- The fetch walk at the witness PC succeeds (the successful branch of `hcfgR_of_codeLeaf`). -/
theorem fetchWalk_stR :
    (el0FetchPA? LtbSealWitnessR2.stS LtbSealWitnessR2.stS.regs._PC).isSome := by
  rw [pc_tie]
  exact SvebKit30.fetch0_stR

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit31
