/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Interface.InstructionBytes
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Rules.Release.Export.S3RebuildStart
public import CertiFFI.Card.Tests.State.CycleKeepsUserSplitPLWitness
/-!
# `start_of_entry` at W11 (non-vacuity, reviewer-2 condition (3))

The card's entry premises of `start_of_entry` all hold at `W11.st` for its word `0x91000000`
(bytes `00 00 00 91` at PC 0, mapped to PA `0x20000`): `ChipPremises` (`W11.chip`),
`OsMaintainedPremises` (`W11.maintained`), `EntryRun` (`runPremises_entry` of `W11.fetch`),
`CfgScope`, `ModelEmulatorOff`, `userP` and `NextWordFacts`. `CodeAtPC` is decided per byte
over `memOf st = byte` (`W11.mem`), as `W11.fetch` decides its fetch.
-/
@[expose] public noncomputable section
open CertiFFI.Card.Execution.Assumptions
open CertiFFI.Card.Execution.Assumptions.RunPremises
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3Rebuild.NextWordFacts
namespace CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.CodeFetchView CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open CertiFFI.Card.Tests.State.W11
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

/-- The EL0 read of VA `i` hits PA `0x20000 + i` with no update, its fetch is mapped, and the
configuration's output size is below 56 bits. -/
def chk (i : Nat) : Option Cfg → Bool
  | some cc => (match okResult (translate cc byte ⟨false, true, false, true⟩ (BitVec.ofNat 64 i))
      with | some (pa, u) => pa == 0x20000 + i && u.isNone | none => false) &&
    (okResult (translate cc byte ⟨true, false, false, true⟩ (BitVec.ofNat 64 i))).isSome &&
    decide (cc.oaBits < 56)
  | none => false

theorem chk0 : chk 0 (cfgAt st 0#64) = true := by decide +kernel
theorem chk1 : chk 1 (cfgAt st 1#64) = true := by decide +kernel
theorem chk2 : chk 2 (cfgAt st 2#64) = true := by decide +kernel
theorem chk3 : chk 3 (cfgAt st 3#64) = true := by decide +kernel

theorem readByte (i : Nat) (hi : i < 4) (hc : chk i (cfgAt st (BitVec.ofNat 64 i)) = true) :
    el0ReadByte? st (BitVec.ofNat 64 i) = some (byte (0x20000 + i)) ∧
      (el0FetchPA? st (BitVec.ofNat 64 i)).isSome := by
  unfold el0ReadByte? el0FetchPA?
  rcases h : cfgAt st (BitVec.ofNat 64 i) with _ | cc
  · rw [h] at hc; cases hc
  rw [h] at hc
  simp only [chk, Bool.and_eq_true] at hc
  obtain ⟨⟨hr, hf⟩, -⟩ := hc
  rw [mem]
  rcases hR : okResult (translate cc byte ⟨false, true, false, true⟩ (BitVec.ofNat 64 i))
    with _ | ⟨pa, u⟩
  · rw [hR] at hr; cases hr
  rw [hR] at hr
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hr
  obtain ⟨rfl, rfl⟩ := hr
  rcases hF : okResult (translate cc byte ⟨true, false, false, true⟩ (BitVec.ofNat 64 i))
    with _ | ⟨pf, uf⟩
  · rw [hF] at hf; cases hf
  have hb := backed (0x20000 + i) (.inr ⟨by omega, by omega⟩)
  refine ⟨?_, ?_⟩
  · simp only [Option.bind_eq_bind, Option.bind_some, hR, need, applyUpdate]
    rw [show isMMIO (0x20000 + i) = false from hb.2]
    simp only [Bool.not_false, ite_true, Option.bind_some, lookup]
    simp only [(in_ram (0x20000 + i)).mpr (.inr ⟨by omega, by omega⟩), ↓reduceIte]
  · simp [hF]

theorem code_st : CodeAtPC st st.regs._PC 0x00#8 0x00#8 0x00#8 0x91#8 := by
  have hpc : st.regs._PC = 0#64 := by decide +kernel
  have b0 := readByte 0 (by omega) chk0
  have b1 := readByte 1 (by omega) chk1
  have b2 := readByte 2 (by omega) chk2
  have b3 := readByte 3 (by omega) chk3
  unfold CodeAtPC
  rw [hpc, show (0#64 + 1 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
    show (0#64 + 2 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
    show (0#64 + 3 : BitVec 64) = BitVec.ofNat 64 3 from rfl]
  exact ⟨by rw [b0.1]; decide, by rw [b1.1]; decide, by rw [b2.1]; decide, by rw [b3.1]; decide,
    b0.2, b1.2, b2.2, b3.2⟩

/-- **Non-vacuity of `start_of_entry`** at W11. -/
theorem start_of_entry_W11 (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      Start real IsaWitness.Release.Export.FormInventory.fullInventory st c acc
        (codeWord 0x00#8 0x00#8 0x00#8 0x91#8) sF := by
  obtain ⟨c, acc, run, -, ls⟩ := fetch
  have hst := CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPLWitness.seeReset_st
  have hw : codeWord 0x00#8 0x00#8 0x00#8 0x91#8 = 0x91000000#32 := by decide
  have hcfg0 := chk0
  have hpc : st.regs._PC = 0#64 := by decide +kernel
  have hIn : InScope st st.regs._PC acc c := by cases run.tr <;> assumption
  have hoa : c.oaBits < 56 := by
    rw [hpc] at hIn
    have hc := hIn.cfg
    change chk 0 (cfgAt st (BitVec.ofNat 64 0)) = true at hcfg0
    rw [show (BitVec.ofNat 64 0) = 0#64 from rfl, hc] at hcfg0
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hcfg0
    exact hcfg0.2
  have N : NextWordFacts IsaWitness.Release.Export.FormInventory.fullInventory st
      0x00#8 0x00#8 0x00#8 0x91#8 :=
    { hcfg := ⟨c, acc, run.hacc, hIn, hoa⟩
      hal := by rw [hpc]; decide
      hcode := code_st
      hcls := by
        rw [hw]
        exact ⟨.add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate,
          by decide +kernel, by decide +kernel⟩
      hldxp := by rw [hw]; decide +kernel
      himp := by rw [hw]; decide +kernel
      hesb := by rw [hw]; decide +kernel
      h357 := by
        rw [hw]
        exact ⟨by decide +kernel, (fun h => by cases h), (fun h => by cases h)⟩
      hretry := by
        rw [hw]; intro f0 f h0 hab
        have cl : classifyForm 0x91000000#32 =
            some .add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate := by
          decide +kernel
        rw [cl] at h0; cases h0
        have above : (match classifyFormAbove
            Form.add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate.seeIndex
            0x91000000#32 with
          | some g => (IsaWitness.Release.Export.FormInventory.fullInventory g).isSome
          | none => true) = true := by decide +kernel
        rw [hab] at above; exact above }
  exact start_of_entry (s := st) (by rw [hst]; exact chip) (by rw [hst]; exact maintained)
    (by rw [hst]; exact runPremises_entry run) (by rw [hst]; exact cfgScope)
    (by rw [hst]; unfold ModelEmulatorOff; decide +kernel)
    (by rw [hst]; unfold userP; decide +kernel) (by rw [hst]; exact N)
    (fun h => by rw [hst, ls] at h; cases h) (fun _ _ h => h)

end CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11
