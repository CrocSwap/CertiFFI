/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessCT0State
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessCT0Check
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessStart
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessSys
public import CertiFFI.Card.Bridge.Release.TwoRun.CycleFetchPair
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.C2
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.QuietPoll
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
/-!
# [X] CT0 condition (A) at the seal witness `LtbSealWitness.stS` (D2427)

Facts that let CertiFFI instantiate CT0's entry bridge (`CT0EntryBridge.condA`) at `stS`, the
state where the card's `CardEntryU` / `CardEntryS` witnesses already live:
* `fetchPA_stS`: the instruction fetch of code word `j < 35` at VA `0x80 + 4 j` hits PA
  `0x20080 + 4 j` (decided over the 35 words);
* `tablesPublic_stS`: after the fetch's register update every walk reads only the table pages
  (`< 0x4000`), so `TablesPublic` holds for every public set containing them;
* `readPA_stS`: the EL0 read of VA `i < 0x180` hits PA `0x20000 + i` (from `chkAll`);
* `quietPend_stS`: no interrupt is pending and routing is as `QuietPend` asks.
-/
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Release
open CertiFFI.Card.Execution.Memory.Translation IsaWitness.ModelIface.Arch.L3A.Chain
open IsaWitness.Release.TwoRun (TablesPublic)
open IsaWitness.ModelIface.Step.TwoRun (fetchInstrRegs)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessCT0
open IsaWitness.Release IsaWitness.Release.Export
set_option autoImplicit false
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier
set_option maxRecDepth 20000

open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness (stS byteC)

/-! ## `stS`'s translation after the fetch's register update -/

private theorem trans1 {l : Loc} {a b c : Regs} (h1 : l.copy a b = b) (h2 : l.copy b c = c) :
    l.copy a c = c := by
  rw [← h1, IsaWitness.Std.UserView.LocAlg.copy_src] at h2
  exact h2

private theorem ctlFrame (l0 : Loc)
    (hall : IsaWitness.Std.ArchFacts.translationControlLocs.all (fun l => !l0.overlaps l) = true)
    (src dst : Regs) (e : l0.copy src dst = src) (l : Loc)
    (hl : l ∈ IsaWitness.Std.ArchFacts.translationControlLocs) : l.copy dst src = src := by
  have hno : l0.overlaps l = false := by simpa using List.all_eq_true.1 hall l hl
  have h := IsaWitness.Std.Loc.copy_frame l0 l hno src dst
  rw [e] at h
  exact h l (by simp)

section Ctl
private theorem btcCtl : IsaWitness.Std.ArchFacts.translationControlLocs.all
    (fun l => !(Loc.field .BTypeCompatible).overlaps l) = true := by decide +kernel
private theorem stepCtl : IsaWitness.Std.ArchFacts.translationControlLocs.all
    (fun l => !(Loc.bBool .__InstructionStep).overlaps l) = true := by decide +kernel
end Ctl

private theorem ctl_fetch (l : Loc) (hl : l ∈ IsaWitness.Std.ArchFacts.translationControlLocs) :
    l.copy stS.regs (fetchInstrRegs stS.regs none) = fetchInstrRegs stS.regs none := by
  have h2 := ctlFrame (Loc.field .BTypeCompatible) btcCtl
    (Register.BTypeCompatible.set false stS.regs) stS.regs
    (by simp [Loc.copy, Register.BTypeCompatible]) l hl
  have h3 := ctlFrame (Loc.bBool .__InstructionStep) stepCtl
    (Register.__InstructionStep.set false (Register.BTypeCompatible.set false stS.regs))
    (Register.BTypeCompatible.set false stS.regs)
    (by simp [Loc.copy, Register.__InstructionStep, Register.BTypeCompatible]) l hl
  exact trans1 h2 h3

theorem cfgAt_fetch (va : BitVec 64) : cfgAt stSF va = cfgAt stS va :=
  IsaWitness.Export.C2.cfgAtControlLocal stS stSF va ctl_fetch

theorem mem_fetch : stSF.mem = stS.mem := by simp only [stSF]
theorem memOf_fetch : memOf stSF = memOf stS := by unfold memOf; rw [mem_fetch]

private theorem reads_low (va : BitVec 64) (c : Cfg) (hc : cfgAt stS va = some c) (acc : Access) :
    ∀ a ∈ (translate c (memOf stS) acc va).reads, ∀ i < 8, a + i < 0x4000 := by
  intro a ha i hi
  obtain ⟨l, hl, _, bound, _⟩ := chain_reads (LtbSealWitness.layout va c hc) _ _ a ha
  unfold CertiFFI.Card.Tests.State.W11.tbM at bound
  omega

/-- **Public tables at `stS`'s fetch**: every walk reads only the table pages. -/
theorem tablesPublic_stS (pubMem : Nat → Prop) (hp : ∀ pa, pa < 0x4000 → pubMem pa) :
    TablesPublic pubMem stSF := by
  intro va c acc hc a ha i hi
  rw [cfgAt_fetch] at hc
  rw [memOf_fetch] at ha
  exact hp _ (reads_low va c hc acc a ha i hi)

/-! ## The code words' fetch PAs -/

set_option maxHeartbeats 4000000 in
theorem fetchAll : (List.range 35).all (fun j => fetchChk j (cfgAt stS 0#64)) = true := by
  decide +kernel

/-- **The fetch PA of code word `j < 35` at `stS`.** -/
theorem fetchPA_stS (j : Nat) (hj : j < 35) (c : Cfg)
    (hc : cfgAt stS (0x80#64 + BitVec.ofNat 64 (4 * j)) = some c) (pa : Nat) (u : Option LeafUpdate)
    (h : okResult (translate c (memOf stS) ⟨true, false, false, true⟩
      (0x80#64 + BitVec.ofNat 64 (4 * j))) = some (pa, u)) :
    pa = 0x20080 + 4 * j := by
  have e : 0x80#64 + BitVec.ofNat 64 (4 * j) = BitVec.ofNat 64 (0x80 + 4 * j) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e] at hc h
  rw [LtbSealWitness.cfgAt_low _ (by omega)] at hc
  rw [LtbSealWitness.mem] at h
  have hk := List.all_eq_true.1 fetchAll j (List.mem_range.mpr hj)
  rw [hc] at hk
  simp only [fetchChk, h, beq_iff_eq] at hk
  exact hk

/-- **The read PA of VA `i < 0x180` at `stS`** (`LtbSealWitness.chkAll`): PA `0x20000 + i`. -/
theorem readPA_stS (i : Nat) (hi : i < 0x180) (c : Cfg)
    (hc : cfgAt stS (BitVec.ofNat 64 i) = some c) (pa : Nat) (u : Option LeafUpdate)
    (h : okResult (translate c (memOf stS) ⟨false, true, false, true⟩ (BitVec.ofNat 64 i)) =
      some (pa, u)) :
    pa = 0x20000 + i := by
  rw [LtbSealWitness.cfgAt_low _ hi] at hc
  rw [LtbSealWitness.mem] at h
  have hk := List.all_eq_true.1 LtbSealWitness.chkAll i (List.mem_range.mpr hi)
  rw [hc] at hk
  simp only [LtbSealWitness.chkC, h, Bool.and_eq_true, beq_iff_eq] at hk
  exact hk.1.1.1

/-! ## Interrupts -/

/-- **`QuietPend` at `stS`.** -/
theorem quietPend_stS : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend stS.regs := by
  unfold IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend; decide +kernel

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessCT0
