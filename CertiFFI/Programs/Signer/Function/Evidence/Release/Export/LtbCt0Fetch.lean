/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0FetchState
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitnessSys
public import CertiFFI.Card.Bridge.Release.TwoRun.CycleFetchPair
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.C2
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
/-!
# [X] The two CT0 witness states' translation side (CT0 non-vacuity, part 2)

`LtbCt0Witness.stK k` has `stC`'s translation: its registers differ from `stC`'s only in `x1`
(no translation-control location, `cfgAt_stK`), and so do those after the fetch's register update
(`cfgAt_fetch`); its memory differs only on the code page, above every walk read. Hence every
walk at `stK k` (also after the fetch's register update) reads only the table pages
(`tablesPublic_stK`): CT0's `TablesPublic` holds for every public set containing them.
-/
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Release
open CertiFFI.Card.Execution.Memory.Translation IsaWitness.ModelIface.Arch.L3A.Chain
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness (stC)
open IsaWitness.Release.TwoRun (TablesPublic)
open IsaWitness.ModelIface.Step.TwoRun (fetchInstrRegs)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
open IsaWitness.Release IsaWitness.Release.Export
set_option autoImplicit false
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier
set_option maxRecDepth 20000

private theorem single {l : Loc} {a b : Regs} (h : l.copy a b = b) : Agree [l] a b := by
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  exact h

private theorem trans1 {l : Loc} {a b c : Regs} (h1 : l.copy a b = b) (h2 : l.copy b c = c) :
    l.copy a c = c := by
  rw [← h1, IsaWitness.Std.UserView.LocAlg.copy_src] at h2
  exact h2

/-- A write of `l0` keeps every translation-control location. -/
private theorem ctlFrame (l0 : Loc)
    (hall : IsaWitness.Std.ArchFacts.translationControlLocs.all (fun l => !l0.overlaps l) = true)
    (src dst : Regs) (e : l0.copy src dst = src) (l : Loc)
    (hl : l ∈ IsaWitness.Std.ArchFacts.translationControlLocs) : l.copy dst src = src := by
  have hno : l0.overlaps l = false := by simpa using List.all_eq_true.1 hall l hl
  have h := IsaWitness.Std.Loc.copy_frame l0 l hno src dst
  rw [e] at h
  exact h l (by simp)

section Ctl
set_option maxRecDepth 20000

private theorem gprCtl : IsaWitness.Std.ArchFacts.translationControlLocs.all
    (fun l => !(Loc.gpr 1).overlaps l) = true := by decide +kernel
private theorem btcCtl : IsaWitness.Std.ArchFacts.translationControlLocs.all
    (fun l => !(Loc.field .BTypeCompatible).overlaps l) = true := by decide +kernel
private theorem stepCtl : IsaWitness.Std.ArchFacts.translationControlLocs.all
    (fun l => !(Loc.bBool .__InstructionStep).overlaps l) = true := by decide +kernel

end Ctl

theorem ctl_regsK (l : Loc) (hl : l ∈ IsaWitness.Std.ArchFacts.translationControlLocs) :
    l.copy stC.regs regsK = regsK :=
  ctlFrame (Loc.gpr 1) gprCtl regsK stC.regs (by simp [Loc.copy, regsK]) l hl

theorem ctl_fetch (l : Loc) (hl : l ∈ IsaWitness.Std.ArchFacts.translationControlLocs) :
    l.copy stC.regs (fetchInstrRegs regsK none) = fetchInstrRegs regsK none := by
  have h1 := ctl_regsK l hl
  have h2 := ctlFrame (Loc.field .BTypeCompatible) btcCtl
    (Register.BTypeCompatible.set false regsK) regsK
    (by simp [Loc.copy, Register.BTypeCompatible]) l hl
  have h3 := ctlFrame (Loc.bBool .__InstructionStep) stepCtl
    (Register.__InstructionStep.set false (Register.BTypeCompatible.set false regsK))
    (Register.BTypeCompatible.set false regsK)
    (by simp [Loc.copy, Register.__InstructionStep, Register.BTypeCompatible]) l hl
  exact trans1 (trans1 h1 h2) h3

theorem cfgAt_stK (k : Bool) (va : BitVec 64) : cfgAt (stK k) va = cfgAt stC va :=
  IsaWitness.Export.C2.cfgAtControlLocal stC (stK k) va ctl_regsK

theorem mem_stF (k : Bool) : (stF k).mem = (stK k).mem := by simp only [stF]
theorem memOf_stF (k : Bool) : memOf (stF k) = memOf (stK k) := by unfold memOf; rw [mem_stF]

theorem cfgAt_fetch (k : Bool) (va : BitVec 64) : cfgAt (stF k) va = cfgAt stC va :=
  IsaWitness.Export.C2.cfgAtControlLocal stC (stF k) va ctl_fetch

/-- Below the code page `stK k`'s memory is `stC`'s. -/
theorem memOf_low (k : Bool) (x : Nat) (h : x < 0x20000) : memOf (stK k) x = memOf stC x := by
  have e : (stK k).mem.get? x = stC.mem.get? x := by
    rw [lookup, LtbWitness.lookup]
    have h32 : ¬ x / 4096 = 32 := by omega
    simp only [byteK, LtbWitness.byteC, h32, ite_false]
  change (stK k).mem.getD x 0 = stC.mem.getD x 0
  simp only [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
  rw [e]

private theorem reads_low (va : BitVec 64) (c : Cfg) (hc : cfgAt stC va = some c) (acc : Access) :
    ∀ a ∈ (translate c (memOf stC) acc va).reads, ∀ i < 8, a + i < 0x4000 := by
  intro a ha i hi
  obtain ⟨l, hl, _, bound, _⟩ := chain_reads (LtbWitness.layout va c hc) _ _ a ha
  unfold CertiFFI.Card.Tests.State.W11.tbM at bound
  omega

/-- The fetch-time walk at `stK k` is `stC`'s. -/
theorem translate_fetch (k : Bool) (va : BitVec 64) (c : Cfg) (hc : cfgAt stC va = some c)
    (acc : Access) : translate c (memOf (stF k)) acc va = translate c (memOf stC) acc va := by
  have tba : IsaWitness.Std.ArchFacts.TableBytesAgree stC (stF k) va := by
    intro c' acc' hc' a ha i hi
    rw [memOf_stF]
    exact (memOf_low k _ (by have := reads_low va c' hc' acc' a ha i hi; omega)).symm
  exact (IsaWitness.Export.C2.translationStable stC (stF k) va ctl_fetch tba).2.1 c acc hc

/-- **Public tables at `stK k`'s fetch**: every walk reads only the table pages. -/
theorem tablesPublic_stK (k : Bool) (pubMem : Nat → Prop) (hp : ∀ pa, pa < 0x4000 → pubMem pa) :
    TablesPublic pubMem (stF k) := by
  intro va c acc hc a ha i hi
  rw [cfgAt_fetch] at hc
  rw [translate_fetch k va c hc] at ha
  exact hp _ (reads_low va c hc acc a ha i hi)

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
end
