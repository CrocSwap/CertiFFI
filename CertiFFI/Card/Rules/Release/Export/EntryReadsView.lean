/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.EntrySpsrBtype
public import IsaWitness.ModelIface.Arch.Export.EntrySpsrBits
public import IsaWitness.ModelIface.Step.Export.InterruptView
/-!
# `Release.Export.EntryReadsView`: entry-PSR bits from `EntryQ.Reads`; `seeReset` keeps EL0 views

These lemmas take an intact `EntryQ.Reads` hypothesis and expose the saved PSR fields.
The view lemmas keep the translation queries internal.

* `psr_btype_of_reads`, `psr_dit_of_reads`, `psr_ssbs_of_reads`:
  `Arch.Export.EntrySpsrBtype.psr_btype`
  and `Arch.Export.EntrySpsrBits.psr_dit` / `psr_ssbs` at `q.psr` for a `q` that `Reads`;
* `views_seeReset`: `seeReset` keeps `el0ReadByte?` and `el0FetchPA?`.
-/
@[expose] public section
set_option autoImplicit false
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Translate IsaWitness.Std.Cycle
namespace CertiFFI.Card.Rules.Release.Export.EntryReadsView

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]

/-- The PSR a `Reads` entry query saves carries `PSTATE.BTYPE` in bits 11:10 under FEAT_BTI. -/
theorem psr_btype_of_reads (s : State) (hRW : s.regs.PSTATE.nRW = 0#1)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) {q : EntryQ} {el : BitVec 2}
    {rec : ExceptionRecord} {off : Int} (h : q.Reads el rec off s) :
    q.psr.extractLsb' 10 2 = (if featureAt s.regs .FEAT_BTI then s.regs.PSTATE.BTYPE else 0#2) :=
  IsaWitness.ModelIface.Arch.Export.EntrySpsrBtype.psr_btype s hRW h64 q.psr h.1

/-- The PSR a `Reads` entry query saves carries `PSTATE.DIT` in bit 24 under FEAT_DIT. -/
theorem psr_dit_of_reads (s : State) (hRW : s.regs.PSTATE.nRW = 0#1)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) {q : EntryQ} {el : BitVec 2}
    {rec : ExceptionRecord} {off : Int} (h : q.Reads el rec off s) :
    q.psr.extractLsb' 24 1 = (if featureAt s.regs .FEAT_DIT then s.regs.PSTATE.DIT else 0#1) :=
  IsaWitness.ModelIface.Arch.Export.EntrySpsrBits.psr_dit s hRW h64 q.psr h.1

/-- The PSR a `Reads` entry query saves carries `PSTATE.SSBS` in bit 12 under FEAT_SSBS. -/
theorem psr_ssbs_of_reads (s : State) (hRW : s.regs.PSTATE.nRW = 0#1)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) {q : EntryQ} {el : BitVec 2}
    {rec : ExceptionRecord} {off : Int} (h : q.Reads el rec off s) :
    q.psr.extractLsb' 12 1 = (if featureAt s.regs .FEAT_SSBS then s.regs.PSTATE.SSBS else 0#1) :=
  IsaWitness.ModelIface.Arch.Export.EntrySpsrBits.psr_ssbs s hRW h64 q.psr h.1

omit [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts] in
/-- The SEE reset keeps the EL0 read and fetch views. -/
theorem views_seeReset [IsaWitness.ModelIface.Step.StepFacts] (p : State) (x : BitVec 64) :
    el0ReadByte? (seeReset p) x = el0ReadByte? p x ∧
      el0FetchPA? (seeReset p) x = el0FetchPA? p x := by
  have hm : memOf (seeReset p) = memOf p := rfl
  refine ⟨?_, ?_⟩
  · simp only [el0ReadByte?, IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset p x, hm]
    rfl
  · simp only [el0FetchPA?, IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset p x, hm]

end CertiFFI.Card.Rules.Release.Export.EntryReadsView
