/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.SystemInput
public import CertiFFI.Card.Interrupt.DecoderSys
public import CertiFFI.Card.Interrupt.Entry.DecoderFeatures
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.ReplayResidue
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.ComparatorSites
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.ComparatorRegisters
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.ComparatorMemory
public import CertiFFI.Card.Interrupt.Entry.MrsSite
public import CertiFFI.Card.Interrupt.Entry.FullResidue

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface.Model IsaWitness.Chip
open IsaWitness.Release.Export.TwoRunReachExec
set_option autoImplicit false
set_option maxRecDepth 40000

variable {entry : State} {P : VA → Prop} {Config : LinuxK → State → Prop} {k : LinuxK}

private theorem comparatorRows
    (dispatch : ∀ {p w}, RowEvidence P p w →
      (IsaWitness.Std.Translate.el0FetchPA? entry p.pre.regs._PC).isSome → SiteProof P p w ∨ w = words 34 →
      CertiFFI.Card.Interrupt.Form P Config k p) : ComparatorSites P Config k entry := by
  intro i hi p got ref pair bt next start ended clean
  apply dispatch (w := words i) ⟨⟨ref,(fun _ hi => clean _ (ref.byteLow hi)),.inl bt,next,plainComparator hi,
    Words.invNoLs64,Words.invNoLs64_sub,start,ended⟩,bt⟩ got
  have groups : ∀ j ∈ List.range 35,
      j ∈ [0,1,12,15] ∨ j ∈ [2,3,4,5,6,7,8,9,10,11,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33] ∨
      j = 34 := by decide +kernel
  rcases groups i (List.mem_range.mpr hi) with mem|reg|rfl
  · left
    intro m a rel stop R ok h _
    exact comparatorMemory h mem pair clean
  · left
    intro m a rel stop R ok h _
    exact comparatorRegisters h.kit h.reads h.ref h.act reg
  · exact .inr rfl

/-- Standalone comparison never reads a system register. -/
theorem comparatorOfResidue
    (plain : ∀ {p w}, RowEvidence P p w → ReplayResidue P p w →
      (IsaWitness.Std.Translate.el0FetchPA? entry p.pre.regs._PC).isSome →
      CertiFFI.Card.Interrupt.Form P Config k p) : ComparatorSites P Config k entry := by
  apply comparatorRows
  intro p w row got cases
  refine plain row ?_ got
  rcases cases with site | rfl
  · exact site.residue
  · exact (BranchWord.ret (w := words 34) (by decide +kernel)).residue

theorem comparatorOfFull
    (form : ∀ {p w}, RowEvidence P p w → FullResidue entry P p w →
      (Translate.el0FetchPA? entry p.pre.regs._PC).isSome →
      CertiFFI.Card.Interrupt.Form P Config k p) : ComparatorSites P Config k entry :=
  comparatorOfResidue (fun row h => form row (.inl (.inl h)))

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
