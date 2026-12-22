/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.SystemInput
public import CertiFFI.Card.Interrupt.DecoderSys
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.DecoderFeatures
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.ReplayResidue
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.ComparatorSites
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.ComparatorRegisters
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.ComparatorMemory
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.MrsSite

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface.Model IsaWitness.Chip
open IsaWitness.Release.Export.TwoRunReachExec
set_option autoImplicit false
set_option maxRecDepth 40000

/-- The trap exclusion is required only on paths with a TPIDR read. -/
def OrdinaryResidue (entry : State) (P : VA → Prop) (p : RunStep) (w : BitVec 32) : Prop :=
  ReplayResidue P p w ∨ (MrsWord w ∧ FgtTpidrOff (seeReset entry).regs)

/-- The system encodings are replayed by their successful decoder executions.
In particular MSR immediate does not need a form-wide non-raiser claim. -/
def FullResidue (entry : State) (P : VA → Prop) (p : RunStep) (w : BitVec 32) : Prop :=
  OrdinaryResidue entry P p w ∨ ∃ op : CertiFFI.Card.Walk.SysOp, w = op.word

variable {entry : State} {P : VA → Prop} {Config : LinuxK → State → Prop} {k : LinuxK}

theorem OrdinaryResidue.site {p : RunStep} {w : BitVec 32} {m a s : State} {l : LinuxK}
    {Rel : State → State → Prop} {Stop : State → State → State → exception → State → Prop}
    {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}
    {i : Fin 20} {c d : Translate.Cfg}
    (row : OrdinaryResidue entry P p w)
    (inputs : SiteInputs P p m a Rel Stop R @okCall)
    (branch : BranchCalls Rel m.regs a.regs)
    (chip : CoreMatches (GB10.core i) entry.regs) (start : Start P k p l s)
    (ctrl : Template entry (resetSeeV42 p.pre)) (ctrl' : Template entry (resetSeeV42 s))
    (left : ReachFrame (resetSeeV42 p.pre) m c) (right : ReachFrame (resetSeeV42 s) a d) :
    SysSiteAt Rat Rel Stop R @okCall m a w := by
  obtain ⟨idle,brbe,gcs,tme⟩ := decoderFeatures chip ctrl left
  rcases row with plain | ⟨word,trap⟩
  · exact (plain inputs idle brbe gcs branch).full
  obtain ⟨sites,tls,ft,ft'⟩ := decoderSys start ctrl ctrl' left right trap
  have tme' := (decoderFeatures chip ctrl' right).2.2.2
  have u := left.ready.1.user
  have v := right.ready.1.user
  exact mrsSite inputs.kit inputs.reads word inputs.bt
    ⟨tme,u.el0,u.noAArch32Above,u.aa64el0,ft⟩
    ⟨tme',v.el0,v.noAArch32Above,v.aa64el0,ft'⟩ sites tls

private theorem comparatorRows
    (dispatch : ∀ {p w}, RowEvidence P p w →
      (IsaWitness.Std.Translate.el0FetchPA? entry p.pre.regs._PC).isSome → SiteProof P p w ∨ w = words 34 →
      CertiFFI.Card.Interrupt.Form P Config k p) : ComparatorSites P Config k entry := by
  intro i hi p got ref pair bt next start ended clean
  apply dispatch (w := words i) ⟨ref,(fun _ hi => clean _ (ref.byteLow hi)),bt,next,plainComparator hi,Words.invNoLs64,Words.invNoLs64_sub,start,ended⟩ got
  have groups : ∀ j ∈ List.range 35,
      j ∈ [0,1,12,15] ∨ j ∈ [2,3,4,5,6,7,8,9,10,11,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33] ∨
      j = 34 := by decide +kernel
  rcases groups i (List.mem_range.mpr hi) with mem|reg|rfl
  · left
    intro m a rel stop R ok h _
    exact comparatorMemory h mem pair clean
  · left
    intro m a rel stop R ok h _
    exact (comparatorRegisters h.kit h.reads h.bt reg).atInput h.kit a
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
  · exact BranchWord.comparator.residue

theorem comparatorOfFull
    (form : ∀ {p w}, RowEvidence P p w → FullResidue entry P p w →
      (Translate.el0FetchPA? entry p.pre.regs._PC).isSome →
      CertiFFI.Card.Interrupt.Form P Config k p) : ComparatorSites P Config k entry :=
  comparatorOfResidue (fun row h => form row (.inl (.inl h)))

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
