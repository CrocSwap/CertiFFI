/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.DecoderSys
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.DecoderFeatures
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.CalleeDispatch
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.MrsSite

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface.Model IsaWitness.Chip
open IsaWitness.Release.Export.TwoRunReachExec
set_option autoImplicit false
set_option maxRecDepth 40000

/-- The trap exclusion is required only on paths with a TPIDR read. -/
def FullResidue (entry : State) (P : VA → Prop) (p : RunStep) (w : BitVec 32) : Prop :=
  ReplayResidue P p w ∨ (MrsWord w ∧ FgtTpidrOff (seeReset entry).regs)

variable {entry : State} {P : VA → Prop} {Config : LinuxK → State → Prop} {k : LinuxK}

theorem FullResidue.site {p : RunStep} {w : BitVec 32} {m a s : State} {l : LinuxK}
    {Rel : State → State → Prop} {Stop : State → State → State → exception → State → Prop}
    {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}
    {i : Fin 20} {c d : Translate.Cfg}
    (row : FullResidue entry P p w)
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

theorem Dispatch.ofFull (trap : FgtTpidrOff (seeReset entry).regs)
    (form : ∀ {p w}, RowEvidence P p w → FullResidue entry P p w →
      (Translate.el0FetchPA? entry p.pre.regs._PC).isSome →
      CertiFFI.Card.Interrupt.Form P Config k p) : Dispatch P Config k entry :=
  Dispatch.ofResidue (fun row h => form row (.inl h)) (fun row h => form row (.inr ⟨h,trap⟩))

theorem comparatorOfFull
    (form : ∀ {p w}, RowEvidence P p w → FullResidue entry P p w →
      (Translate.el0FetchPA? entry p.pre.regs._PC).isSome →
      CertiFFI.Card.Interrupt.Form P Config k p) : ComparatorSites P Config k entry :=
  comparatorOfResidue (fun row h => form row (.inl h))

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
