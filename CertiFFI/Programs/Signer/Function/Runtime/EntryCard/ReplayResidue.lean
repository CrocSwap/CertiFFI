/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.BranchSites

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
open OSWitness.Machine OSWitness.Linux
set_option autoImplicit false
set_option maxRecDepth 40000


/-- A replay for every pair of decoder inputs with the memory and branch
handlers. The system-register case uses a different decoder table. -/
def ReplayResidue (P : VA → Prop) (p : RunStep) (w : BitVec 32) : Prop :=
  ∀ {m a : State} {Rel : State → State → Prop}
    {Stop : State → State → State → exception → State → Prop}
    {R : List Loc} {okCall : {α : Type} → State → Call α → Prop},
    SiteInputs P p m a Rel Stop R @okCall → Register.SPESampleInFlight.get m.regs = false →
    featureAt m.regs .FEAT_BRBE = false → featureAt m.regs .FEAT_GCS = false →
    BranchCalls Rel m.regs a.regs → SiteAt Rat Rel Stop R @okCall m a w

variable {P : VA → Prop} {Config : LinuxK → State → Prop} {k : LinuxK}
    {p : RunStep} {w : BitVec 32}

theorem SiteProof.residue (h : SiteProof P p w) : ReplayResidue P p w := by
  intro m a rel stop R ok inputs idle _ _ _
  exact h inputs idle

theorem BranchWord.residue (row : BranchWord w) : ReplayResidue P p w := by
  intro m a rel stop R ok inputs _ brbe gcs calls
  exact BranchInputs.site ⟨inputs.kit,inputs.reads,inputs.bt,brbe,gcs,calls⟩ row

theorem Dispatch.ofResidue {entry : State}
    (plain : ∀ {p w}, RowEvidence P p w → ReplayResidue P p w →
      (Translate.el0FetchPA? entry p.pre.regs._PC).isSome → CertiFFI.Card.Interrupt.Form P Config k p)
    (sys : ∀ {p w}, RowEvidence P p w → MrsWord w →
      (Translate.el0FetchPA? entry p.pre.regs._PC).isSome → CertiFFI.Card.Interrupt.Form P Config k p) :
    Dispatch P Config k entry := by
  intro p w facts fetch rows
  rcases rows with h | h
  · exact plain facts h.residue fetch
  rcases h.split with branch | mrs
  · exact plain facts branch.residue fetch
  · exact sys facts mrs fetch

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
