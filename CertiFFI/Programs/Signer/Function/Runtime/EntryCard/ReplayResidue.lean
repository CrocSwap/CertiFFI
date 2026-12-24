/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.BranchSites
public import CertiFFI.Card.Interrupt.Entry.ReplayResidue
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Dispatch

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
open OSWitness.Machine OSWitness.Linux
set_option autoImplicit false
set_option maxRecDepth 40000

variable {P : VA → Prop} {Config : LinuxK → State → Prop} {k : LinuxK}
    {p : RunStep} {w : BitVec 32}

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
