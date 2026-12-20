/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.IdleSample
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Tail.SiteFields
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.RegisterSites

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false
set_option maxRecDepth 40000


open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
set_option maxHeartbeats 4000000
variable {real : Type} [Sail.SailReal real] {m : State}
  {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}


open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
variable (kit : Kit Rel Stop R replayWrites @okCall) (sub : decoderReads ⊆ R)
    (bt : m.regs.PSTATE.BTYPE = 0#2)
include kit sub bt

open IsaWitness.Forms.Impl.Forms.Conditional
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Tail

theorem csincSite (idle : Register.SPESampleInFlight.get m.regs = false) (a : State) :
    SiteAt real Rel Stop R @okCall m a (word 47) := by
  have st : Static regLimits Csinc.data := Limits.ofTest (by decide +kernel)
  refine ⟨_,Csinc.data,regLimits,x47,rfl,st,sub,by decide +kernel,
    by decide +kernel,by decide +kernel,?_⟩
  intro c hc
  have small := kit.restrict (S := Csinc.data.reads) fun l hl => sub (st.reads l hl)
  let arg := Csinc.operands x47
  let op := Operation.select true false
  refine ReadyAt.single small bt (see := Csinc.form.seeIndex) (ks := [])
    (q := execProg op arg) ?_ ?_
  · cases hc with
    | head => exact ⟨false,rfl⟩
    | tail _ hc =>
      cases hc with
      | head => exact ⟨true,rfl⟩
      | tail _ hc => cases hc
  · unfold execProg
    apply ReadyAt.bumpsOf small
    apply ReadyAt.test small
    · apply ReadyAt.idleSample small (by decide +kernel)
      exact idle
    · apply ReadyAt.idleSample small (by decide +kernel)
      exact idle

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
