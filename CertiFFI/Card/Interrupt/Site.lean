/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.DecodePrefix
public import CertiFFI.Card.Interrupt.Decode

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms
set_option autoImplicit false

variable {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}

theorem Kit.restrict (kit : Kit Rel Stop R replayWrites @okCall)
    {S : List Loc} (sub : ∀ l ∈ S, l ∈ R) : Kit Rel Stop S replayWrites @okCall :=
  { kit with agree := fun r a h => (kit.agree r a h).sub sub }

/-- Residue for a word at the reference decoder input. -/
def Site (real : Type) [Sail.SailReal real] (Rel : State → State → Prop)
    (Stop : State → State → State → exception → State → Prop)
    (R : List Loc) (okCall : {α : Type} → State → Call α → Prop)
    (r : State) (w : BitVec 32) : Prop :=
  ∃ (f : IsaWitness.Std.Form) (d : FormData f) (lim : Limits) (x : d.Fields),
    Export.data f = some d ∧ Static lim d ∧ lim.reads ⊆ R ∧ d.encode x = w ∧
    f.seeFloor = none ∧ 0 < f.seeIndex ∧
    ∀ c ∈ d.cases, Ready Rel Stop d.reads @okCall r.mem r.regs (c.prog real x)

open Sail ArmFull ArmFull.Functions in
theorem Site.decoded {real : Type} [Sail.SailReal real] {r a t : State} {w : BitVec 32}
    (site : Site real Rel Stop R @okCall r w) (kit : Kit Rel Stop R replayWrites @okCall)
    (rel : Rel r a) (feat : r.regs.FeatureImpl = a.regs.FeatureImpl)
    (ready : ∀ f : IsaWitness.Std.Form, f.seeFloor = none → 0 < f.seeIndex → UserReady f r ∧ UserReady f a)
    (ref : (__DecodeA64 (real := real) r.regs._PC.toNat w : SailM Unit) r = .ok () t) :
    Decoded real Rel Stop w t a := by
  obtain ⟨f,d,lim,x,data,st,sub,rfl,floor,pos,all⟩ := site
  obtain ⟨rr,ra⟩ := ready f floor pos
  obtain ⟨step,c,hc,cr,ca,rd,fr,_,_,_,safe⟩ := st.select (real := real) data x rr feat
  have h := all c hc
  exact decode (kit.restrict fun l hl => sub (st.reads l hl)) d st.plain step hc x
    (h.fits (.of rd) fr safe) (.of rd) fr h.writes rfl rel rr cr ra ca ref

open Sail ArmFull ArmFull.Functions in
theorem Site.late {real : Type} [Sail.SailReal real] {r : State} {w : BitVec 32}
    (site : Site real Rel Stop R @okCall r w)
    (ready : ∀ f : IsaWitness.Std.Form, f.seeFloor = none → 0 < f.seeIndex → UserReady f r)
    (t : State) (err : (__DecodeA64 (real := real) r.regs._PC.toNat w : SailM Unit) r =
      .error (.User (.Error_ExceptionTaken ())) t) : t.regs.PSTATE.EL ≠ 0#2 := by
  obtain ⟨f,d,lim,x,data,st,_,rfl,floor,pos,all⟩ := site
  have rr := ready f floor pos
  obtain ⟨step,c,hc,cr,_,_,_,_,_,_,safe⟩ := st.select (real := real) (t := r) data x rr rfl
  simp only [FormData.Step,st.plain,Bool.false_eq_true,↓reduceIte] at step
  rw [step c hc real x _ r rr cr] at err
  exact (all c hc).late safe r t rfl rfl err

end CertiFFI.Card.Interrupt.Replay
end
