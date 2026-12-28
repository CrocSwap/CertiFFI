/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.ReplayAt

/-! Sites for every form with decoder metadata, including the system forms
that the exported table omits. -/
open IsaWitness.Release.Export.SveV1Closed (hI0)
open IsaWitness.Release.Export.SveV1Closed (I0)
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Forms
open IsaWitness.Release.Export.SveV1Closed
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid

variable {lim : Limits} {f : IsaWitness.Std.Form} {d : FormData f}

/-- `Static.select` for the full table. -/
theorem Static.selectFull {real : Type} [Sail.SailReal real] (h : Static lim d)
    (hd : IsaWitness.Forms.Export.Inventory.fullData f = some d)
    (x : d.Fields) {s t : State} (ready : UserReady f s)
    (features : s.regs.FeatureImpl = t.regs.FeatureImpl) :
    d.Step ∧ ∃ c ∈ d.cases, c.ctx.Holds s.regs ∧ c.ctx.Holds t.regs ∧
      let p := c.prog real x
      p.Reads d.reads ∧ p.FramesOK ∧ p.Writes d.writes ∧ p.Calls d.calls ∧
        p.ChoiceSites d.choices ∧ p.DrawsSafe := by
  have v := (IsaWitness.Forms.Export.Inventory.fullInstance I0 hI0).valid f d hd
  obtain ⟨c,hc,ctx⟩ := v.covers s ready
  exact ⟨v.step,c,hc,ctx,h.context c hc _ _ features ctx,
    v.reads_ok c hc real x,v.framesOk c hc real x,v.writes_ok c hc real x,
    v.calls_ok c hc real x,v.choices_ok c hc real x,v.drawsSafe_ok c hc real x⟩

namespace Replay

variable {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}

/-- `SiteAt` over the full table. -/
def SysSiteAt (real : Type) [Sail.SailReal real] (Rel : State → State → Prop)
    (Stop : State → State → State → exception → State → Prop)
    (_R : List Loc) (_okCall : {α : Type} → State → Call α → Prop)
    (r a : State) (w : BitVec 32) : Prop :=
  ∃ (f : IsaWitness.Std.Form) (d : FormData f) (lim : Limits) (x : d.Fields),
    IsaWitness.Forms.Export.Inventory.fullData f = some d ∧ Static lim d ∧
    d.encode x = w ∧ f.seeFloor = none ∧ 0 < f.seeIndex ∧
    ∀ c ∈ d.cases, ReadyAt Rel Stop d.reads a.mem a.regs r.mem r.regs (c.prog real x)

theorem SiteAt.full {real : Type} [Sail.SailReal real] {r a : State} {w : BitVec 32}
    (site : SiteAt real Rel Stop R @okCall r a w) : SysSiteAt real Rel Stop R @okCall r a w := by
  obtain ⟨f,d,lim,x,data,rest⟩ := site
  refine ⟨f,d,lim,x,?_,rest⟩
  unfold IsaWitness.Forms.Export.Inventory.fullData
  rw [data]

open Sail ArmFull ArmFull.Functions in
theorem SysSiteAt.decoded {real : Type} [Sail.SailReal real] {r a t : State} {w : BitVec 32}
    (site : SysSiteAt real Rel Stop R @okCall r a w)
    (rel : Rel r a) (feat : r.regs.FeatureImpl = a.regs.FeatureImpl)
    (ready : ∀ f : IsaWitness.Std.Form, f.seeFloor = none → 0 < f.seeIndex → UserReady f r ∧ UserReady f a)
    (ref : (__DecodeA64 (real := real) r.regs._PC.toNat w : SailM Unit) r = .ok () t) :
    Decoded real Rel Stop w t a := by
  obtain ⟨f,d,lim,x,data,st,rfl,floor,pos,all⟩ := site
  obtain ⟨rr,ra⟩ := ready f floor pos
  obtain ⟨step,c,hc,cr,ca,rd,fr,_,_,_,safe⟩ := st.selectFull (real := real) data x rr feat
  have h := all c hc
  simp only [FormData.Step, st.plain, Bool.false_eq_true, ↓reduceIte] at step
  rw [step c hc real x _ r rr cr] at ref
  unfold Decoded
  rw [step c hc real x _ a ra ca]
  exact h.fits (.of rd) fr safe r a t rfl ⟨rfl,rfl,rfl⟩ rel ref

open Sail ArmFull ArmFull.Functions in
theorem SysSiteAt.late {real : Type} [Sail.SailReal real] {r a : State} {w : BitVec 32}
    (site : SysSiteAt real Rel Stop R @okCall r a w)
    (ready : ∀ f : IsaWitness.Std.Form, f.seeFloor = none → 0 < f.seeIndex → UserReady f r)
    (t : State) (err : (__DecodeA64 (real := real) r.regs._PC.toNat w : SailM Unit) r =
      .error (.User (.Error_ExceptionTaken ())) t) : t.regs.PSTATE.EL ≠ 0#2 := by
  obtain ⟨f,d,lim,x,data,st,rfl,floor,pos,all⟩ := site
  have rr := ready f floor pos
  obtain ⟨step,c,hc,cr,_,_,_,_,_,_,safe⟩ := st.selectFull (real := real) (t := r) data x rr rfl
  simp only [FormData.Step,st.plain,Bool.false_eq_true,↓reduceIte] at step
  rw [step c hc real x _ r rr cr] at err
  exact (all c hc).late safe r t rfl rfl err

end Replay
end CertiFFI.Card.Interrupt
end
