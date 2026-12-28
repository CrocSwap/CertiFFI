/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.ReplayAt
public import IsaWitness.ModelIface.Core.Export.CardProg

open IsaWitness.Release.Export.SveV1Closed (hI0)
open IsaWitness.Release.Export.SveV1Closed (I0)
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms
set_option autoImplicit false

variable {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}

open IsaWitness.Forms.Impl.BtiStep (cases caseOff bumps decodePrefix)
open IsaWitness.Release.Export.SveV1Closed

private theorem unbumps {ks : List Nat} {p : Prog} {W : List Loc}
    (h : (bumps ks p).Writes W) : p.Writes W := by
  induction ks with
  | nil => exact h
  | cons k ks ih => cases h with | bump h => exact ih h

open CertiFFI.Card.Rules.Release.Export.LineCert (SingleCase)
open IsaWitness.Forms.Impl.EodCases (eodW)

theorem accessSingle {real : Type} [Sail.SailReal real] {r a₀ : State}
    {f : IsaWitness.Std.Form} (d : FormData f) (x : d.Fields) (lim : Limits)
    (data : Export.data f = some d) (st : Static lim d)
    (sub : shortReads ⊆ R) (floor : f.seeFloor = none) (pos : 0 < f.seeIndex)
    (kit : Kit Rel Stop R replayWrites @okCall)
    (ref : CertiFFI.Card.Walk.Unfaulted r.regs) (act : CertiFFI.Card.Walk.Unfaulted a₀.regs)
    (wr : ∀ l ∈ d.writes, l ∈ accessWrites)
    {ks : List Nat} {q : Prog}
    (eq : ∀ c ∈ d.cases, SingleCase f.seeIndex ks q (c.prog real x))
    {op : MemOp} {allow : ∀ {α : Type}, (AccessDescriptor → Mem.Call α) → Prop}
    (calls : GprCalls Rel Stop r.mem a₀.mem (Register.SEE.set f.seeIndex r.regs)
      (Register.SEE.set f.seeIndex a₀.regs) op @allow)
    (late : LateCalls (fun s => s = Register.SEE.set f.seeIndex r.regs) r.mem op @allow)
    (shape : AccessProgram (fun s => s = Register.SEE.set f.seeIndex r.regs) @allow op q) :
    SiteAt real Rel Stop R @okCall r a₀ (d.encode x) := by
  refine ⟨f,d,lim,x,data,st,rfl,floor,pos,?_⟩
  intro c hc
  have small := kit.restrict (S := shortReads) fun _ hl => sub hl
  refine ReadyAt.single small ref act (eq c hc) ?_
  have w : q.Writes accessWrites := by
    have v := I0.valid f d (by rw [hI0]; exact data)
    have bound := IsaWitness.ModelIface.Core.Export.CardProg.writes_mono wr (v.writes_ok c hc real x)
    obtain ⟨b,hb⟩ := eq c hc
    rw [hb] at bound
    cases bound with | setRegs _ body =>
      have h := unbumps (ks := ks) body
      cases b
      · exact h
      · cases h with | test _ tail => exact tail
  exact ⟨(fun _ fr safe => fitsAccess small calls shape fr w safe),lateAccess late shape⟩

theorem accessSite {real : Type} [Sail.SailReal real] {r a₀ : State}
    {f : IsaWitness.Std.Form} (d : FormData f) (x : d.Fields) (lim : Limits)
    (data : Export.data f = some d) (st : Static lim d)
    (sub : shortReads ⊆ R) (floor : f.seeFloor = none) (pos : 0 < f.seeIndex)
    (kit : Kit Rel Stop R replayWrites @okCall)
    (ref : CertiFFI.Card.Walk.Unfaulted r.regs) (act : CertiFFI.Card.Walk.Unfaulted a₀.regs)
    (wr : ∀ l ∈ d.writes, l ∈ accessWrites)
    {ks : List Nat} {E : IsaWitness.Forms.Impl.BtiStep.ExecSpec d.Fields}
    (eq : d.cases = cases E f.seeIndex ks)
    {op : MemOp} {allow : ∀ {α : Type}, (AccessDescriptor → Mem.Call α) → Prop}
    (calls : GprCalls Rel Stop r.mem a₀.mem (Register.SEE.set f.seeIndex r.regs)
      (Register.SEE.set f.seeIndex a₀.regs) op @allow)
    (late : LateCalls (fun s => s = Register.SEE.set f.seeIndex r.regs) r.mem op @allow)
    (shape : AccessProgram (fun s => s = Register.SEE.set f.seeIndex r.regs) @allow op (E.prog x)) :
    SiteAt real Rel Stop R @okCall r a₀ (d.encode x) := by
  refine accessSingle d x lim data st sub floor pos kit ref act wr (ks := ks) ?_ calls late shape
  intro c hc
  rw [eq] at hc
  simp only [cases,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

end CertiFFI.Card.Interrupt.Replay
end
