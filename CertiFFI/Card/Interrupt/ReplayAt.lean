/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.BtypeFree
public import CertiFFI.Card.Interrupt.Decode
public import CertiFFI.Card.Interrupt.Late
public import CertiFFI.Card.Walk.Unfaulted
public import IsaWitness.ModelIface.Core.Export.CardProg
public import CertiFFI.Card.Interrupt.ReplayWrites
public import CertiFFI.Card.Rules.Release.Export.LineCert.SingleMode

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl.BtiStep (bumps decodePrefix)
open IsaWitness.Forms.Impl.EodCases (eodW)
open CertiFFI.Card.Rules.Release.Export.LineCert (SingleCase)
open CertiFFI.Card.Walk (Unfaulted)
set_option autoImplicit false

variable {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}

theorem Kit.restrict (kit : Kit Rel Stop R replayWrites @okCall)
    {S : List Loc} (sub : ∀ l ∈ S, l ∈ R) : Kit Rel Stop S replayWrites @okCall :=
  { kit with agree := fun r a h => (kit.agree r a h).sub sub }

/-- Track both input memories and register files up to the first call.
The decoder changes SEE before entering the execution program. -/
structure ReadyAt (Rel : State → State → Prop)
    (Stop : State → State → State → exception → State → Prop)
    (R : List Loc) (am : Memory) (ar : Regs)
    (mem : Memory) (r : Regs) (p : Prog) : Prop where
  fits : HostReads R p → p.FramesOK → p.DrawsSafe →
    FromInputs Rel Stop mem am r ar p
  late : p.DrawsSafe → Late (fun x => x = r) mem p

variable {mem am : Memory} {ar : Regs}

theorem ReadyAt.bumpsOf {S : List Loc} (kit : Kit Rel Stop S replayWrites @okCall)
    {r : Regs} {p : Prog} (h : ReadyAt Rel Stop R am ar mem r p)
    (ks : List Nat) : ReadyAt Rel Stop R am ar mem r (bumps ks p) := by
  induction ks with
  | nil => exact h
  | cons k ks ih =>
    refine ⟨?_, ?_⟩
    case refine_2 =>
      intro safe s t g same run
      change (Prog.bump k (bumps ks p)).run s = _ at run
      rw [IsaWitness.Std.Prog.run_bump] at run
      exact ih.late safe (bumpState k s) t g same run
    intro rd fr safe
    cases rd with | bump rd =>
    cases fr with | bump fr =>
    exact FromInputs.bump kit (ih.fits rd fr safe)

/-- A program that does not look at the EL1 registers need not agree on them. -/
theorem ReadyAt.blind {ls : List Loc} (apart : Apart ls) {r : Regs} {p : Prog} (b : Blind p)
    (h : ReadyAt Rel Stop (ls.filter fun l => decide (l ∉ guestFields)) am ar mem r p) :
    ReadyAt Rel Stop ls am ar mem r p :=
  ⟨fun rd => h.fits (b.reads apart rd),h.late⟩

/-- A program that ignores BTYPE needs no agreement on it. -/
theorem ReadyAt.opened {r : Regs} {p : Prog} (free : BtypeFree p)
    (h : ReadyAt Rel Stop (openReads R) am ar mem r p) : ReadyAt Rel Stop R am ar mem r p :=
  ⟨fun rd => h.fits (free.reads rd),h.late⟩

/-- Neither input takes the branch-target fault. Their BTYPE may differ. -/
theorem ReadyAt.single {S : List Loc} (kit : Kit Rel Stop S replayWrites @okCall)
    {r : Regs} {p q : Prog} {see : Int} {ks : List Nat}
    (ref : Unfaulted r) (act : Unfaulted ar) (sc : SingleCase see ks q p)
    (h : ReadyAt Rel Stop R am (Register.SEE.set see ar) mem (Register.SEE.set see r) q) :
    ReadyAt Rel Stop R am ar mem r p := by
  obtain ⟨b,rfl⟩ := sc
  have he : ReadyAt Rel Stop R am (Register.SEE.set see ar) mem (Register.SEE.set see r) (eodW b q) := by
    cases b
    · exact h
    · refine ⟨?_, ?_⟩
      case refine_2 =>
        intro safe s t g same err
        change (Prog.test btiFault _ q).run s = _ at err
        rw [IsaWitness.Std.Prog.run_test,ite_eq_right (by simp [ref.see see s g])] at err
        exact h.late safe.2 s t g same err
      intro rd fr safe
      cases rd with | test _ _ rd =>
      cases fr with | test _ fr =>
      intro s a t g inp rel run
      change (Prog.test btiFault _ q).run s = _ at run
      rw [IsaWitness.Std.Prog.run_test,ref.see see s g,ite_eq_right (by decide)] at run
      unfold Ends eodW
      simp only [IsaWitness.Std.Prog.run_test,act.see see a inp.regs,Bool.false_eq_true,↓reduceIte]
      exact h.fits rd fr safe.2 s a t g inp rel run
  have hb := he.bumpsOf kit ks
  refine ⟨?_, ?_⟩
  case refine_2 =>
    intro safe s t eq same err
    unfold decodePrefix at err
    rw [IsaWitness.Std.Prog.run_setRegs] at err
    exact hb.late safe {s with regs := Register.SEE.set see s.regs} t
      (congrArg (Register.SEE.set see) eq) same err
  intro rd fr safe
  cases rd with | setRegs _ rd =>
  cases fr with | setRegs frame fr =>
  intro s a t g inp rel run
  have rel1 := kit.setRegs (fun _ => Register.SEE.set see) _ s a frame (by decide +kernel)
    (by
      intro l hl
      simp only [IsaWitness.Forms.Impl.BtiStep.seeFootprint,List.mem_singleton] at hl
      subst hl
      simp [Loc.copy,Register.SEE]) rel
  exact hb.fits rd fr safe {s with regs := Register.SEE.set see s.regs}
    {a with regs := Register.SEE.set see a.regs} t (congrArg (Register.SEE.set see) g)
    ⟨inp.left,inp.right,congrArg (Register.SEE.set see) inp.regs⟩ rel1 run

open IsaWitness.Forms.Impl.BtiStep (ExecSpec cases)

theorem ReadyAt.atCases {real : Type} [Sail.SailReal real] {S : List Loc}
    (kit : Kit Rel Stop S replayWrites @okCall)
    {r : Regs} {see : Int} {ks : List Nat} {F : Type} {E : ExecSpec F} {x : F}
    (ref : Unfaulted r) (act : Unfaulted ar)
    (h : ReadyAt Rel Stop R am (Register.SEE.set see ar) mem (Register.SEE.set see r) (E.prog x))
    {c : Case F} (hc : c ∈ cases E see ks) : ReadyAt Rel Stop R am ar mem r (c.prog real x) := by
  apply ReadyAt.single kit ref act _ h (ks := ks)
  simp only [cases,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

theorem ReadyAt.fault {r : Regs} :
    ReadyAt Rel Stop R am ar mem r (.raise fun _ => .Error_Undefined ()) := by
  refine ⟨fun _ _ _ s a t _ _ _ run => ?_,fun _ s t _ _ err => ?_⟩
  · rw [IsaWitness.Std.Prog.run_raise] at run
    cases run
  · rw [IsaWitness.Std.Prog.run_raise] at err
    cases err

open IsaWitness.Forms
/-- Residue for a word at the reference decoder input. -/
def SiteAt (real : Type) [Sail.SailReal real] (Rel : State → State → Prop)
    (Stop : State → State → State → exception → State → Prop)
    (_R : List Loc) (_okCall : {α : Type} → State → Call α → Prop)
    (r a : State) (w : BitVec 32) : Prop :=
  ∃ (f : IsaWitness.Std.Form) (d : FormData f) (lim : Limits) (x : d.Fields),
    Export.data f = some d ∧ Static lim d ∧ d.encode x = w ∧
    f.seeFloor = none ∧ 0 < f.seeIndex ∧
    ∀ c ∈ d.cases, ReadyAt Rel Stop d.reads a.mem a.regs r.mem r.regs (c.prog real x)

open Sail ArmFull ArmFull.Functions in
theorem SiteAt.decoded {real : Type} [Sail.SailReal real] {r a t : State} {w : BitVec 32}
    (site : SiteAt real Rel Stop R @okCall r a w)
    (rel : Rel r a) (feat : r.regs.FeatureImpl = a.regs.FeatureImpl)
    (ready : ∀ f : IsaWitness.Std.Form, f.seeFloor = none → 0 < f.seeIndex → UserReady f r ∧ UserReady f a)
    (ref : (__DecodeA64 (real := real) r.regs._PC.toNat w : SailM Unit) r = .ok () t) :
    Decoded real Rel Stop w t a := by
  obtain ⟨f,d,lim,x,data,st,rfl,floor,pos,all⟩ := site
  obtain ⟨rr,ra⟩ := ready f floor pos
  obtain ⟨step,c,hc,cr,ca,rd,fr,_,_,_,safe⟩ := st.select (real := real) data x rr feat
  have h := all c hc
  simp only [FormData.Step, st.plain, Bool.false_eq_true, ↓reduceIte] at step
  rw [step c hc real x _ r rr cr] at ref
  unfold Decoded
  rw [step c hc real x _ a ra ca]
  exact h.fits (.of rd) fr safe r a t rfl ⟨rfl,rfl,rfl⟩ rel ref

open Sail ArmFull ArmFull.Functions in
theorem SiteAt.late {real : Type} [Sail.SailReal real] {r a : State} {w : BitVec 32}
    (site : SiteAt real Rel Stop R @okCall r a w)
    (ready : ∀ f : IsaWitness.Std.Form, f.seeFloor = none → 0 < f.seeIndex → UserReady f r)
    (t : State) (err : (__DecodeA64 (real := real) r.regs._PC.toNat w : SailM Unit) r =
      .error (.User (.Error_ExceptionTaken ())) t) : t.regs.PSTATE.EL ≠ 0#2 := by
  obtain ⟨f,d,lim,x,data,st,rfl,floor,pos,all⟩ := site
  have rr := ready f floor pos
  obtain ⟨step,c,hc,cr,_,_,_,_,_,_,safe⟩ := st.select (real := real) (t := r) data x rr rfl
  simp only [FormData.Step,st.plain,Bool.false_eq_true,↓reduceIte] at step
  rw [step c hc real x _ r rr cr] at err
  exact (all c hc).late safe r t rfl rfl err

end CertiFFI.Card.Interrupt.Replay
end
