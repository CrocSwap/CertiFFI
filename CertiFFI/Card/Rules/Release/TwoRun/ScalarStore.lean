/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.WriteCallPlan
public import CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
public import CertiFFI.Card.Rules.Release.Export.KitStoreExact

/-! Exact execution of unsigned-offset scalar stores, including the state entering the memory call. -/
open IsaWitness.Release.Export.SvebM1b (run_setRegs run_test)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.ScalarStore
open IsaWitness.Release.TwoRun
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Forms.Impl
open CertiFFI.Card.Rules.Release.Export KitStore KitLoad KitStoreExact KitTwoRunStep
open IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads


open IsaWitness.Forms
open IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore
open CertiFFI.Card.Rules.Release.Export.SvebM1b

structure Op where
  form : Form
  data : FormData form
  fields : data.Fields
  exec : IsaWitness.Forms.Impl.BtiStep.ExecSpec data.Fields
  dsz : Nat
  rn : BitVec 5
  rt : BitVec 5
  offset : BitVec 64
  base : rn.toNat ≠ 31
  k1 : Nat
  k2 : Nat
  k3 : Nat
  cases_eq : data.cases = IsaWitness.Forms.Impl.BtiStep.cases exec form.seeIndex [k1,k2,k3]
  shape : exec.prog fields = IsaWitness.Forms.Impl.LdstKit.storeUProg dsz rn rt offset

def n (x : Op) := IsaWitness.Forms.Impl.LdstKit.dbytes x.dsz
def word (x : Op) := x.data.encode x.fields
def seen (x : Op) (s : State) : State :=
  skipState [x.k1,x.k2,x.k3] {s with regs := Register.SEE.set x.form.seeIndex s.regs}
def start (x : Op) (s : State) := before (seen x s)
def addr (x : Op) (s : State) := IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.rn (seen x s).regs + x.offset
def desc (x : Op) (s : State) (D : AccessDescriptor) :=
  IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false true D (seen x s).regs
def payload (x : Op) (s : State) : BitVec (n x * 8) :=
  Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData x.dsz x.rt (seen x s).regs)
def finish (u : State) : State := {u with regs := storeRegs u.regs}

structure Ready (x : Op) (s : State) : Prop where
  user : UserReady x.form s
  off : Debug.Off s
  bti : btiFault (seen x s) = false
  align : isAligned (addr x s) (n x) = true
  write : ∀ D, WriteReady (start x s) (addr x s) (desc x s D) (n x) false false

theorem execute {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    {x : Op} (hv : FormValid x.data Q V) {s : State} (h : Ready x s) {D : AccessDescriptor}
    (draw : drawn (seen x s) D) :
    ∃ u, (Mem.Call.write (addr x s) (n x) (desc x s D) (payload x s)).run (start x s) =
        .ok () u ∧ u.regs = (seen x s).regs ∧
      (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit) s =
        .ok () (finish u) := by
  obtain ⟨_,_,I,A,M,size,_,_,pl,ok,le,_⟩ := h.write D
  obtain ⟨u,run,reg,_⟩ := writeCallPlan I A M size pl ok le rfl rfl h.align (payload x s)
  have eq : u.regs = (seen x s).regs := reg.trans (KitTwoRunStep.skipState_regs _ _)
  refine ⟨u,run,eq,?_⟩
  obtain ⟨c,hc,ctx⟩ := hv.covers s h.user
  have st := hv.step
  unfold FormData.Step at st
  have dec : (__DecodeA64 (real := Rat) s.regs._PC.toNat (word x) : SailM Unit) s =
      (c.prog Rat x.fields).run s := by
    split at st <;> exact st c hc Rat x.fields _ s h.user ctx
  have body := KitStoreExact.run x.dsz x.rn x.rt x.offset x.base (seen x s) D draw u run
  have out : (c.prog Rat x.fields).run s = .ok () (finish u) := by
    rw [x.cases_eq] at hc
    have hp := btiCaseProg_cases x.exec x.form.seeIndex [x.k1,x.k2,x.k3] Rat x.fields c hc
    rcases hp with hp|hp
    · rw [hp,x.shape]
      exact body
    · rw [hp,x.shape]
      unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix
      rw [run_setRegs]
      change (Prog.test btiFault _ _).run (seen x s) = _
      rw [run_test,h.bti]
      exact body
  rw [Decode.decodeExecute_eq_of_noSee _ s h.off (by rw [dec,out]; trivial)]
  exact dec.trans out

def WriteEvents : Prop :=
  ∀ {L : Lab} {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor},
    Low L s t → WalkCongr.WalkRegsEqHDE s.regs t.regs →
    LoadReady L.pubMem s → LoadReady L.pubMem t →
    WriteReady s va acc n false false → WriteReady t va acc n false false →
    acc.acctype = .AccessType_GPR → (acc.acqsc || acc.acqpc || acc.relsc) = false →
    isAligned va n = true → ∀ a b : BitVec (n * 8),
    ∃ x y, (Mem.Call.write va n acc a).run s = .ok () x ∧
      (Mem.Call.write va n acc b).run t = .ok () y ∧
      x.choiceOcc = y.choiceOcc ∧ SameObs eraseValue s x t y

theorem calls (events : WriteEvents) {L : Lab} {s t u v : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {a b : BitVec (n * 8)}
    (lo : Low L s t) (walk : WalkCongr.WalkRegsEqHDE s.regs t.regs)
    (rs : LoadReady L.pubMem s) (rt : LoadReady L.pubMem t)
    (safe : StoreFrame.Private L.pubMem s va n ∨ a = b)
    (ws : WriteReady s va acc n false false) (wt : WriteReady t va acc n false false)
    (gpr : acc.acctype = .AccessType_GPR)
    (plain : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (al : isAligned va n = true)
    (left : (Mem.Call.write va n acc a).run s = .ok () u)
    (right : (Mem.Call.write va n acc b).run t = .ok () v) :
    SameObs eraseValue s u t v ∧ u.choiceState = v.choiceState ∧ u.choiceOcc = v.choiceOcc ∧
    ∀ p, L.pubMem p → u.mem.get? p = v.mem.get? p := by
  obtain ⟨_,_,l,r,oc,obs⟩ := events lo walk rs rt ws wt gpr plain al a b
  rw [left] at l
  rw [right] at r
  cases l
  cases r
  have l' : (Mem.Call.writeP va n acc false a).run s = .ok () u := left
  have r' : (Mem.Call.writeP va n acc false b).run t = .ok () v := right
  exact ⟨obs, (StoreFrame.choice_after ws plain l').trans
    (lo.choice.trans (StoreFrame.choice_after wt plain r').symm),oc,
    StoreFrame.mem_after lo walk rs.tables safe ws wt l' r'⟩

def postRegs (x : Op) (s : State) := storeRegs (seen x s).regs

theorem decode [Reads.Facts] (events : WriteEvents)
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    {x : Op} (hv : FormValid x.data Q V) {L : Lab} {I J : State → Prop}
    (ready : ∀ s, I s → Ready x s)
    (load : ∀ s, I s → LoadReady L.pubMem (start x s))
    (priv : ∀ s, I s → StoreFrame.Private L.pubMem (start x s) (addr x s) (n x))
    (pre : ∀ s t, SLow ⟨L,I⟩ s t → Low L (seen x s) (seen x t) ∧
      Agree sysReadsNs (seen x s).regs (seen x t).regs ∧
      WalkCongr.WalkRegsEqHDE (start x s).regs (start x t).regs ∧ addr x s = addr x t)
    (post : ∀ s t, SLow ⟨L,I⟩ s t → Agree L.pub (postRegs x s) (postRegs x t))
    (inv : ∀ s, I s → L.inv (postRegs x s))
    (endInv : ∀ s u, I s → u.regs = postRegs x s → J u) :
    SPairM eraseValue ⟨L,I⟩ ⟨L,I⟩ ⟨L,J⟩ Eq
      (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (word x)) ∧
    ∀ s, I s → ∃ u, (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit) s =
      .ok () u := by
  constructor
  · intro s t low
    obtain ⟨front,sys,walk,va⟩ := pre s t low
    have mid : Low L (start x s) (start x t) := before_low front sys
    obtain ⟨D,ds,dt⟩ := paired front.choice front.occ
    obtain ⟨u,left,ru,ex⟩ := execute hv (ready s low.2.1) ds
    obtain ⟨v,right,rv,ey⟩ := execute hv (ready t low.2.2) dt
    have same : desc x s D = desc x t D := KitStpExact.descriptor_eq sys _ _
    have wr := (ready t low.2.2).write D
    rw [← va, ← same] at wr right
    obtain ⟨obs,choice,occ,mem⟩ := calls events mid walk (load s low.2.1) (load t low.2.2)
      (.inl (priv s low.2.1)) ((ready s low.2.1).write D) wr rfl rfl (ready s low.2.1).align left right
    have eu : (finish u).regs = postRegs x s := by unfold finish postRegs; simp only [ru]
    have ev : (finish v).regs = postRegs x t := by unfold finish postRegs; simp only [rv]
    unfold SPairAt
    rw [ex,ey]
    refine ⟨rfl,?_,⟨?_,choice,occ,mem,?_,?_⟩,endInv _ _ low.2.1 eu,endInv _ _ low.2.2 ev⟩
    · unfold SameObs start before at obs
      rw [skipState_events,skipState_events] at obs
      exact obs
    · rw [eu,ev]
      exact post s t low
    · rw [eu]
      exact inv s low.2.1
    · rw [ev]
      exact inv t low.2.2
  · intro s hs
    obtain ⟨_,d,_⟩ := paired (s := seen x s) (t := seen x s) rfl rfl
    obtain ⟨_,_,_,e⟩ := execute hv (ready s hs) d
    exact ⟨_,e⟩

end CertiFFI.Card.Rules.Release.TwoRun.ScalarStore
end
