/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitLdpExact
public import CertiFFI.Card.Rules.Release.TwoRun.LdpWord
public import CertiFFI.Card.Rules.Release.Export.SvebLdpRead

/-! Observation frame across the paired read and the big-endian suffix. -/
open IsaWitness.Release.Export.SvebM1b (PlannedReadPost run_setRegs run_test)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.LdpExact
open IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Std.Leak
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore
open CertiFFI.Card.Rules.Release.Export KitLdpExact KitTwoRunStep SvebM1b LdpWord
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 40000

/-- Observation obligation for a pair of actual successful reads, including
the endian suffix. The scope is unary so it can travel with each execution. -/
def PairEventsN (n : Nat) (scope : (Nat → Prop) → BitVec 64 → Bool → State → Prop) : Prop :=
  ∀
    {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs} {I : State → Prop}
    (_inv : LdpStepInv pubMem r₀ I)
    (_ctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (_sub : ∀ l ∈ cyclePubE, (∀ i, l ≠ .gpr i) → l ∈ pub)
    (_igp : Loc.bBool .InGuardedPage ∈ pub)
    {s t x y : State} {va : BitVec 64} {tc : Bool} {D : AccessDescriptor}
    {a b : BitVec (n * 8)}
    (_lo : SLow ⟨aluLab pub pubMem, I⟩ s t)
    (_sys : Agree sysReadsNs s.regs t.regs)
    (_ls : scope pubMem va tc s) (_lt : scope pubMem va tc t)
    (_res : x.regs = s.regs) (_ret : y.regs = t.regs)
    (_left : (Call.mem (Mem.Call.readP va n
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc D s.regs) true)).run s = .ok a x)
    (_right : (Call.mem (Mem.Call.readP va n
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc D t.regs) true)).run t = .ok b y),
    SameObs eraseValue s (after x) t (after y) ∧
    (after x).choiceState = (after y).choiceState ∧ (after x).choiceOcc = (after y).choiceOcc ∧
    (∀ p, pubMem p → (after x).mem.get? p = (after y).mem.get? p)

abbrev PairEvents := PairEventsN 16

theorem observe [Reads.Facts]
    {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs} {I : State → Prop}
    (inv : LdpStepInv pubMem r₀ I)
    (ctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (sub : ∀ l ∈ cyclePubE, (∀ i, l ≠ .gpr i) → l ∈ pub)
    (igp : Loc.bBool .InGuardedPage ∈ pub)
    {s t x y : State} {va : BitVec 64} {tc : Bool} {D : AccessDescriptor}
    {len : Nat} (size : len = 8 ∨ len = 16) {a b : BitVec (len * 8)}
    (lo : SLow ⟨aluLab pub pubMem, I⟩ s t)
    (sys : Agree sysReadsNs s.regs t.regs)
    (ls : PairAlignedInScopeAtP va len tc s) (lt : PairAlignedInScopeAtP va len tc t)
    (res : x.regs = s.regs) (ret : y.regs = t.regs)
    (left : (Call.mem (Mem.Call.readP va len
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc D s.regs) true)).run s = .ok a x)
    (right : (Call.mem (Mem.Call.readP va len
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc D t.regs) true)).run t = .ok b y) :
    SameObs eraseValue s (after x) t (after y) ∧
    (after x).choiceState = (after y).choiceState ∧ (after x).choiceOcc = (after y).choiceOcc ∧
    (∀ p, pubMem p → (after x).mem.get? p = (after y).mem.get? p) := by
  have pair := memReadP_spairAtE_dischargedWH inv.loadReady
    (walk_of_inv inv sub igp) inv.sameRegs inv.leafUpdate ctl va len tc size
    _ ⟨D,s.regs,rfl,inv.accRegs s lo.2.1⟩ lo ls lt
  rw [← KitStpExact.load_descriptor_eq sys tc D] at right
  unfold SPairAtE at pair
  rw [show IsaWitness.Std.Mem.accGPR0 .MemOp_LOAD false false tc D s.regs =
    IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc D s.regs from rfl,left,right] at pair
  obtain ⟨_,obs,low⟩ := pair
  have oc := after_occ low.1.occ (show Agree sysReadsNs x.regs y.regs by rw [res,ret]; exact sys)
  refine ⟨?_,?_,oc,?_⟩
  · unfold SameObs
    rw [after_eq,after_eq,skipState_events,skipState_events]
    exact obs
  · rw [after_eq,after_eq,skipState_choiceState,skipState_choiceState]
    exact low.1.choice
  rw [after_eq,after_eq,skipState_mem,skipState_mem]
  exact low.1.mem

open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit

structure Op where
  form : Form
  data : FormData form
  fields : data.Fields
  post : Bool
  tag : Bool
  rn : BitVec 5
  rt : BitVec 5
  rt2 : BitVec 5
  off : BitVec 64
  width : Nat
  size : pbytes2 width = 8 ∨ pbytes2 width = 16
  shape : ∀ c ∈ data.cases, ∃ b : Bool,
    c.prog Rat fields = IsaWitness.Forms.Impl.BtiStep.decodePrefix form.seeIndex []
      (IsaWitness.Forms.Impl.EodCases.eodW b
        (pairLoadProg width false rn rt rt2 off post post false false tag))

def offset (x : LdpOffset.Fields) (sf : x.sf = 1#1) (ov : LdpOffset.ovLDP x = false) : Op :=
  ⟨LdpOffset.form,LdpOffset.data,x,false,LdpOffset.tc x,x.Rn,x.Rt,x.Rt2,LdpOffset.offset x,
    64,Or.inr rfl,ldp_shape x sf ov Rat⟩

def postIndex (x : LdpPost.Fields) (sf : x.sf = 1#1)
    (wb : LdpPost.ovWB x = false) (ov : LdpPost.ovLDP x = false) : Op :=
  ⟨LdpPost.form,LdpPost.data,x,true,LdpPost.tc x,x.Rn,x.Rt,x.Rt2,LdpPost.offset x,
    64,Or.inr rfl,KitLdpPost.ldpPost_shape x sf wb ov Rat⟩

def narrow (x : LdpOffset.Fields) (sf : x.sf = 0#1) (ov : LdpOffset.ovLDP x = false) : Op :=
  ⟨LdpOffset.form,LdpOffset.data,x,false,LdpOffset.tc x,x.Rn,x.Rt,x.Rt2,LdpOffset.offset x,
    32,Or.inl rfl,by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨false,by simp [IsaWitness.Forms.Impl.EodCases.caseB, LdpOffset.D, pairOverlapLD,ldpOverlap,
          LdpOffset.ovWB,ov,LdpOffset.dsz,sf]⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨true,by simp [IsaWitness.Forms.Impl.EodCases.caseB, LdpOffset.D, pairOverlapLD,ldpOverlap,
          LdpOffset.ovWB,ov,LdpOffset.dsz,sf]⟩
      cases hc⟩

def len (x : Op) := pbytes2 x.width

theorem offset_len (x : LdpOffset.Fields) (sf : x.sf = 1#1) (ov : LdpOffset.ovLDP x = false) :
    len (offset x sf ov) = 16 := by
  unfold len
  rw [show (offset x sf ov).width = 64 from rfl]
  exact (rfl : pbytes2 64 = 16)

def word (x : Op) := x.data.encode x.fields
def seen (x : Op) (s : State) : State := {s with regs := Register.SEE.set x.form.seeIndex s.regs}
def start (x : Op) (s : State) := enter x.rn (seen x s)
def addr (x : Op) (s : State) := address x.post x.rn x.off (seen x s)
def desc (x : Op) (s : State) (D : AccessDescriptor) :=
  IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false x.tag D (seen x s).regs
def finish (x : Op) (s : State) (v : BitVec (len x * 8)) (u : State) :=
  {after u with regs := result x.width x.post x.rn x.rt x.rt2 x.off (seen x s) v u.regs}

structure Ready (x : Op) (s : State) : Prop where
  user : UserReady x.form s
  off : Debug.Off s
  bti : btiFault (seen x s) = false
  sp : x.rn.toNat = 31 → spBad (seen x s).regs = false
  lse : featureAt (seen x s).regs .FEAT_LSE2 = true
  ok : ∀ D, ReadReady (start x s) (addr x s) (desc x s D) (len x) true

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord

theorem execute {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    {x : Op} (hv : FormValid x.data Q V) {s : State} (h : Ready x s) {D : AccessDescriptor}
    (draw : KitStpExact.drawn (seen x s) D) :
    ∃ a u, (Call.mem (Mem.Call.readP (addr x s) (len x) (desc x s D) true)).run (start x s) =
      .ok a u ∧ PlannedReadPost (start x s) (addr x s) (len x) a u ∧
      (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit) s = .ok () (finish x s a u) := by
  obtain ⟨a,u,left,post⟩ := plannedRead_run (h.ok D)
  refine ⟨a,u,left,post,?_⟩
  obtain ⟨c,hc,ctx⟩ := hv.covers s h.user
  have st := hv.step
  unfold FormData.Step at st
  have dec : (__DecodeA64 (real := Rat) s.regs._PC.toNat (word x) : SailM Unit) s =
      (c.prog Rat x.fields).run s := by
    split at st <;> exact st c hc Rat x.fields _ s h.user ctx
  have body := KitLdpExact.run x.width x.rn x.rt x.rt2 x.off x.post x.tag (seen x s) h.sp h.lse D draw a u left
  have out : (c.prog Rat x.fields).run s = .ok () (finish x s a u) := by
    obtain ⟨b,eq⟩ := x.shape c hc
    rw [eq]
    unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix IsaWitness.Forms.Impl.EodCases.eodW
    rw [run_setRegs]
    cases b
    · exact body
    · change (Prog.test btiFault _ _).run (seen x s) = _
      rw [run_test,h.bti]
      exact body
  rw [Decode.decodeExecute_eq_of_noSee _ s h.off (by rw [dec,out]; trivial)]
  exact dec.trans out

theorem decodeWith [Reads.Facts]
    {S : (Nat → Prop) → BitVec 64 → Bool → State → Prop} {x : Op} (events : PairEventsN (len x) S)
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid x.data Q V)
    {pub out : List Loc} {pubMem : Nat → Prop} {r₀ : Regs} {I J A : State → Prop}
    (inv : LdpStepInv pubMem r₀ I)
    (ctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (sub : ∀ l ∈ cyclePubE, (∀ i, l ≠ .gpr i) → l ∈ pub)
    (igp : Loc.bBool .InGuardedPage ∈ pub)
    (ready : ∀ s, A s → Ready x s)
    (scope : ∀ s, A s → S pubMem (addr x s) x.tag (start x s))
    (pre : ∀ s t, SLow ⟨⟨pub,pubMem,fun _ => True⟩,A⟩ s t →
      Low (aluLab pub pubMem) (seen x s) (seen x t) ∧
      Agree sysReadsNs (seen x s).regs (seen x t).regs ∧
      I (start x s) ∧ I (start x t) ∧ addr x s = addr x t)
    (post : ∀ s t, SLow ⟨⟨pub,pubMem,fun _ => True⟩,A⟩ s t → ∀ a u b v,
      PlannedReadPost (start x s) (addr x s) (len x) a u →
      PlannedReadPost (start x t) (addr x t) (len x) b v →
      Agree out (finish x s a u).regs (finish x t b v).regs)
    (endInv : ∀ s, A s → ∀ a u, PlannedReadPost (start x s) (addr x s) (len x) a u →
      J (finish x s a u)) :
    SPairM eraseValue ⟨⟨pub,pubMem,fun _ => True⟩,A⟩ ⟨⟨pub,pubMem,fun _ => True⟩,A⟩ ⟨⟨out,pubMem,fun _ => True⟩,J⟩ Eq
      (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (word x)) ∧
    ∀ s, A s → ∃ u, (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit) s =
      .ok () u := by
  constructor
  · intro s t low
    obtain ⟨front,sys,is,it,va⟩ := pre s t low
    have mid : SLow ⟨aluLab pub pubMem,I⟩ (start x s) (start x t) :=
      ⟨enter_low x.rn front sys,is,it⟩
    obtain ⟨D,ds,dt⟩ := KitStpExact.paired front.choice front.occ
    obtain ⟨a,u,left,pu,ex⟩ := execute hv (ready s low.2.1) ds
    obtain ⟨b,v,right,pv,ey⟩ := execute hv (ready t low.2.2) dt
    have alt := scope t low.2.2
    rw [← va] at alt right
    have reg (q : State) : (start x q).regs = (seen x q).regs := by
      unfold start
      rw [enter_eq,KitTwoRunStep.skipState_regs]
    have sys' : Agree sysReadsNs (start x s).regs (start x t).regs := by
      rw [reg,reg]
      exact sys
    unfold desc at left right
    rw [← reg s] at left
    rw [← reg t] at right
    obtain ⟨obs,choice,occ,mem⟩ :=
      events inv ctl sub igp mid sys' (scope s low.2.1) alt pu.1 pv.1 left right
    unfold SPairAt
    rw [ex,ey]
    refine ⟨rfl,?_,⟨post s t low a u b v pu pv,choice,occ,mem,trivial,trivial⟩,
      endInv s low.2.1 a u pu,endInv t low.2.2 b v pv⟩
    unfold SameObs start at obs
    rw [enter_eq,enter_eq,skipState_events,skipState_events] at obs
    exact obs
  · intro s hs
    obtain ⟨_,d,_⟩ := KitStpExact.paired (s := seen x s) (t := seen x s) rfl rfl
    obtain ⟨_,_,_,_,e⟩ := execute hv (ready s hs) d
    exact ⟨_,e⟩

theorem decode [Reads.Facts]
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    {x : Op} (hv : FormValid x.data Q V)
    {pub out : List Loc} {pubMem : Nat → Prop} {r₀ : Regs} {I J A : State → Prop}
    (inv : LdpStepInv pubMem r₀ I)
    (ctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (sub : ∀ l ∈ cyclePubE, (∀ i, l ≠ .gpr i) → l ∈ pub)
    (igp : Loc.bBool .InGuardedPage ∈ pub)
    (ready : ∀ s, A s → Ready x s)
    (scope : ∀ s, A s → PairAlignedInScopeAtP (addr x s) (len x) x.tag (start x s))
    (pre : ∀ s t, SLow ⟨⟨pub,pubMem,fun _ => True⟩,A⟩ s t →
      Low (aluLab pub pubMem) (seen x s) (seen x t) ∧
      Agree sysReadsNs (seen x s).regs (seen x t).regs ∧
      I (start x s) ∧ I (start x t) ∧ addr x s = addr x t)
    (post : ∀ s t, SLow ⟨⟨pub,pubMem,fun _ => True⟩,A⟩ s t → ∀ a u b v,
      PlannedReadPost (start x s) (addr x s) (len x) a u →
      PlannedReadPost (start x t) (addr x t) (len x) b v →
      Agree out (finish x s a u).regs (finish x t b v).regs)
    (endInv : ∀ s, A s → ∀ a u, PlannedReadPost (start x s) (addr x s) (len x) a u →
      J (finish x s a u)) :
    SPairM eraseValue ⟨⟨pub,pubMem,fun _ => True⟩,A⟩ ⟨⟨pub,pubMem,fun _ => True⟩,A⟩ ⟨⟨out,pubMem,fun _ => True⟩,J⟩ Eq
      (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (word x)) ∧
    ∀ s, A s → ∃ u, (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit) s =
      .ok () u := by
  refine decodeWith (S := fun _ va tc s => PairAlignedInScopeAtP va (len x) tc s)
    ?_ hv inv ctl sub igp ready scope pre post endInv
  intro pub mem r I i c u g s t v y va tc D a b h sys l m rx ry left right
  exact observe i c u g x.size h sys l m rx ry left right

end CertiFFI.Card.Rules.Release.TwoRun.LdpExact
end
