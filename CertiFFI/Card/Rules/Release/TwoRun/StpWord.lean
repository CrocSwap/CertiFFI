/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
public import CertiFFI.Card.Rules.Release.Export.KitStpExact

/-! Exact execution of signed-offset STP, including the state entering the memory call. -/
open IsaWitness.Release.Export.KitLdpPost (baseVal)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.StpWord
open IsaWitness.Release.TwoRun
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Forms.Impl
open CertiFFI.Card.Rules.Release.Export KitLdpPost KitStp KitStpExact KitTwoRunStep
open IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

def seen (s : State) : State := { s with regs := Register.SEE.set form.seeIndex s.regs }
def start (x : Fields) (s : State) : State := before x.Rn (seen s)
def addr (x : Fields) (s : State) := baseVal x.Rn (seen s).regs + offset x
def desc (x : Fields) (s : State) (D : AccessDescriptor) :=
  IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false (tc x) D (seen s).regs
def payload (x : Fields) (s : State) : BitVec (16 * 8) := stpData x.Rt x.Rt2 (seen s).regs
def finish (x : Fields) (s u : State) : State :=
  { u with regs := stpRegs x.Rn false (addr x s) u.regs }

structure Ready (x : Fields) (s : State) : Prop where
  user : UserReady form s
  off : Debug.Off s
  bti : btiFault (seen s) = false
  lse : featureAt s.regs .FEAT_LSE2 = true
  align : isAligned (addr x s) 8 = true
  write : ∀ D, WriteReady (start x s) (addr x s) (desc x s D) 16 true false

theorem execute {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid data Q V) {x : Fields} (sf : x.sf = 1#1) (good : ovST x = false)
    {s : State} (sp : x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (seen s).regs = false) (h : Ready x s) {D : AccessDescriptor}
    (draw : drawn (seen s) D) :
    ∃ u, (Mem.Call.writeP (addr x s) 16 (desc x s D) true (payload x s)).run (start x s) =
        .ok () u ∧ u.regs = (seen s).regs ∧
      (__DecodeExecute (real := Rat) .__A64 (data.encode x) : SailM Unit) s =
        .ok () (finish x s u) := by
  obtain ⟨_,_,I,A,M,_,_,scope,pl,ok,le,_⟩ := h.write D
  obtain ⟨u,run,reg⟩ := writePCallPlanHalf I A M (Or.inr rfl) scope pl ok le rfl rfl h.align
    (payload x s)
  have eq : u.regs = (seen s).regs := reg.trans (KitTwoRunStep.skipState_regs _ _)
  refine ⟨u,run,eq,?_⟩
  obtain ⟨c,hc,ctx⟩ := hv.covers s h.user
  have st := hv.step
  unfold FormData.Step at st
  have dec : (__DecodeA64 (real := Rat) s.regs._PC.toNat (data.encode x) : SailM Unit) s =
      (c.prog Rat x).run s := by
    split at st <;> exact st c hc Rat x _ s h.user ctx
  obtain ⟨t,e,out⟩ := case_run x _ (stpOff_shape x sf good Rat c hc) s h.bti sp h.lse D draw
    (fun _ t => t = u) (by
      intro z _ _ ez
      subst z
      exact ⟨u,run,rfl⟩)
  subst t
  rw [Decode.decodeExecute_eq_of_noSee _ s h.off (by rw [dec,out]; trivial)]
  exact dec.trans out

abbrev Gate := (Nat → Prop) → State → BitVec 64 → Nat → Prop

/-- The event proof may require a private plan relative to a subset of public bytes.
Public memory agreement is proved separately from this event condition. -/
def GuardedEvents (gate : Gate) (len alignment : Nat) : Prop :=
  ∀ {L : Lab} {s t : State} {va : BitVec 64} {acc : AccessDescriptor},
    Low L s t → WalkCongr.WalkRegsEqHDE s.regs t.regs →
    LoadReady L.pubMem s → LoadReady L.pubMem t → gate L.pubMem s va len →
    WriteReady s va acc len true false → WriteReady t va acc len true false →
    acc.acctype = .AccessType_GPR → (acc.acqsc || acc.acqpc || acc.relsc) = false →
    isAligned va alignment = true → ∀ a b : BitVec (len * 8),
    ∃ x y, (Mem.Call.writeP va len acc true a).run s = .ok () x ∧
      (Mem.Call.writeP va len acc true b).run t = .ok () y ∧
      x.choiceOcc = y.choiceOcc ∧ SameObs eraseValue s x t y

abbrev LaneEvents := GuardedEvents StoreFrame.Private
abbrev EventsAt (len : Nat) := LaneEvents len 8
abbrev WriteEvents := EventsAt 16

theorem callsWith {gate : Gate} {len alignment : Nat} (events : GuardedEvents gate len alignment) {L : Lab} {s t u v : State} {va : BitVec 64}
    {acc : AccessDescriptor} {a b : BitVec (len * 8)}
    (lo : Low L s t) (walk : WalkCongr.WalkRegsEqHDE s.regs t.regs)
    (rs : LoadReady L.pubMem s) (rt : LoadReady L.pubMem t)
    (eventOK : gate L.pubMem s va len)
    (safe : StoreFrame.Private L.pubMem s va len ∨ a = b)
    (ws : WriteReady s va acc len true false) (wt : WriteReady t va acc len true false)
    (gpr : acc.acctype = .AccessType_GPR)
    (plain : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (al : isAligned va alignment = true)
    (left : (Mem.Call.writeP va len acc true a).run s = .ok () u)
    (right : (Mem.Call.writeP va len acc true b).run t = .ok () v) :
    SameObs eraseValue s u t v ∧ u.choiceState = v.choiceState ∧ u.choiceOcc = v.choiceOcc ∧
    ∀ p, L.pubMem p → u.mem.get? p = v.mem.get? p := by
  obtain ⟨_,_,l,r,oc,obs⟩ := events lo walk rs rt eventOK ws wt gpr plain al a b
  rw [left] at l
  rw [right] at r
  cases l
  cases r
  exact ⟨obs, (StoreFrame.choice_after ws plain left).trans
    (lo.choice.trans (StoreFrame.choice_after wt plain right).symm),oc,
    StoreFrame.mem_after lo walk rs.tables safe ws wt left right⟩

theorem calls {len alignment : Nat} (events : LaneEvents len alignment) {L : Lab} {s t u v : State} {va : BitVec 64}
    {acc : AccessDescriptor} {a b : BitVec (len * 8)}
    (lo : Low L s t) (walk : WalkCongr.WalkRegsEqHDE s.regs t.regs)
    (rs : LoadReady L.pubMem s) (rt : LoadReady L.pubMem t)
    (priv : StoreFrame.Private L.pubMem s va len)
    (ws : WriteReady s va acc len true false) (wt : WriteReady t va acc len true false)
    (gpr : acc.acctype = .AccessType_GPR)
    (plain : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (al : isAligned va alignment = true)
    (left : (Mem.Call.writeP va len acc true a).run s = .ok () u)
    (right : (Mem.Call.writeP va len acc true b).run t = .ok () v) :
    SameObs eraseValue s u t v ∧ u.choiceState = v.choiceState ∧ u.choiceOcc = v.choiceOcc ∧
    ∀ p, L.pubMem p → u.mem.get? p = v.mem.get? p :=
  callsWith events lo walk rs rt priv (.inl priv) ws wt gpr plain al left right

open IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore

def postRegs (x : Fields) (s : State) := stpRegs x.Rn false (addr x s) (seen s).regs

theorem decode [Reads.Facts] (events : WriteEvents)
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid data Q V) {x : Fields} (sf : x.sf = 1#1) (good : ovST x = false)
    {L : Lab} {I J : State → Prop}
    (sp : ∀ s, I s → x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (seen s).regs = false)
    (ready : ∀ s, I s → Ready x s)
    (load : ∀ s, I s → LoadReady L.pubMem (start x s))
    (priv : ∀ s, I s → StoreFrame.Private L.pubMem (start x s) (addr x s) 16)
    (pre : ∀ s t, SLow ⟨L,I⟩ s t → Low L (seen s) (seen t) ∧
      Agree sysReadsNs (seen s).regs (seen t).regs ∧
      WalkCongr.WalkRegsEqHDE (start x s).regs (start x t).regs ∧ addr x s = addr x t)
    (post : ∀ s t, SLow ⟨L,I⟩ s t → Agree L.pub (postRegs x s) (postRegs x t))
    (inv : ∀ s, I s → L.inv (postRegs x s))
    (endInv : ∀ s u, I s → u.regs = postRegs x s → J u) :
    SPairM eraseValue ⟨L,I⟩ ⟨L,I⟩ ⟨L,J⟩ Eq
      (__DecodeExecute (real := Rat) .__A64 (data.encode x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (data.encode x)) ∧
    ∀ s, I s → ∃ u, (__DecodeExecute (real := Rat) .__A64 (data.encode x) : SailM Unit) s =
      .ok () u := by
  constructor
  · intro s t low
    obtain ⟨front,sys,walk,va⟩ := pre s t low
    have mid : Low L (start x s) (start x t) := before_low x.Rn front sys
    obtain ⟨D,ds,dt⟩ := paired front.choice front.occ
    obtain ⟨u,left,ru,ex⟩ := execute hv sf good (sp s low.2.1) (ready s low.2.1) ds
    obtain ⟨v,right,rv,ey⟩ := execute hv sf good (sp t low.2.2) (ready t low.2.2) dt
    have same : desc x s D = desc x t D := descriptor_eq sys _ _
    have wr := (ready t low.2.2).write D
    rw [← va, ← same] at wr right
    obtain ⟨obs,choice,occ,mem⟩ := calls events mid walk (load s low.2.1) (load t low.2.2)
      (priv s low.2.1) ((ready s low.2.1).write D) wr rfl rfl (ready s low.2.1).align left right
    have eu : (finish x s u).regs = postRegs x s := by unfold finish postRegs; simp only [ru]
    have ev : (finish x t v).regs = postRegs x t := by unfold finish postRegs; simp only [rv]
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
    obtain ⟨_,d,_⟩ := paired (s := seen s) (t := seen s) rfl rfl
    obtain ⟨_,_,_,e⟩ := execute hv sf good (sp s hs) (ready s hs) d
    exact ⟨_,e⟩

end CertiFFI.Card.Rules.Release.TwoRun.StpWord
end
