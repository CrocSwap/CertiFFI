/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.ScalarIndexFacts
public import CertiFFI.Card.Rules.Release.TwoRun.StpWord
public import CertiFFI.Card.Rules.Release.Export.KitStpExact

/-! Exact execution of offset and post-index STP, including the state entering the memory call. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.PairIndex
open IsaWitness.Release.TwoRun
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Forms.Impl
open CertiFFI.Card.Rules.Release.Export KitLdpPost KitStp KitStpExact KitTwoRunStep
open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.TwoRun IsaWitness.ModelIface.ModelFacts.Kit.LoadStore
open ScalarIndex (Op Shape seen addr base tc word)
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

open StpWord (EventsAt calls)

def len (x : Op) := IsaWitness.Forms.Impl.LdstKit.pbytes2 x.dsz
def start (x : Op) (s : State) := before x.rn (seen x s)
def desc (x : Op) (s : State) (D : AccessDescriptor) :=
  IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false (tc x) D (seen x s).regs
def payload (x : Op) (rt2 : BitVec 5) (s : State) := dataAt x.dsz x.rt rt2 (seen x s).regs
def finish (x : Op) (s u : State) :=
  {u with regs := stpRegs x.rn x.post (base x s + x.offset) u.regs}
def postRegs (x : Op) (s : State) :=
  stpRegs x.rn x.post (base x s + x.offset) (seen x s).regs
def prog (x : Op) (rt2 : BitVec 5) :=
  IsaWitness.Forms.Impl.LdstKit.pairStoreProg x.dsz x.rn x.rt rt2 x.offset x.post x.post false false (tc x)

def offset (x : StpOffset.Fields) : Op :=
  ⟨StpOffset.form,StpOffset.data,x,[],StpOffset.dsz x,x.Rn,x.Rt,StpOffset.offset x,false,64,4456,4457⟩

theorem offsetShape (x : StpOffset.Fields) (ov : StpOffset.ovST x = false) :
    Shape (offset x) (prog (offset x) x.Rt2) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨false,by simp [IsaWitness.Forms.Impl.EodCases.caseB, StpOffset.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, ov, prog, offset, tc, StpOffset.tc]⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨true,by simp [IsaWitness.Forms.Impl.EodCases.caseB, StpOffset.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, ov, prog, offset, tc, StpOffset.tc]⟩
  cases hc

def post (x : StpPost.Fields) : Op :=
  ⟨StpPost.form,StpPost.data,x,[],StpPost.dsz x,x.Rn,x.Rt,StpPost.offset x,true,64,4456,4457⟩

theorem postShape (x : StpPost.Fields) (ov : StpPost.ovST x = false) :
    Shape (post x) (prog (post x) x.Rt2) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨false,by simp [IsaWitness.Forms.Impl.EodCases.caseB, StpPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, ov, prog, post, tc, StpPost.tc]⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨true,by simp [IsaWitness.Forms.Impl.EodCases.caseB, StpPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, ov, prog, post, tc, StpPost.tc]⟩
  cases hc

structure Ready (x : Op) (s : State) : Prop extends ScalarIndex.Ready x s where
  lse : featureAt (seen x s).regs .FEAT_LSE2 = true
  half : isAligned (addr x s) (len x / 2) = true
  size : len x = 8 ∨ len x = 16
  write : ∀ D, WriteReady (start x s) (addr x s) (desc x s D) (len x) true false

theorem execute {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    {x : Op} {rt2 : BitVec 5} (hv : FormValid x.data Q V) (shape : Shape x (prog x rt2))
    {s : State} (h : Ready x s) {D : AccessDescriptor} (draw : drawn (seen x s) D) :
    ∃ u, (Mem.Call.writeP (addr x s) (len x) (desc x s D) true (payload x rt2 s)).run (start x s) =
        .ok () u ∧ u.regs = (seen x s).regs ∧
      (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit) s = .ok () (finish x s u) := by
  obtain ⟨_,_,I,A,M,_,_,scope,pl,ok,le,_⟩ := h.write D
  obtain ⟨u,run,reg⟩ := writePCallPlanHalf I A M h.size scope pl ok le rfl rfl h.half
    (payload x rt2 s)
  refine ⟨u,run,reg.trans (KitTwoRunStep.skipState_regs _ _),ScalarIndex.execute hv h.toReady shape ?_⟩
  obtain ⟨t,e,out⟩ := pair_run x.dsz x.post x.rn x.rt rt2 x.offset x.post (tc x)
    (seen x s) h.sp h.lse D draw (fun _ t => t = u) (by
      intro z _ _ ez
      subst z
      exact ⟨u,run,rfl⟩)
  subst t
  exact out

/-- Use the original 8-aligned grant unless the visit supplies a lane-width grant. -/
def Permission (bytes : Nat) (va : BitVec 64) :=
  isAligned va 8 = true ∨ StpWord.LaneEvents bytes (bytes / 2)

theorem decode [Reads.Facts] {x : Op} {rt2 : BitVec 5} (events : EventsAt (len x))
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid x.data Q V) (shape : Shape x (prog x rt2))
    {L : Lab} {I J : State → Prop}
    (ready : ∀ s, I s → Ready x s)
    (allow : ∀ s, I s → Permission (len x) (addr x s))
    (load : ∀ s, I s → LoadReady L.pubMem (start x s))
    (priv : ∀ s, I s → StoreFrame.Private L.pubMem (start x s) (addr x s) (len x))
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
    have mid : Low L (start x s) (start x t) := before_low x.rn front sys
    obtain ⟨D,ds,dt⟩ := paired front.choice front.occ
    obtain ⟨u,left,ru,ex⟩ := execute hv shape (ready s low.2.1) ds
    obtain ⟨v,right,rv,ey⟩ := execute hv shape (ready t low.2.2) dt
    have same : desc x s D = desc x t D := descriptor_eq sys _ _
    have wr := (ready t low.2.2).write D
    rw [← va, ← same] at wr right
    obtain ⟨unit,granted,al⟩ : ∃ k, StpWord.LaneEvents (len x) k ∧ isAligned (addr x s) k = true := by
      rcases allow s low.2.1 with aligned|grant
      · exact ⟨8,events,aligned⟩
      exact ⟨_,grant,(ready s low.2.1).half⟩
    obtain ⟨obs,choice,occ,mem⟩ := calls granted mid walk (load s low.2.1) (load t low.2.2)
      (priv s low.2.1) ((ready s low.2.1).write D) wr rfl rfl al left right
    have eu : (finish x s u).regs = postRegs x s := by unfold finish postRegs; simp only [ru]
    have ev : (finish x t v).regs = postRegs x t := by unfold finish postRegs; simp only [rv]
    unfold SPairAt
    rw [ex,ey]
    refine ⟨rfl,?_,⟨?_,choice,occ,mem,?_,?_⟩,endInv _ _ low.2.1 eu,endInv _ _ low.2.2 ev⟩
    · unfold SameObs start before seen at obs
      simp only [skipState_events] at obs
      exact obs
    · rw [eu,ev]
      exact post s t low
    · rw [eu]
      exact inv s low.2.1
    · rw [ev]
      exact inv t low.2.2
  · intro s hs
    obtain ⟨_,d,_⟩ := paired (s := seen x s) (t := seen x s) rfl rfl
    obtain ⟨_,_,_,e⟩ := execute hv shape (ready s hs) d
    exact ⟨_,e⟩

open IsaWitness.Release.TwoRun.LdpScope
open CertiFFI.Card.Rules.Std.Cycle IsaWitness.Std.Cycle
open LdpHcallReady StoreFrame WriteReadyView
variable {alignment : Nat} {pub : Nat → Prop} {va : BitVec 64} {s : State} {n : Nat}

theorem startRegs (x : Op) (s : State) :
    (start x s).regs = Register.SEE.set x.form.seeIndex s.regs :=
  (KitTwoRunStep.skipState_regs _ _).trans (KitTwoRunStep.skipState_regs _ _)

open ScalarStore (Facts)

theorem starting (x : Op) (h : Facts pub va n s alignment) : Facts pub va n (start x s) alignment := by
  let viewed := {s with regs := Register.SEE.set x.form.seeIndex s.regs}
  have r : (start x s).regs = viewed.regs := startRegs x s
  have m : (start x s).mem = viewed.mem := by unfold start before seen; simp only [skipState_mem, viewed]
  have a : LdpScope pub 0 viewed := ldpScope_see _ h.scope
  have b : DataMemoryBacked viewed := dataMemoryBacked_seeSet _ h.backed
  have v := ViewKeep.viewKeep_seeSet s x.form.seeIndex
  have w := ViewKeep.viewKeep_sameRegs r m
  exact ⟨ldpScope_regs_mem r m a, DataBackedFrame.dataMemoryBacked_sameRegs r m
    (LdpReadFacts.bigEndPre_of_userCtx a.1.abortReady.phase.1.user) b,
    (h.dest.regs v.cfg rfl).regs w.cfg m, h.low,
    fun i hi => w.leaf _ (v.leaf _ (h.normal i hi)), h.size, h.align⟩


theorem write (size : n = 8 ∨ n = 16) (h : Facts pub va n s alignment) (tag : Bool) (D : AccessDescriptor) :
    WriteReady s va (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false tag D s.regs)
      n true false := by
  obtain ⟨c,I⟩ := inScope_of_ldpScope h.scope D
  have S := WriteReadyView.accScope_accGPR0 tag D s.regs h.scope.2.1.1 h.scope.2.1.2
  refine writeReady_normal h.backed h.scope.1.memPrem (dataStoreAcc_accGPR0 tag D s.regs) S
    (machineScope_of_inScope I h.scope.1.el20 rfl rfl) ?_ h.normal rfl
    (by omega) (by simp; exact size) h.low
  intro i hi
  obtain ⟨_,_,e,_⟩ := h.dest i hi
  rw [e]
  rfl

theorem ready {x : Op} (size : len x = 8 ∨ len x = 16)
    (h : Facts pub (addr x s) (len x) s (len x / 2)) (a : ScalarIndex.Ready x s) : Ready x s := by
  have lse := h.scope.1.memPrem.lse2
  refine ⟨a,?_,h.align,size,?_⟩
  · unfold seen
    rw [KitTwoRunStep.skipState_regs]
    exact lse
  intro D
  have w := write size (starting x h) (tc x) D
  rw [show (start x s).regs = (seen x s).regs from KitTwoRunStep.skipState_regs _ _] at w
  exact w

end CertiFFI.Card.Rules.Release.TwoRun.PairIndex
end
