/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0PlanDomain
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZeroAuthority
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeIsZeroRoute

/-! Supply the generated zero-test route with reached states. The common frame
address is public. Each execution chooses its own input bytes and snapshots. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZero
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Walk.Listing
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CT0Route CT0KernelEnv CT0ScIsZero CT0Caller
open IsaWitness.Forms.Impl.Forms.LoadStore
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore

open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Std.Cycle CertiFFI.Card.Walk.CT0Step
open CertiFFI.Card.Walk.RegionRelLoop CertiFFI.Card.Walk.TwoRunTable
open CtFeIsZeroBlocks CT0Linked CT0CallTiming

open CT0Plan CT0LabelPlan CtFeIsZeroRoute
open CtFeIsZero (listing)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.FormInventory.formsOpen

variable {c : Context} {E : Env} {k a y n : Nat} {s : State} {sp : BitVec 64}

theorem Views.decode (v : Views E c k s) (hk : k < 19) (p : Point) :
    (CT0Decode.rule p (listing.op k)).view c E s := by
  by_cases rd : readAt k
  · obtain ⟨hs,src,_⟩ := v.read rd
    rcases rd with rfl|rfl|rfl|rfl|rfl <;>
      exact ⟨hs,.inl src.aligned,src.low,src.bytes,src.normal⟩
  by_cases wr : writeAt k
  · obtain ⟨hs,w,al,dst⟩ := v.write wr
    rcases wr with rfl|rfl|rfl <;> exact ⟨hs,w,al,dst⟩
  unfold readAt at rd
  unfold writeAt at wr
  have core : k = 0 ∨ k = 3 ∨ k = 6 ∨ k = 8 ∨ k = 12 ∨ k = 13 ∨
      k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 := by omega
  rcases core with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact True.intro

theorem single : SingleCall listing cost 8 27 := by decide +kernel

theorem position (h : (path c).visit a k y n) :
    k < 19 ∧ a = age k ∧ y = k+1 ∧
    (ordinary (listing.flow k) = false → k = 8 ∧ n = 27) := by
  obtain ⟨lt,eq,rest⟩ := single.straight (last := 18) (ok := by decide +kernel) h
  exact ⟨by omega,by rw [eq]; unfold age; (repeat' split) <;> omega,rest⟩

def invocation (E : Env) (c : Context) (sp : BitVec 64) (u : State) : Prop :=
  Entry E (c.base listing) c.ret c u ∧
  u.regs.SP_EL0 = sp

def frameAddr (c : Context) (sp : BitVec 64) :=
  b0_sp_1 (c.base listing) (Vector.replicate 31 0) sp none (fun _ => none) 0 0 0 0

def payload (E : Env) (c : Context) (sp : BitVec 64) : Payload :=
  ⟨reached (invocation E c sp),fun t _ => if t = 7 then frameAddr c sp else c.ret⟩

abbrev boundary (E : Env) (c : Context) (sp : BitVec 64) :=
  (payload E c sp).holds labels (path c)

theorem initial (u : State) (h : invocation E c sp u) : Start E (c.base listing) c.ret u :=
  h.1.start

variable (x : Site E (c.base listing) c.ret)
include x

theorem holds : boundary E c sp = reached (invocation E c sp) := by
  apply recovery (sites := [(6,0),(11,30)]) (by decide +kernel) rfl
  intro t i j m v r bit s h
  obtain ⟨_,rfl,_,_⟩ := position v
  simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at bit
  rcases bit with ⟨rfl,hr⟩|⟨rfl,hr⟩
  · obtain rfl : r = ⟨0,by decide⟩ := Fin.ext hr
    obtain ⟨u,hu,run⟩ := h
    obtain ⟨d,st,ok,_⟩ := hu.1.trace
    obtain ⟨_,_,ss⟩ := x.snapshot d (by decide : 7 < 19) ok hu.1.atPC st run
    simp only [snap,Nat.reduceLeDiff,↓reduceIte,block0State] at ss
    change s.regs.gpr[0] = frameAddr c sp
    rw [ss.2.1]
    have esp := st.2.2.1.symm.trans hu.2
    rw [← esp]
    change (d.before (c.base listing)).g[0] = (d.before (c.base listing)).sp
    have ptr := d.childPtr (base := c.base listing)
    simp only [TraceData.child,CT0CallTiming.linked,Vector.getElem_setIfInBounds,Nat.reduceEqDiff,↓reduceIte] at ptr
    exact ptr
  · obtain rfl : r = ⟨30,by decide⟩ := Fin.ext hr
    exact x.lr initial s h

variable (word : CT0Bl.word x.bl.imm = CtFeIsZero.words 8)

theorem done : ∀ u, reached (invocation E c sp) 46 u → u.regs._PC = c.ret := by
  apply CT0Plan.destination (E := E)
  intro a h
  obtain ⟨d,st,ok,_⟩ := h.1.trace
  obtain ⟨_,b⟩ := x.back
  exact ⟨_,_,_,d.timed _ x.good x.det x.code x.norm x.bl x.last b ok,h.1.atPC,st⟩

include word in
theorem visit (v : (path c).visit a k y n) :
    CT0Decode.Visit c listing k (labels.point (reached (invocation E c sp)) a k)
      (labels.after listing (reached (invocation E c sp)) a k y) := by
  obtain ⟨hk,rfl,_,_⟩ := position v
  have pc : c.pc listing k = pcAt (c.base listing) k := by
    rw [Context.pc,ite_eq_right (Nat.ne_of_lt (show k < listing.count from hk))]
    rfl
  have eq : instr x.bl.imm k = listing.words k := by
    unfold instr
    split
    · subst k; exact word
    · rfl
  refine visitPrefix x.det (by rw [pc,← eq]; exact x.mem hk)
    (reached_progress (x.run initial) _ (by unfold age; split <;> omega)) ?_
  intro b h u r
  obtain ⟨d,st,ok,f⟩ := h.1.trace
  obtain ⟨reg,cur,ss⟩ := x.snapshot d hk ok h.1.atPC st r
  rw [pc]
  exact ⟨_,_,_,x.timedPrefix d hk ok,h.1.atPC,st,h.1.image,
    h.1.atAge x (callerBL x word) (callerGo x word) hk r,fun _ => (d.views x ok f reg cur ss).decode hk _⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZero
end
