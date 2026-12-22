/- SPDX-License-Identifier: Apache-2.0 -/
module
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
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] SveV1Closed.modelFacts_Model_LocFrame_Restore

open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Std.Cycle CertiFFI.Card.Walk.CT0Step
open CertiFFI.Card.Walk.RegionRelLoop CertiFFI.Card.Walk.TwoRunTable
open CtFeIsZeroBlocks CT0Linked CT0CallTiming

open CT0Plan CT0LabelPlan CtFeIsZeroRoute
open CtFeIsZero (listing)
attribute [local instance] SveV1Closed.missingSysValid IsaWitness.Release.Export.FormInventory.formsOpen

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

private theorem schedule : ∀ i : Fin 19,
    CT0Timed.elapsed (charge listing cost) 0 i.val = age i.val ∧
    (ordinary (listing.flow i.val) = false → i.val = 8 ∧ charge listing cost i.val = 27) := by
  decide +kernel

theorem position (h : (path c).visit a k y n) :
    k < 19 ∧ a = age k ∧ y = k+1 ∧
    (ordinary (listing.flow k) = false → k = 8 ∧ n = 27) := by
  obtain ⟨i,hi,rfl,rfl,rfl,rfl⟩ := h
  change i ≤ 18 at hi
  simp only [Nat.zero_add]
  have facts := schedule ⟨i,by omega⟩
  exact ⟨by omega,facts.1,by unfold CT0Plan.index; split <;> omega,facts.2⟩

private theorem recovered : ∀ (i : Fin 19) (r : Fin 31),
    (labels.restore i.val).testBit r.val = true →
      (i.val = 6 ∧ r.val = 0) ∨ (i.val = 11 ∧ r.val = 30) := by
  decide +kernel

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

theorem holds (h : reached (invocation E c sp) a s) : boundary E c sp a s := by
  refine ⟨h,?_⟩
  intro t i j m v eq r bit
  obtain ⟨hi,rfl,_,_⟩ := position v
  subst a
  rcases recovered ⟨i,hi⟩ r bit with ⟨hi,hr⟩|⟨hi,hr⟩
  · change i = 6 at hi
    subst i
    obtain rfl : r = ⟨0,by decide⟩ := Fin.ext hr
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
  · change i = 11 at hi
    subst i
    obtain rfl : r = ⟨30,by decide⟩ := Fin.ext hr
    exact x.lr initial s h

variable (word : CT0Bl.word x.bl.imm = CtFeIsZero.words 8)

theorem destination : CT0Route.At (labels.point (boundary E c sp) (path c).cycles CtFeIsZero.count)
    (c.pc listing CtFeIsZero.count) := by
  intro u hu
  have hr : reached (invocation E c sp) 46 u := hu.1
  obtain ⟨a,h,r⟩ := hr
  obtain ⟨d,st,ok,_⟩ := h.1.trace
  obtain ⟨_,b⟩ := x.back
  obtain ⟨t,run,_,last,_⟩ := d.timed _ x.good x.det x.code x.norm x.bl x.last b ok a h.1.atPC st
  cases same_run r run
  exact last.1

include word in
theorem visit (v : (path c).visit a k y n) :
    CT0Decode.Visit c listing k (labels.point (boundary E c sp) a k)
      (labels.after listing (boundary E c sp) a k y) := by
  obtain ⟨hk,rfl,_,_⟩ := position v
  constructor
  · intro u hu
    have hr : reached (invocation E c sp) (age k) u := hu.1
    obtain ⟨b,h,r⟩ := hr
    obtain ⟨d,st,ok,f⟩ := h.1.trace
    obtain ⟨reg,cur,ss⟩ := x.snapshot d hk ok h.1.atPC st r
    have pc : c.pc listing k = pcAt (c.base listing) k := by
      rw [Context.pc,ite_eq_right (Nat.ne_of_lt (show k < listing.count from hk))]
      rfl
    have eq : instr x.bl.imm k = listing.words k := by
      unfold instr
      split
      · subst k; exact word
      · rfl
    have mem := x.mem hk
    rw [eq] at mem
    refine ⟨E,b,age k,_,atSnap b d.start,snap d b (c.base listing) k,x.det,?_,?_,
      h.1.atPC,st,h.1.image,r,h.1.atAge x (callerBL x word) hk r,
      fun _ => (d.views x ok f reg cur ss).decode hk _⟩
    · rw [pc]; exact x.timedPrefix d hk ok
    · rw [pc]; exact mem
  · intro u hu
    have hr : reached (invocation E c sp) (age k) u := hu.1
    obtain ⟨w,step⟩ := reached_progress (x.run initial) _ (by unfold age; split <;> omega) u hr
    refine ⟨w,step,?_⟩
    unfold Labels.after
    split <;> exact holds x (reached_up hr step)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZero
end
