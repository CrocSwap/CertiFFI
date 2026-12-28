/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZeroDecode
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeIsZeroCT1

/-! Connect the field test caller steps to the child with exact elapsed times. -/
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
set_option maxHeartbeats 5000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore


open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Std.Cycle CertiFFI.Card.Walk.CT0Step
open CertiFFI.Card.Walk.RegionRelLoop CertiFFI.Card.Walk.TwoRunTable
open CtFeIsZeroBlocks CT0Linked CT0CallTiming

def Start (E : Env) (base retPC : BitVec 64) (a : State) :=
  At E (pcAt base 0) a ∧ ∃ d : TraceData, atSnap a d.start a ∧ d.Valid base E a retPC

def age (k : Nat) := if k ≤ 8 then k else k + 27

structure Site (E : Env) (base retPC : BitVec 64) where
  good : E.Safe
  det : CodeDet E.code
  code : CodeAt E base
  norm : CtFeNormBlocks.CodeAt E base
  bl : LinkedCall E (pcAt base 8) (CtFeNormBlocks.pcAt base 0)
  last : E.code (pcAt base 18) 0xd65f03c0#32
  back : ∃ w, E.code retPC w
  clears : E.clears

variable {E : Env} {base retPC : BitVec 64} {P : State → Prop}

theorem recoveryIndex (k i : Nat) (a : mask k i = true) (b : mask (k+1) i = false) :
    k = 11 ∧ i = 30 := by
  by_cases h : k ≤ 9
  · simp [mask, h, show k ≤ 10 by omega] at a b
    simp [a] at b
  by_cases e : k = 10
  · subst k; simp [mask] at b
  by_cases eq : k = 11
  · subst k
    simp [mask,callerGpr,scIsZeroSecGpr] at b
    exact ⟨rfl,by omega⟩
  simp [mask,h,e,eq,show ¬k ≤ 10 by omega] at a b
  simp [a] at b

theorem Site.run (x : Site E base retPC) (start : ∀ s, P s → Start E base retPC s) :
    ∀ s, P s → ∃ u, RunG (UserCycle Rat fullInventory) 46 s u := by
  intro s h
  obtain ⟨ha,d,st,ok⟩ := start s h
  obtain ⟨w,b⟩ := x.back
  obtain ⟨u,r,_⟩ := d.timed base x.good x.det x.code x.norm x.bl x.last b ok s ha st
  exact ⟨u,r⟩

theorem Site.lr (x : Site E base retPC) (start : ∀ s, P s → Start E base retPC s)
    (s : State) (hs : reached P 39 s) : s.regs.gpr[30] = retPC := by
  obtain ⟨a,h,r⟩ := hs
  obtain ⟨ha,d,st,ok⟩ := start a h
  exact d.restored base x.good x.det x.code x.norm x.bl ok ha st r

def Auth (c : Context) (x : Site E base retPC) (P : State → Prop) :=
  ∀ k, k < 19 → ∀ s, reached P (age k) s →
    AuthorityFor c.sec c.r0 (mask k) (instr x.bl.imm k) (extra c k) s

variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (events : IsaWitness.Release.TwoRun.StpWord.WriteEvents) (c : Context) (x : Site E base retPC)
    (start : ∀ s, P s → Start E base retPC s) (auth : Auth c x P)

def step (k : Nat) (hk : k < 19) :
    Word c (instr x.bl.imm k) ⟨mask k,reached P (age k)⟩
      ⟨mask (k+1),reached P (age k + 1)⟩ := by
  have dec := localDec events c x.bl.imm k hk
  have lt : age k < 46 := by unfold age; split <;> omega
  refine CT0Caller.word dec.1 dec.2 (fun _ h => h) (auth k hk)
    (reached_progress (x.run start) _ lt) (fun _ _ h u => reached_up h u) ?_
  intro i a b s t hs ht _
  obtain ⟨rfl,hi⟩ := recoveryIndex k i.val a b
  have eq : i = ⟨30,by decide⟩ := Fin.ext hi
  subst i
  exact (x.lr start s hs).trans (x.lr start t ht).symm

omit [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts] in
theorem reached_add (P : State → Prop) (m n : Nat) :
    reached (reached P m) n = reached P (m+n) := by
  induction n with
  | zero => exact reached_zero _
  | succ n ih =>
    funext s
    apply propext
    constructor
    · rintro ⟨a,h,r⟩
      obtain ⟨u,f,l⟩ := unsnoc r
      exact reached_up (ih ▸ (show reached (reached P m) n u from ⟨a,h,f⟩) : reached P (m+n) u) l
    rintro ⟨a,h,r⟩
    obtain ⟨u,f,l⟩ := unsnoc (k := m+n) r
    have front : reached (reached P m) n u := by rw [ih]; exact ⟨a,h,f⟩
    exact reached_up front l

def pre :
    LockstepCert Rat fullInventory eraseValue (kernelLLab (mask 0) c.sec (reached P 0))
      (kernelLLab CT0FeNorm.mask c.sec (reached P 9)) := by
  refine LockstepCert.chain (fun k => kernelLLab (mask k) c.sec (reached P k)) 9 ?_
  intro k hk
  have w := (step events c x start auth k (by omega)).one.lock
  rw [show age k = k by simp [age,show k ≤ 8 by omega]] at w
  exact w

def post :
    LockstepCert Rat fullInventory eraseValue (kernelLLab CT0FeNorm.mask c.sec (reached P 36))
      (kernelLLab (mask 19) c.sec (reached P 46)) := by
  refine LockstepCert.chain (fun k => kernelLLab (mask (9+k)) c.sec (reached P (36+k))) 10 ?_
  intro k hk
  have w := (step events c x start auth (9+k) (by omega)).one.lock
  rw [show age (9+k) = 36+k by unfold age; split <;> omega] at w
  exact w


omit [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts] in
theorem childInit (x : Site E base retPC) (d : TraceData) {a s : State}
    (ok : d.Valid base E a retPC) (ha : At E (pcAt base 0) a) (st : atSnap a d.start a)
    (run : RunG (UserCycle Rat fullInventory) 9 a s)
    (al : (d.child base).g[0].toNat % 8 = 0) :
    Region.Run E 9 a s ∧ s.regs.gpr = (d.child base).g ∧
      CT0FeNorm.Start E base (pcAt base 9) s := by
  have first : Timed 8 E (pcAt base 0) (pcAt base 8) (atSnap a d.start) (atSnap a (d.before base)) :=
    block0Timed E x.good x.det a base _ _ _ _ _ _ _ _ x.code ok.pre
  have enter := first.seq (CT0CallTiming.call x.good x.det x.bl a (d.before base))
  have mem := x.norm 0 (by decide)
  obtain ⟨reg,cur,snap⟩ := CT0TimedLeaf.prefixRun x.det enter mem ha st run
  let q := d.child base
  refine ⟨reg,snap.2.1,⟨cur.ready.atPC,_,mem,cur⟩,?_,q.g,q.sp,q.fl,q.V,d.e,d.f,d.g,d.h,
    ⟨.refl _,snap.2⟩,?_,d.resume base⟩
  · rw [snap.2.1]; exact al
  have rd : ∀ {b v}, ReadOK a q.V b 16 v → ReadOK s q.V b 16 v :=
    fun h => ⟨h.bytes,fun i hi => reg.walk.normal (h.normal i hi),h.low⟩
  have wr : ∀ {b}, WriteNormalOK E a b 16 → WriteNormalOK E s b 16 :=
    fun h => ⟨⟨h.access.carry reg.walk,h.inW⟩,fun i hi => reg.walk.normal (h.normal i hi)⟩
  have inr := ok.inner
  exact ⟨rd inr.hRead_0,rd inr.hRead_3,wr inr.hWr_21,inr.hAl_21,wr inr.hWr_25,inr.hAl_25⟩

def Child (E : Env) (base : BitVec 64) (c : Context) :=
  CT0FeNorm.leaf.Entry E (CtFeNormBlocks.pcAt base) c.sec c.r0
    (CT0FeNorm.Start E base (pcAt base 9))

def cert (child : ∀ a, reached P 9 a → Child E base c a) :
    CT0FnCert [CtFeIsZero.listing,CtFeNorm.listing]
      (kernelLLab (mask 0) c.sec (reached P 0))
      (kernelLLab (mask 19) c.sec (reached P 46)) := by
  have norm := CT0FeNorm.leaf.ofSubset CT0FeNorm.checked CT0FeNorm.safe CtFeNorm.ct1_spec
    events c.sec c.r0 E (CtFeNormBlocks.pcAt base) (CT0FeNorm.Start E base (pcAt base 9))
    (CT0FeNorm.progress x.good x.det x.norm (x.code.1 9 (by decide)))
    (CT0FeNorm.views x.good x.det x.norm) (reached P 9) child
  rw [reached_zero, reached_add] at norm
  exact CT0FnCert.callDag (fns₁ := [CtFeIsZero.listing])
    ⟨fun _ ht => by cases List.mem_singleton.mp ht; exact CtFeIsZero.ct1_spec⟩
    (pre events c x start auth) norm (post events c x start auth)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZero
end
