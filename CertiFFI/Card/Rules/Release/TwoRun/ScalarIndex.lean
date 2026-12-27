/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.WriteCallPlan
public import CertiFFI.Card.Rules.Release.TwoRun.ScalarLoad
public import CertiFFI.Card.Rules.Release.TwoRun.LdpExactFacts
public import CertiFFI.Card.Rules.Release.TwoRun.ScalarStore
public import CertiFFI.Card.Rules.Release.Export.KitScalarExact

/-! Exact execution of scalar offsets and post-index accesses, including the state entering the memory call. -/
open IsaWitness.Release.Export.SvebM1b (run_setRegs run_test)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex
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
  ks : List Nat
  dsz : Nat
  rn : BitVec 5
  rt : BitVec 5
  offset : BitVec 64
  post : Bool
  regsz : Nat
  l1 : Nat
  l2 : Nat

def n (x : Op) := IsaWitness.Forms.Impl.LdstKit.dbytes x.dsz
def word (x : Op) := x.data.encode x.fields
def seen (x : Op) (s : State) : State :=
  skipState x.ks {s with regs := Register.SEE.set x.form.seeIndex s.regs}
def start (x : Op) (s : State) := KitScalarExact.start x.l1 x.l2 x.rn (seen x s)
def base (x : Op) (s : State) := IsaWitness.Release.Export.KitLdpPost.baseVal x.rn (seen x s).regs
def addr (x : Op) (s : State) := if x.post then base x s else base x s + x.offset
def tc (x : Op) := x.post || x.rn.toNat != 31

def Shape (x : Op) (p : Prog) :=
  ∀ c ∈ x.data.cases, ∃ b : Bool, c.prog Rat x.fields =
    IsaWitness.Forms.Impl.BtiStep.decodePrefix x.form.seeIndex x.ks
      (IsaWitness.Forms.Impl.EodCases.eodW b p)

structure Ready (x : Op) (s : State) : Prop where
  user : UserReady x.form s
  off : Debug.Off s
  bti : btiFault (seen x s) = false
  sp : x.rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (seen x s).regs = false

theorem execute {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    {x : Op} (hv : FormValid x.data Q V) {s : State} (h : Ready x s)
    {p : Prog} (shape : Shape x p) {u : State} (body : p.run (seen x s) = .ok () u) :
    (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit) s = .ok () u := by
  obtain ⟨c,hc,ctx⟩ := hv.covers s h.user
  have st := hv.step
  unfold FormData.Step at st
  have dec : (__DecodeA64 (real := Rat) s.regs._PC.toNat (word x) : SailM Unit) s =
      (c.prog Rat x.fields).run s := by
    split at st <;> exact st c hc Rat x.fields _ s h.user ctx
  have out : (c.prog Rat x.fields).run s = .ok () u := by
    obtain ⟨b,hb⟩ := shape c hc
    rw [hb]
    unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix IsaWitness.Forms.Impl.EodCases.eodW
    rw [run_setRegs,bumps_run_exact]
    cases b
    · exact body
    change (Prog.test btiFault _ _).run (seen x s) = _
    rw [run_test,h.bti]
    exact body
  rw [Decode.decodeExecute_eq_of_noSee _ s h.off (by rw [dec,out]; trivial)]
  exact dec.trans out

open IsaWitness.Forms.Impl.Forms.LoadStore

namespace Read
open ScalarLoad (Backed ReadEvents)

def prog (x : Op) :=
  if x.post then KitLoadPost.loadWbProg x.l1 x.l2 x.dsz x.regsz false x.rn x.rt x.offset true true
  else IsaWitness.Forms.Impl.LdstKit.loadProg x.l1 x.l2 x.dsz x.regsz false x.rn x.rt x.offset
    false false false (x.rn.toNat != 31)

def ldr (x : LdrImmU.Fields) : Op :=
  ⟨LdrImmU.form,LdrImmU.data,x,[4471,4472,4473],LdrImmU.dsz x,x.Rn,x.Rt,LdrImmU.offset x,false,LdrImmU.regsz x,4463,4464⟩

theorem ldrShape (x : LdrImmU.Fields) : Shape (ldr x) (prog (ldr x)) := by
  intro c hc
  have hp := btiCaseProg_cases LdrImmU.execSpec LdrImmU.form.seeIndex [4471,4472,4473] Rat x c hc
  rcases hp with hp | hp
  · exact ⟨false,hp⟩
  exact ⟨true,hp⟩

def ldrb (x : LdrbImmPost.Fields) : Op :=
  ⟨LdrbImmPost.form,LdrbImmPost.data,x,[4474,4475,4476],8,x.Rn,x.Rt,LdrbImmPost.offset x,true,32,4463,4464⟩

theorem ldrbShape (x : LdrbImmPost.Fields) (h : LdrbImmPost.overlap x = false) :
    Shape (ldrb x) (prog (ldrb x)) := KitLoadPost.ldrbPost_shape x h Rat

def ldrPost (x : LdrImmPost.Fields) : Op :=
  ⟨LdrImmPost.form,LdrImmPost.data,x,[4465,4466,4467],LdrImmPost.dsz x,x.Rn,x.Rt,
    LdrImmPost.offset x,true,LdrImmPost.regsz x,4463,4464⟩

theorem ldrPostShape (x : LdrImmPost.Fields) (h : LdrImmPost.overlap x = false) :
    Shape (ldrPost x) (prog (ldrPost x)) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨false,by simp [IsaWitness.Forms.Impl.EodCases.caseB, LdrImmPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapLD, h, prog, ldrPost, KitLoadPost.loadWbProg]⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨true,by simp [IsaWitness.Forms.Impl.EodCases.caseB, LdrImmPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapLD, h, prog, ldrPost, KitLoadPost.loadWbProg]⟩
  cases hc

def ldrbU (x : LdrbImmU.Fields) : Op :=
  ⟨LdrbImmU.form,LdrbImmU.data,x,[4480,4481,4482],8,x.Rn,x.Rt,LdrbImmU.offset x,false,32,4463,4464⟩

theorem ldrbUShape (x : LdrbImmU.Fields) : Shape (ldrbU x) (prog (ldrbU x)) := by
  intro c hc
  have hp := btiCaseProg_cases LdrbImmU.execSpec LdrbImmU.form.seeIndex [4480,4481,4482] Rat x c hc
  rcases hp with hp | hp
  · exact ⟨false,hp⟩
  exact ⟨true,hp⟩

def ldur (x : Ldur.Fields) : Op :=
  ⟨Ldur.form,Ldur.data,x,[4616,4617,4618],Ldur.dsz x,x.Rn,x.Rt,
    Ldur.offset x,false,Ldur.regsz x,4614,4615⟩

theorem ldurShape (x : Ldur.Fields) : Shape (ldur x) (prog (ldur x)) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨false,rfl⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨true,rfl⟩
  cases hc

end Read

namespace Write
open ScalarStore (WriteEvents calls)

def prog (x : Op) :=
  if x.post then KitStorePost.storeWbProg x.l1 x.l2 x.dsz x.rn x.rt x.offset true true
  else IsaWitness.Forms.Impl.LdstKit.storeProg x.l1 x.l2 x.dsz x.rn x.rt x.offset
    false false false false (x.rn.toNat != 31)

def str (x : StrImmU.Fields) : Op :=
  ⟨StrImmU.form,StrImmU.data,x,[4525,4526,4527],StrImmU.dsz x,x.Rn,x.Rt,StrImmU.offset x,false,64,4463,4464⟩

theorem strShape (x : StrImmU.Fields) : Shape (str x) (prog (str x)) := by
  intro c hc
  have hp := btiCaseProg_cases StrImmU.execSpec StrImmU.form.seeIndex [4525,4526,4527] Rat x c hc
  rcases hp with hp | hp
  · exact ⟨false,hp⟩
  exact ⟨true,hp⟩

def strb (x : StrbImmPost.Fields) : Op :=
  ⟨StrbImmPost.form,StrbImmPost.data,x,[4528,4529,4530],8,x.Rn,x.Rt,StrbImmPost.offset x,true,32,4463,4464⟩

theorem strbShape (x : StrbImmPost.Fields) (h : StrbImmPost.overlap x = false) :
    Shape (strb x) (prog (strb x)) := KitStorePost.strbPost_shape x h Rat

def strPost (x : StrImmPost.Fields) : Op :=
  ⟨StrImmPost.form,StrImmPost.data,x,[4519,4520,4521],StrImmPost.dsz x,x.Rn,x.Rt,
    StrImmPost.offset x,true,32,4463,4464⟩

theorem strPostShape (x : StrImmPost.Fields) (h : StrImmPost.overlap x = false) :
    Shape (strPost x) (prog (strPost x)) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨false,by simp [IsaWitness.Forms.Impl.EodCases.caseB, StrImmPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, h, prog, strPost, KitStorePost.storeWbProg]⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨true,by simp [IsaWitness.Forms.Impl.EodCases.caseB, StrImmPost.D,
      IsaWitness.Forms.Impl.LdstKit.wbOverlapST, h, prog, strPost, KitStorePost.storeWbProg]⟩
  cases hc

end Write

namespace Read
open ScalarLoad (Backed ReadEvents)

def desc (x : Op) (s : State) (D : AccessDescriptor) :=
  IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false (tc x) D (seen x s).regs

def val (x : Op) (v : BitVec (n x * 8)) :=
  IsaWitness.Forms.Impl.LdstKit.loadVal x.dsz x.regsz false
    (Sail.BitVec.castWidth v)

def finish (x : Op) (s : State) (v : BitVec (n x * 8)) (u : State) : State :=
  {u with regs := if x.post then
    KitLoadPost.wbRegs x.rt x.rn (val x v) (base x s + x.offset) u.regs
    else loadRegs x.rt (val x v) u.regs}

open CertiFFI.Card.Rules.Std.Cycle IsaWitness.Std.Cycle
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open LdpHcallReady

structure Window (va : BitVec 64) (s : State) : Prop where
  bytes : ∀ i < 4, (el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome
  normal : ∀ i < 4, NormalLeaf s (va + BitVec.ofNat 64 i)

structure Normal (pub : Nat → Prop) (va : BitVec 64) (acc : AccessDescriptor) (s : State) : Prop where
  scope : LdpScope pub 0 s
  backed : DataMemoryBacked s
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s
  low : va.toNat + 4 ≤ 2 ^ 55
  window : Window va s
  access : ∃ tag D, acc = IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tag D s.regs

def NormalEvents : Prop :=
  ∀ {L : Lab} {s t : State} {va : BitVec 64} {acc : AccessDescriptor},
    Low L s t → WalkCongr.WalkRegsEqHDE s.regs t.regs →
    LoadReady L.pubMem s → LoadReady L.pubMem t →
    Normal L.pubMem va acc s → Normal L.pubMem va acc t →
    isAligned va 4 ≠ true →
    ∃ a x b y, (Mem.Call.read va 4 acc).run s = .ok a x ∧
      (Mem.Call.read va 4 acc).run t = .ok b y ∧ x.regs = s.regs ∧ y.regs = t.regs ∧
      x.choiceState = y.choiceState ∧ x.choiceOcc = y.choiceOcc ∧
      (∀ pa, L.pubMem pa → x.mem.get? pa = y.mem.get? pa) ∧
      SameObs eraseValue s x t y

def Mode (va : BitVec 64) (n : Nat) (s : State) : Prop :=
  isAligned va n = true ∨ (n = 4 ∧ NormalEvents ∧ Window va s)

def Access (pub : Nat → Prop) (s : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) :=
  (isAligned va n = true ∧ Backed s va n acc) ∨
    (isAligned va n ≠ true ∧ n = 4 ∧ NormalEvents ∧ Normal pub va acc s)

theorem pair (events : ReadEvents) {L : Lab} {s t : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} (lo : Low L s t) (walk : WalkCongr.WalkRegsEqHDE s.regs t.regs)
    (rs : LoadReady L.pubMem s) (rt : LoadReady L.pubMem t)
    (a : Access L.pubMem s va n acc) (b : Access L.pubMem t va n acc)
    (load : DataLoadAcc acc) (gpr : acc.acctype = .AccessType_GPR)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) :
    ∃ a x b y, (Mem.Call.read va n acc).run s = .ok a x ∧
      (Mem.Call.read va n acc).run t = .ok b y ∧ x.regs = s.regs ∧ y.regs = t.regs ∧
      x.choiceState = y.choiceState ∧ x.choiceOcc = y.choiceOcc ∧
      (∀ pa, L.pubMem pa → x.mem.get? pa = y.mem.get? pa) ∧
      SameObs eraseValue s x t y := by
  rcases a with ⟨al,x⟩|⟨mis,rfl,grant,x⟩
  · rcases b with ⟨_,y⟩|h
    · exact events lo walk rs rt x y load gpr size al
    exact (h.1 al).elim
  rcases b with h|⟨_,_,_,y⟩
  · exact (mis h.1).elim
  exact grant lo walk rs rt x y mis

structure Prepared (x : Op) (s : State) (pub : Nat → Prop) : Prop extends Ready x s where
  size : n x = 1 ∨ n x = 2 ∨ n x = 4 ∨ n x = 8
  read : ∀ D, Access pub (start x s) (addr x s) (n x) (desc x s D)

theorem run {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    {x : Op} (hv : FormValid x.data Q V) (shape : Shape x (prog x))
    {s : State} {pub : Nat → Prop} (h : Prepared x s pub) {D : AccessDescriptor}
    (draw : KitScalarExact.drawAt x.l1 x.l2 (seen x s) D) {a : BitVec (n x * 8)} {u : State}
    (rd : (Mem.Call.read (addr x s) (n x) (desc x s D)).run (start x s) = .ok a u) :
    (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit) s =
        .ok () (finish x s a u) := by
  apply execute hv h.toReady shape
  cases hp : x.post <;> simp only [prog,finish,val,desc,tc,addr,hp,Bool.false_or,
    Bool.true_or,Bool.false_eq_true,ite_false,ite_true] at rd ⊢
  · exact KitScalarExact.loadOffset x.l1 x.l2 x.dsz x.regsz false x.rn x.rt x.offset _ h.sp D draw a u rd
  exact KitScalarExact.loadPost x.l1 x.l2 x.dsz x.regsz false x.rn x.rt x.offset _ h.sp D draw a u rd

theorem decode [Reads.Facts] (events : ReadEvents) (out : List Loc)
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    {x : Op} (hv : FormValid x.data Q V) (shape : Shape x (prog x)) {L : Lab} {I J : State → Prop}
    (ready : ∀ s, I s → Prepared x s L.pubMem)
    (load : ∀ s, I s → LoadReady L.pubMem (start x s))
    (pre : ∀ s t, SLow ⟨L,I⟩ s t → Low L (seen x s) (seen x t) ∧
      Agree sysReadsNs (seen x s).regs (seen x t).regs ∧
      WalkCongr.WalkRegsEqHDE (start x s).regs (start x t).regs ∧ addr x s = addr x t)
    (post : ∀ s t, SLow ⟨L,I⟩ s t → ∀ a b u v, u.regs = (seen x s).regs →
      v.regs = (seen x t).regs → Agree out (finish x s a u).regs (finish x t b v).regs)
    (init : ∀ s, I s → L.inv s.regs)
    (inv : ∀ s, I s → ∀ a u, u.regs = (seen x s).regs →
      L.inv (finish x s a u).regs ∧ J (finish x s a u)) :
    SPairM eraseValue ⟨L,I⟩ ⟨L,I⟩ ⟨⟨out,L.pubMem,L.inv⟩,J⟩ Eq
      (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (word x)) ∧
    ∀ s, I s → ∃ u, (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit) s =
      .ok () u := by
  have both (s t : State) (low : SLow ⟨L,I⟩ s t) :
      ∃ u v, (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit) s = .ok () u ∧
        (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit) t = .ok () v ∧
        SameObs eraseValue s u t v ∧ SLow ⟨⟨out,L.pubMem,L.inv⟩,J⟩ u v := by
    obtain ⟨front,sys,walk,va⟩ := pre s t low
    have mid : Low L (start x s) (start x t) := KitScalarExact.start_low x.l1 x.l2 _ front sys
    obtain ⟨D,ds,dt⟩ := KitScalarExact.pairedAt x.l1 x.l2 front.choice front.occ
    have same : desc x s D = desc x t D := KitStpExact.load_descriptor_eq sys _ _
    have hs := ready s low.2.1
    have ht := ready t low.2.2
    have br := ht.read D
    rw [← va, ← same] at br
    obtain ⟨a,u,b,v,left,right,ru,rv,choice,occ,mem,obs⟩ :=
      pair events mid walk (load s low.2.1) (load t low.2.2) (hs.read D) br
        ⟨Or.inl rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl hs.size
    rw [va,same] at right
    have eu : u.regs = (seen x s).regs := ru.trans (KitScalarExact.regs _ _ _ _)
    have ev : v.regs = (seen x t).regs := rv.trans (KitScalarExact.regs _ _ _ _)
    obtain ⟨iu,ju⟩ := inv s low.2.1 a u eu
    obtain ⟨iv,jv⟩ := inv t low.2.2 b v ev
    refine ⟨_,_,run hv shape hs ds left,run hv shape ht dt right,?_,
      ⟨post s t low a b u v eu ev,choice,occ,mem,iu,iv⟩,ju,jv⟩
    unfold SameObs start KitScalarExact.start KitScalarExact.front seen at obs
    simp only [skipState_events] at obs
    exact obs
  constructor
  · intro s t low
    obtain ⟨u,v,ex,ey,obs,out⟩ := both s t low
    unfold SPairAt
    rw [ex,ey]
    exact ⟨rfl,obs,out⟩
  · intro s hs
    obtain ⟨u,_,ex,_⟩ := both s s (slow_refl (init s hs) hs)
    exact ⟨u,ex⟩

end Read

namespace Write
open ScalarStore (WriteEvents calls)

def desc (x : Op) (s : State) (D : AccessDescriptor) :=
  IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false (tc x) D (seen x s).regs
def payload (x : Op) (s : State) : BitVec (n x * 8) :=
  Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData x.dsz x.rt (seen x s).regs)
def finish (x : Op) (s u : State) : State :=
  {u with regs := if x.post then KitStorePost.baseRegs x.rn (base x s + x.offset) u.regs
    else storeRegs u.regs}

structure Prepared (x : Op) (s : State) : Prop extends Ready x s where
  align : isAligned (addr x s) (n x) = true
  write : ∀ D, WriteReady (start x s) (addr x s) (desc x s D) (n x) false false

theorem run {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    {x : Op} (hv : FormValid x.data Q V) (shape : Shape x (prog x))
    {s : State} (h : Prepared x s) {D : AccessDescriptor}
    (draw : KitScalarExact.drawAt x.l1 x.l2 (seen x s) D) :
    ∃ u, (Mem.Call.write (addr x s) (n x) (desc x s D) (payload x s)).run (start x s) =
        .ok () u ∧ u.regs = (seen x s).regs ∧
      (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit) s =
        .ok () (finish x s u) := by
  obtain ⟨_,_,I,A,M,size,_,_,pl,ok,le,_⟩ := h.write D
  obtain ⟨u,wr,reg,_⟩ := writeCallPlan I A M size pl ok le rfl rfl h.align (payload x s)
  refine ⟨u,wr,reg.trans (KitScalarExact.regs _ _ _ _),execute hv h.toReady shape ?_⟩
  cases hp : x.post <;> simp only [prog,finish,desc,tc,addr,hp,Bool.false_or,
    Bool.true_or,Bool.false_eq_true,ite_false,ite_true] at wr ⊢
  · exact KitScalarExact.storeOffset x.l1 x.l2 x.dsz x.rn x.rt x.offset _ h.sp D draw u wr
  exact KitScalarExact.storePost x.l1 x.l2 x.dsz x.rn x.rt x.offset _ h.sp D draw u wr

def postRegs (x : Op) (s : State) := (finish x s (seen x s)).regs

theorem decode [Reads.Facts] (events : WriteEvents)
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    {x : Op} (hv : FormValid x.data Q V) (shape : Shape x (prog x)) {L : Lab} {I J : State → Prop}
    (ready : ∀ s, I s → Prepared x s)
    (load : ∀ s, I s → LoadReady L.pubMem (start x s))
    (safe : ∀ s t, SLow ⟨L,I⟩ s t →
      StoreFrame.Private L.pubMem (start x s) (addr x s) (n x) ∨ payload x s = payload x t)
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
    have mid : Low L (start x s) (start x t) := KitScalarExact.start_low x.l1 x.l2 _ front sys
    obtain ⟨D,ds,dt⟩ := KitScalarExact.pairedAt x.l1 x.l2 front.choice front.occ
    obtain ⟨u,left,ru,ex⟩ := run hv shape (ready s low.2.1) ds
    obtain ⟨v,right,rv,ey⟩ := run hv shape (ready t low.2.2) dt
    have same : desc x s D = desc x t D := KitStpExact.descriptor_eq sys _ _
    have wr := (ready t low.2.2).write D
    rw [← va, ← same] at wr right
    obtain ⟨obs,choice,occ,mem⟩ := calls events mid walk (load s low.2.1) (load t low.2.2)
      (safe s t low) ((ready s low.2.1).write D) wr rfl rfl (ready s low.2.1).align left right
    have eu : (finish x s u).regs = postRegs x s := by unfold postRegs finish; simp only [ru]
    have ev : (finish x t v).regs = postRegs x t := by unfold postRegs finish; simp only [rv]
    unfold SPairAt
    rw [ex,ey]
    refine ⟨rfl,?_,⟨?_,choice,occ,mem,?_,?_⟩,endInv _ _ low.2.1 eu,endInv _ _ low.2.2 ev⟩
    · unfold SameObs start KitScalarExact.start KitScalarExact.front seen at obs
      simp only [skipState_events] at obs
      exact obs
    · rw [eu,ev]
      exact post s t low
    · rw [eu]
      exact inv s low.2.1
    · rw [ev]
      exact inv t low.2.2
  · intro s hs
    obtain ⟨_,d,_⟩ := KitScalarExact.pairedAt x.l1 x.l2 (s := seen x s) (t := seen x s) rfl rfl
    obtain ⟨_,_,_,e⟩ := run hv shape (ready s hs) d
    exact ⟨_,e⟩

end Write

end CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex
end
