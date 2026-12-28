/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Stp
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0PopCarry
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Pop
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0StackReg
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Bl
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Route

/-! Transfer local decode and single-cycle proofs to the shared route interface. -/
open IsaWitness.Release.TwoRun.StoreFrame (Destination)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Caller
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6 (WordCore ObsKeep)
open CT0Route CT0KernelEnv CT0ScIsZero
open CertiFFI.Card.Walk.OpStep (stackOK)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore

def Core (c : Context) (s : State) := extraFor c.r0 c.sec (pairFields 0) False True s

def LoadAt (anchor : BitVec 64 → BitVec 64) (c : Context) (x : IsaWitness.Release.TwoRun.LdpExact.Op) (s : State) :=
  Core c s ∧ stackOK s.regs.SP_EL0 x.rn ∧
    IsaWitness.Release.TwoRun.LdpExact.FactsAtN (IsaWitness.Release.TwoRun.LdpExact.len x) (fun a => ¬ c.sec a) (anchor (IsaWitness.Release.TwoRun.LdpExact.addr x s)) (IsaWitness.Release.TwoRun.LdpExact.addr x s) s

abbrev Load := LoadAt id

open IsaWitness.Forms.Impl.Forms.LoadStore

def Store (c : Context) (x : StpOffset.Fields) (s : State) :=
  Core c s ∧ stackOK s.regs.SP_EL0 x.Rn ∧
    IsaWitness.Release.TwoRun.StpWord.Facts (fun a => ¬ c.sec a) (IsaWitness.Release.TwoRun.StpWord.addr x s) s

def Dec (c : Context) (f mid : Nat → Bool) (w : BitVec 32) (D : State → Prop) :=
  let A := kernelDLab f c.sec w c.r0 D
  SPairM eraseValue A A (kernelELab mid c.sec (fun _ => True)) Eq
    (__DecodeExecute (real := Rat) .__A64 w : SailM Unit) (__DecodeExecute (real := Rat) .__A64 w) ∧
    ∀ s, A.sinv s → ∃ u, (__DecodeExecute (real := Rat) .__A64 w : SailM Unit) s = .ok () u

def Framed (w : BitVec 32) (D : State → Prop) := Frames (fun s => WordCore w s ∧ D s) w

theorem coreFrame (c : Context) (w : BitVec 32) : Framed w (Core c) :=
  ⟨fun _ _ h o m e wc => ⟨wc,extra_reg h.2 o m e wc⟩,
    fun _ _ _ _ _ h o a b r m wc => ⟨wc,extra_fetch h.2 o a b r m wc⟩⟩

theorem loadFrameAt (anchor : BitVec 64 → BitVec 64) (c : Context) (x : IsaWitness.Release.TwoRun.LdpExact.Op) (w : BitVec 32) : Framed w (LoadAt anchor c x) := by
  constructor
  · intro s t h o m e wc
    have ax := extra_reg h.2.1 o m e wc
    refine ⟨wc,ax,?_,?_⟩
    · rw [CT0Pop.spObs o]; exact h.2.2.1
    rw [CT0Pop.addrObs x o]
    exact CT0Pop.reg h.2.2.2 o m wc ax.2.2.2.1
  · intro s t _ _ _ h o a b r m wc
    have ax := extra_fetch h.2.1 o a b r m wc
    refine ⟨wc,ax,?_,?_⟩
    · rw [CT0Pop.spObs o]; exact h.2.2.1
    rw [CT0Pop.addrObs x o]
    exact CT0Pop.fetch h.2.2.2 o a b m h.1 wc ax.2.2.2.1

theorem loadFrame (c : Context) (x : IsaWitness.Release.TwoRun.LdpExact.Op) (w : BitVec 32) : Framed w (Load c x) :=
  loadFrameAt id c x w

theorem storeObs {s t : State} (x : StpOffset.Fields) (o : ObsKeep s t) :
    IsaWitness.Release.TwoRun.StpWord.addr x t = IsaWitness.Release.TwoRun.StpWord.addr x s := by
  unfold IsaWitness.Release.TwoRun.StpWord.addr IsaWitness.Release.TwoRun.StpWord.seen
  rw [IsaWitness.Release.Export.KitLdpPost.baseVal_see,IsaWitness.Release.Export.KitLdpPost.baseVal_see,CT0Pop.baseObs o]

theorem storeFrame (c : Context) (x : StpOffset.Fields) (w : BitVec 32) : Framed w (Store c x) := by
  constructor
  · intro s t h o m e wc
    have ax := extra_reg h.2.1 o m e wc
    refine ⟨wc,ax,?_,?_⟩
    · rw [CT0Pop.spObs o]; exact h.2.2.1
    rw [storeObs x o]
    exact CT0Stp.reg h.2.2.2 o m wc ax.2.2.2.1
  · intro s t _ _ _ h o a b r m wc
    have ax := extra_fetch h.2.1 o a b r m wc
    refine ⟨wc,ax,?_,?_⟩
    · rw [CT0Pop.spObs o]; exact h.2.2.1
    rw [storeObs x o]
    exact CT0Stp.fetch h.2.2.2 o a b m h.1 wc ax.2.2.2.1

variable {c : Context} {p q : Point} {w : BitVec 32} {D : State → Prop} {mid : Nat → Bool}

def word (dec : Dec c p.secret mid w D) (fr : Framed w D)
    (mono : ∀ i, p.secret i = true → mid i = true)
    (auth : ∀ s, p.holds s → AuthorityFor c.sec c.r0 p.secret w D s)
    (prog : ∀ s, p.holds s → ∃ u, UserCycle Rat fullInventory s u)
    (up : ∀ s u, p.holds s → UserCycle Rat fullInventory s u → q.holds u)
    (recover : ∀ (i : Fin 31), mid i.val = true → q.secret i.val = false →
      ∀ s u, q.holds s → q.holds u → Low (kernelLab mid c.sec) s u →
        s.regs.gpr[i] = u.regs.gpr[i]) :
    Word c w p q where
  D := fun s => WordCore w s ∧ D s
  E := fun _ => True
  mid := mid
  mono := mono
  dec := by
    refine SPairM.mono ?_ ?_ (fun _ _ h => h) (fun _ _ h => h) dec.1
    · intro s t h
      exact ⟨h.1,⟨h.2.1.1,h.2.1.2.1,h.2.1.2.2.2⟩,⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.2⟩⟩
    intro s t h
    exact ⟨h.1,⟨h.2.1.1,h.2.1.2.1,h.2.1.1,h.2.1.2.2⟩,⟨h.2.2.1,h.2.2.2.1,h.2.2.1,h.2.2.2.2⟩⟩
  ok := fun s h => dec.2 s ⟨h.1,h.2.1,h.2.2.2⟩
  see := by
    intro s t h
    obtain ⟨⟨a,b,d⟩,f⟩ := auth s h.2.1
    obtain ⟨⟨i,j,k⟩,g⟩ := auth t h.2.2
    exact ⟨⟨⟨agreeReset (s := s) (t := t) h.1.regs,h.1.choice,h.1.occ,h.1.mem,trivial,trivial⟩,
      ⟨a,b,a,d⟩,⟨i,j,i,k⟩⟩,f,g⟩
  up := up
  prog := prog
  frame := .inr fr
  recover := recover

local notation "I₀" => (IsaWitness.Forms.Export.instance
  (Q := @CensusEncQV2) (V := IsaWitness.Release.Export.FormInventory.quiet))

theorem baseEq {f : Nat → Bool} {s t : Regs} (h : Agree (kernelPub f) s t)
    (rn : BitVec 5) (vis : rn.toNat < 31 → f rn.toNat = false) :
    IsaWitness.Release.Export.KitLdpPost.baseVal rn s = IsaWitness.Release.Export.KitLdpPost.baseVal rn t := by
  unfold IsaWitness.Release.Export.KitLdpPost.baseVal
  rw [CT0Stack.spAgree h]
  split
  · rfl
  exact (CT0StackReg.readAgree rn vis h).1

theorem loadDecAt (anchor : BitVec 64 → BitVec 64)
    (events : LdpExact.PairEvents (fun pub va _ => IsaWitness.Release.TwoRun.LdpExact.FactsAt pub (anchor va) va))
    (c : Context) (f : Nat → Bool) (x : LdpOffset.Fields)
    (sf : x.sf = 1#1) (ov : LdpOffset.ovLDP x = false)
    (vis : x.Rn.toNat < 31 → f x.Rn.toNat = false)
    (r : f x.Rt.toNat = true) (r' : f x.Rt2.toNat = true) :
    Dec c f f (LdpOffset.data.encode x) (LoadAt anchor c (IsaWitness.Release.TwoRun.LdpExact.offset x sf ov)) := by
  let y := IsaWitness.Release.TwoRun.LdpExact.offset x sf ov
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    LdpOffset.form LdpOffset.data rfl
  refine CT0Pop.pairedAtWith anchor y ?_ hv (by change -1 < LdpOffset.form.seeIndex; decide) rfl (by intro h; cases h) f r r'
    c.sec c.r0 (LoadAt anchor c y) (fun s h => h.1.2.1) ?_ (fun s h => h.2.2) ?_
  · rw [IsaWitness.Release.TwoRun.LdpExact.offset_len x sf ov]
    exact @events
  · intro s h eq
    have al := h.2.1 eq
    change (_ && (s.regs.SP_EL0 != Align_bits s.regs.SP_EL0 16)) = false
    simp only [al,Bool.and_false]
  intro s t h
  unfold IsaWitness.Release.TwoRun.LdpExact.addr IsaWitness.Release.Export.KitLdpExact.address IsaWitness.Release.TwoRun.LdpExact.seen
  rw [IsaWitness.Release.Export.KitLdpPost.baseVal_see,IsaWitness.Release.Export.KitLdpPost.baseVal_see,baseEq h.1.regs y.rn vis]

theorem loadDec (c : Context) (f : Nat → Bool) (x : LdpOffset.Fields)
    (sf : x.sf = 1#1) (ov : LdpOffset.ovLDP x = false)
    (vis : x.Rn.toNat < 31 → f x.Rn.toNat = false)
    (r : f x.Rt.toNat = true) (r' : f x.Rt2.toNat = true) :
    Dec c f f (LdpOffset.data.encode x) (Load c (IsaWitness.Release.TwoRun.LdpExact.offset x sf ov)) := by
  refine loadDecAt id ?_ c f x sf ov vis r r'
  intro pub mem r I i ctl u g s t x y va tc D a b h sys l m rx ry left right
  letI := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch.Kit_LoadStore_Reads
  exact LdpExact.observe i ctl u g (Or.inr rfl) h sys (l.aligned tc (Or.inr rfl)) (m.aligned tc (Or.inr rfl)) rx ry left right

theorem storeDec (events : IsaWitness.Release.TwoRun.StpWord.WriteEvents) (c : Context) (f : Nat → Bool) (x : StpOffset.Fields)
    (sf : x.sf = 1#1) (ov : StpOffset.ovST x = false)
    (vis : x.Rn.toNat < 31 → f x.Rn.toNat = false) :
    Dec c f f (StpOffset.data.encode x) (Store c x) := by
  refine CT0Stp.pairedAtBase events x sf ov f c.sec c.r0 (Store c x)
    (fun s h => h.1.2.1) (fun s h => h.2.2) ?_ ?_
  · intro s h eq
    have al := h.2.1 eq
    change (_ && (s.regs.SP_EL0 != Align_bits s.regs.SP_EL0 16)) = false
    simp only [al,Bool.and_false]
  intro s t h
  unfold IsaWitness.Release.TwoRun.StpWord.addr IsaWitness.Release.TwoRun.StpWord.seen
  rw [IsaWitness.Release.Export.KitLdpPost.baseVal_see,IsaWitness.Release.Export.KitLdpPost.baseVal_see,baseEq h.1.regs x.Rn vis]

theorem branchDec (c : Context) (f : Nat → Bool) (x : BitVec 26) :
    Dec c f f (CT0Bl.word x) (Core c) :=
  CT0Bl.paired x f c.sec c.r0 (Core c) fun _ h => ⟨h.1,h.2.1,h.2.2.2.2 trivial⟩

theorem regDec (c : Context) {f g : Nat → Bool} {w : BitVec 32}
    (h : CT0Reg.Paired w f g) : Dec c f g w (Core c) :=
  h c.sec c.r0 (Core c) (fun _ a => ⟨a.1,a.2.1⟩)

open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open IsaWitness.Std.Mem.Store
open StoreFrame CertiFFI.Card.Walk.OpStep

variable {E : Env} {s : State} {pc : BitVec 64}

theorem coreAuth (f : Nat → Bool) (cur : Cursor E.code s pc w)
    (p : Physical c.sec c.r0 (seeReset s)) :
    AuthorityFor c.sec c.r0 f w (Core c) s :=
  authorityFor_cursor (E := E) (x := pairFields 0) (load := False) (ret := True)
    cur p (fun h => h.elim)

structure PairView (n : Nat) (u : State) (va : BitVec 64) : Prop where
  aligned : va.toNat % 8 = 0
  low : va.toNat + 16 ≤ 2 ^ 55
  bytes : ∀ i < n, (IsaWitness.Std.Translate.el0ReadByte? u (va + BitVec.ofNat 64 i)).isSome
  normal : ∀ i < n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf u (va + BitVec.ofNat 64 i)

theorem pairAuth (f : Nat → Bool) (x : IsaWitness.Release.TwoRun.LdpExact.Op) (cur : Cursor E.code s pc w)
    (p : Physical c.sec c.r0 (seeReset s)) (sp : stackOK s.regs.SP_EL0 x.rn)
    (src : PairView (IsaWitness.Release.TwoRun.LdpExact.len x) (seeReset s) (IsaWitness.Release.TwoRun.LdpExact.addr x (seeReset s))) :
    AuthorityFor c.sec c.r0 f w (Load c x) s := by
  obtain ⟨⟨wc,wb,ex⟩,fr⟩ := coreAuth (c := c) f cur p
  obtain ⟨_,_,_,b⟩ := cur.ready.start
  exact ⟨⟨wc,wb,ex,sp,IsaWitness.Release.Export.TwoRunLdpScope.ldpScope_of_ready fr b.H p.enc _ src.aligned src.low,
    b.H.hdataBacked,cur.sep,src.low,src.bytes,src.normal⟩,fr⟩

theorem loadAuth (f : Nat → Bool) (x : IsaWitness.Release.TwoRun.LdpExact.Op) (cur : Cursor E.code s pc w)
    (p : Physical c.sec c.r0 (seeReset s)) (sp : stackOK s.regs.SP_EL0 x.rn)
    (src : PairSource (seeReset s) (IsaWitness.Release.TwoRun.LdpExact.addr x (seeReset s))) :
    AuthorityFor c.sec c.r0 f w (Load c x) s := by
  have sz : IsaWitness.Release.TwoRun.LdpExact.len x ≤ 16 := by unfold IsaWitness.Release.TwoRun.LdpExact.len; have := x.size; omega
  exact pairAuth f x cur p sp ⟨src.aligned,src.low,fun i hi => src.bytes i (by omega),
    fun i hi => src.normal i (by omega)⟩

theorem storeAuth (f : Nat → Bool) (x : StpOffset.Fields) (cur : Cursor E.code s pc w)
    (p : Physical c.sec c.r0 (seeReset s)) (sp : stackOK s.regs.SP_EL0 x.Rn)
    (wr : WriteNormalOK E s (IsaWitness.Release.TwoRun.StpWord.addr x (seeReset s)) 16)
    (al : isAligned (IsaWitness.Release.TwoRun.StpWord.addr x (seeReset s)) 8 = true)
    (dst : Destination (fun a => ¬ c.sec a) (seeReset s) (IsaWitness.Release.TwoRun.StpWord.addr x (seeReset s)) 16) :
    AuthorityFor c.sec c.r0 f w (Store c x) s := by
  obtain ⟨⟨wc,wb,ex⟩,fr⟩ := coreAuth (c := c) f cur p
  obtain ⟨_,_,_,b⟩ := cur.ready.start
  exact ⟨⟨wc,wb,ex,sp,IsaWitness.Release.Export.TwoRunLdpScope.ldpScope_of_ready fr b.H p.enc _ (beq_iff_eq.mp al)
    wr.access.low,b.H.hdataBacked,dst,wr.access.low,wr.normal,al⟩,fr⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Caller
