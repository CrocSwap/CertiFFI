/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0DecodeCore
public import CertiFFI.Card.Rules.Release.TwoRun.LdpNormal

/-! A checked instruction rule derives two-run decode and fetch authority
from the memory views of a single visit. -/
open IsaWitness.Release.TwoRun.StoreFrame (Destination)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Decode
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Listing CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep (stackOK WriteNormalOK)
open StoreFrame IsaWitness.Std.Mem.Store
open CT0Route CT0KernelEnv CT0ScIsZero CT0Caller
open IsaWitness.Forms.Impl.Forms.LoadStore
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6 (ObsKeep)

def reject (w : BitVec 32) : Rule w :=
  core w (fun _ => false) (by intro _ _ _ h; cases h)

def loadRule (x : IsaWitness.Release.TwoRun.LdpExact.Op)
    (dec : ∀ [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts],
      ∀ (c : Context) (f : Mask), (x.rn.toNat < 31 → f x.rn.toNat = false) →
        f x.rt.toNat = true → f x.rt2.toNat = true →
        Dec c f f (IsaWitness.Release.TwoRun.LdpExact.word x) (Load c x)) : Rule (IsaWitness.Release.TwoRun.LdpExact.word x) where
  check := fun f => visible f x.rn && f x.rt.toNat && f x.rt2.toNat
  view := fun _ _ s => stackOK s.regs.SP_EL0 x.rn ∧
    PairView (IsaWitness.Release.TwoRun.LdpExact.len x) (seeReset s) (IsaWitness.Release.TwoRun.LdpExact.addr x (seeReset s))
  extra := fun c => Load c x
  dec := by
    intro _ _ c _ f mono _ h
    apply weaken mono
    simp only [Bool.and_eq_true] at h
    exact dec c f (visibleBase h.1.1) h.1.2 h.2
  frame := fun c => loadFrame c x _
  auth := fun _ f _ _ _ cur phys v => pairAuth f x cur phys v.1 v.2

local notation "I₀" => (IsaWitness.Forms.Export.instance
  (Q := @CensusEncQV2) (V := IsaWitness.Release.Export.FormInventory.quiet))

def pairedLoad (y : IsaWitness.Release.TwoRun.LdpExact.Op)
    (hv : FormValid y.data (@CensusEncQV2) IsaWitness.Release.Export.FormInventory.quiet)
    (lt : -1 < y.form.seeIndex) (floor : y.form.seeFloor = none)
    (sp : y.post = true → y.rn.toNat = 31) : Rule (IsaWitness.Release.TwoRun.LdpExact.word y) :=
  loadRule y (by
      intro _ c f vis r r'
      refine CT0Pop.pairedAt y hv lt floor sp f r r' c.sec c.r0 (Load c y) (fun _ a => a.1.2.1) ?_
        (fun _ a => a.2.2) ?_
      · intro s a eq
        have al := a.2.1 eq
        change (_ && (s.regs.SP_EL0 != Align_bits s.regs.SP_EL0 16)) = false
        simp only [al,Bool.and_false]
      intro s t a
      unfold IsaWitness.Release.TwoRun.LdpExact.addr IsaWitness.Release.Export.KitLdpExact.address IsaWitness.Release.TwoRun.LdpExact.seen
      rw [IsaWitness.Release.Export.KitLdpPost.baseVal_see,IsaWitness.Release.Export.KitLdpPost.baseVal_see,baseEq a.1.regs y.rn vis])

/-- A grant for arbitrary normal-memory reads is needed only on a crossing visit.
Aligned callers retain the direct read proof. -/
def ReadMode (va : BitVec 64) := va.toNat % 8 = 0 ∨ LdpExact.NormalEvents

structure WideView (s : State) (va : BitVec 64) : Prop where
  mode : ReadMode va
  low : va.toNat + 16 ≤ 2 ^ 55
  bytes : ∀ i < 16, (IsaWitness.Std.Translate.el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome
  normal : ∀ i < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf s (va + BitVec.ofNat 64 i)

theorem wideAligned {s : State} {va : BitVec 64} (v : PairView 16 s va) : WideView s va :=
  ⟨.inl v.aligned,v.low,v.bytes,v.normal⟩

def Wide (x : IsaWitness.Release.TwoRun.LdpExact.Op) (c : Context) (s : State) :=
  LoadAt IsaWitness.Release.TwoRun.LdpExact.scopeAddress c x s ∧ ReadMode (IsaWitness.Release.TwoRun.LdpExact.addr x s)

theorem restrict {c : Context} {f : Mask} {w : BitVec 32} {D A : State → Prop}
    (d : Dec c f f w A) (sub : ∀ s, D s → A s) : Dec c f f w D := by
  have le (s : State) (h : (kernelDLab f c.sec w c.r0 D).sinv s) :
      (kernelDLab f c.sec w c.r0 A).sinv s := ⟨h.1,h.2.1,sub s h.2.2⟩
  refine ⟨?_,fun s h => d.2 s (le s h)⟩
  intro s t h
  obtain ⟨u,a⟩ := d.2 s (le s h.2.1)
  obtain ⟨v,b⟩ := d.2 t (le t h.2.2)
  have r := d.1 s t ⟨h.1,le s h.2.1,le t h.2.2⟩
  unfold SPairAt at r ⊢
  rw [a,b] at r ⊢
  exact r

def wideLoad (x : LdpOffset.Fields) (sf : x.sf = 1#1) (ov : LdpOffset.ovLDP x = false) :
    Rule (Op.ldp x).encode :=
  let y := IsaWitness.Release.TwoRun.LdpExact.offset x sf ov
  { check := fun f => visible f x.Rn && f x.Rt.toNat && f x.Rt2.toNat
    view := fun _ _ s => stackOK s.regs.SP_EL0 x.Rn ∧
      WideView (seeReset s) (IsaWitness.Release.TwoRun.LdpExact.addr y (seeReset s))
    extra := Wide y
    dec := by
      intro _ _ c _ f mono _ h
      apply weaken mono
      simp only [Bool.and_eq_true] at h
      by_cases ev : LdpExact.NormalEvents
      · exact restrict (loadDecAt IsaWitness.Release.TwoRun.LdpExact.scopeAddress ev c f x sf ov (visibleBase h.1.1) h.1.2 h.2)
          (fun _ a => a.1)
      refine restrict (loadDec c f x sf ov (visibleBase h.1.1) h.1.2 h.2) ?_
      intro s a
      refine ⟨a.1.1,a.1.2.1,?_⟩
      have b := a.1.2.2
      simp only [IsaWitness.Release.TwoRun.LdpExact.scopeAddress,a.2.resolve_right ev,↓reduceIte] at b
      exact b
    frame := by
      intro c
      have fr := loadFrameAt IsaWitness.Release.TwoRun.LdpExact.scopeAddress c y (Op.ldp x).encode
      constructor
      · intro s t h o m e wc
        refine ⟨wc,(fr.1 s t ⟨h.1,h.2.1⟩ o m e wc).2,?_⟩
        rw [CT0Pop.addrObs y o]
        exact h.2.2
      intro s t cfg pa upd h o a b r m wc
      refine ⟨wc,(fr.2 s t cfg pa upd ⟨h.1,h.2.1⟩ o a b r m wc).2,?_⟩
      rw [CT0Pop.addrObs y o]
      exact h.2.2
    auth := by
      intro c f E s pc cur phys v
      obtain ⟨⟨wc,wb,ex⟩,fr⟩ := coreAuth (c := c) f cur phys
      obtain ⟨_,_,_,b⟩ := cur.ready.start
      let va := IsaWitness.Release.TwoRun.LdpExact.addr y (seeReset s)
      have al : (IsaWitness.Release.TwoRun.LdpExact.scopeAddress va).toNat % 8 = 0 := by
        unfold IsaWitness.Release.TwoRun.LdpExact.scopeAddress; split
        · assumption
        rfl
      have le : (IsaWitness.Release.TwoRun.LdpExact.scopeAddress va).toNat + 16 ≤ 2 ^ 55 := by
        unfold IsaWitness.Release.TwoRun.LdpExact.scopeAddress; split
        · exact v.2.low
        decide
      have sz : IsaWitness.Release.TwoRun.LdpExact.len y = 16 := IsaWitness.Release.TwoRun.LdpExact.offset_len x sf ov
      exact ⟨⟨wc,wb,⟨ex,v.1,IsaWitness.Release.Export.TwoRunLdpScope.ldpScope_of_ready fr b.H phys.enc _ al le,
        b.H.hdataBacked,cur.sep,v.2.low,fun i hi => v.2.bytes i (by omega),
        fun i hi => v.2.normal i (by omega)⟩,v.2.mode⟩,fr⟩ }

def load (x : LdpOffset.Fields) : Rule (Op.ldp x).encode :=
  if h : x.sf = 1#1 ∧ LdpOffset.ovLDP x = false then
    wideLoad x h.1 h.2
  else if h : x.sf = 0#1 ∧ LdpOffset.ovLDP x = false then
    pairedLoad (IsaWitness.Release.TwoRun.LdpExact.narrow x h.1 h.2)
      ((IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid LdpOffset.form LdpOffset.data rfl)
      (by change -1 < LdpOffset.form.seeIndex; decide) rfl (by intro e; cases e)
  else reject _

def pop (x : LdpPost.Fields) : Rule (Op.ldpPost x).encode :=
  if h : x.sf = 1#1 ∧ LdpPost.ovWB x = false ∧ LdpPost.ovLDP x = false ∧ x.Rn.toNat = 31 then
    pairedLoad (IsaWitness.Release.TwoRun.LdpExact.postIndex x h.1 h.2.1 h.2.2.1)
      ((IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid LdpPost.form LdpPost.data rfl)
      (by change -1 < LdpPost.form.seeIndex; decide) rfl (fun _ => h.2.2.2)
  else reject _

def WriteView (c : Context) (E : Env) (s : State) (va : BitVec 64) :=
  WriteNormalOK E s va 16 ∧ isAligned va 8 = true ∧
    Destination (fun a => ¬ c.sec a) (seeReset s) va 16

def store (x : StpOffset.Fields) : Rule (Op.stp x).encode :=
  if h : x.sf = 1#1 ∧ StpOffset.ovST x = false then
    { check := fun f => visible f x.Rn
      view := fun c E s => stackOK s.regs.SP_EL0 x.Rn ∧ WriteView c E s (IsaWitness.Release.TwoRun.StpWord.addr x (seeReset s))
      extra := fun c => Store c x
      dec := fun e c _ f mono _ v => weaken mono (storeDec e.pair c f x h.1 h.2 (visibleBase v))
      frame := fun c => storeFrame c x _
      auth := fun _ f _ _ _ cur phys v => storeAuth f x cur phys v.1 v.2.1 v.2.2.1 v.2.2.2 }
  else reject _

def PushFor (dest : Nat → Prop) (c : Context) (x : StpPre.Fields) (s : State) :=
  Core c s ∧ stackOK s.regs.SP_EL0 x.Rn ∧
    IsaWitness.Release.TwoRun.StpWord.Facts (fun a => ¬ c.sec a) (IsaWitness.Release.TwoRun.StpPreWord.addr x s) s dest

abbrev PushFacts (c : Context) := PushFor (fun a => ¬ ¬ c.sec a) c

theorem pushObs {s t : State} (x : StpPre.Fields) (o : ObsKeep s t) :
    IsaWitness.Release.TwoRun.StpPreWord.addr x t = IsaWitness.Release.TwoRun.StpPreWord.addr x s := by
  unfold IsaWitness.Release.TwoRun.StpPreWord.addr IsaWitness.Release.TwoRun.StpPreWord.seen
  rw [IsaWitness.Release.Export.KitLdpPost.baseVal_see,IsaWitness.Release.Export.KitLdpPost.baseVal_see,CT0Pop.baseObs o]

theorem pushFrameFor (dest : Nat → Prop) (c : Context) (x : StpPre.Fields) (w : BitVec 32) : Framed w (PushFor dest c x) := by
  constructor
  · intro s t h o m e wc
    have ax := extra_reg h.2.1 o m e wc
    refine ⟨wc,ax,?_,?_⟩
    · rw [CT0Pop.spObs o]; exact h.2.2.1
    rw [pushObs x o]
    exact CT0Stp.reg h.2.2.2 o m wc ax.2.2.2.1
  · intro s t _ _ _ h o a b r m wc
    have ax := extra_fetch h.2.1 o a b r m wc
    refine ⟨wc,ax,?_,?_⟩
    · rw [CT0Pop.spObs o]; exact h.2.2.1
    rw [pushObs x o]
    exact CT0Stp.fetch h.2.2.2 o a b m h.1 wc ax.2.2.2.1

theorem pushFrame (c : Context) (x : StpPre.Fields) (w : BitVec 32) : Framed w (PushFacts c x) :=
  pushFrameFor _ c x w

def push (x : StpPre.Fields) : Rule (Op.stpPre x).encode :=
  if h : x.sf = 1#1 ∧ StpPre.ovST x = false ∧ x.Rn.toNat = 31 then
    { check := fun _ => true
      view := fun c E s => stackOK s.regs.SP_EL0 x.Rn ∧
        WriteView c E s (IsaWitness.Release.TwoRun.StpPreWord.addr x (seeReset s))
      extra := fun c => PushFacts c x
      dec := by
        intro _ e c _ f mono _ _
        apply weaken mono
        refine CT0Stack.preStore e.pair x h.1 h.2.1 h.2.2 f c.sec c.r0 (PushFacts c x)
          (fun _ a => a.1.2.1) ?_ (fun _ a => a.2.2)
        intro s a
        have al := a.2.1 h.2.2
        change (_ && (s.regs.SP_EL0 != Align_bits s.regs.SP_EL0 16)) = false
        simp only [al,Bool.and_false]
      frame := fun c => pushFrame c x _
      auth := by
        intro c f E s pc cur p v
        obtain ⟨sp,wr,al,dst⟩ := v
        obtain ⟨⟨wc,wb,ex⟩,fr⟩ := coreAuth (c := c) f cur p
        obtain ⟨_,_,_,b⟩ := cur.ready.start
        exact ⟨⟨wc,wb,ex,sp,IsaWitness.Release.Export.TwoRunLdpScope.ldpScope_of_ready fr b.H p.enc _ (beq_iff_eq.mp al)
          wr.access.low,b.H.hdataBacked,dst,wr.access.low,wr.normal,al⟩,fr⟩ }
  else reject _

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Decode
end
