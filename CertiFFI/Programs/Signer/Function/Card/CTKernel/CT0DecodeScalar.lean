/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Indexed
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0DecodePair

/-! Scalar load and store rules with stack or post-index addressing. -/
open IsaWitness.Release.TwoRun.ScalarIndex (Op Shape addr base n seen word)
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
open CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex
open IsaWitness.Release.TwoRun.ScalarIndex hiding Op word
open IsaWitness.Forms
open IsaWitness.Std.Translate (el0ReadByte?)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

theorem addrObs {s t : State} (x : IsaWitness.Release.TwoRun.ScalarIndex.Op) (o : ObsKeep s t) :
    addr x t = addr x s := by
  unfold addr base seen
  simp only [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs,IsaWitness.Release.Export.KitLdpPost.baseVal_see,CT0Pop.baseObs o]

theorem addrEq {s t : State} {f : Mask} (x : IsaWitness.Release.TwoRun.ScalarIndex.Op)
    (vis : visible f x.rn = true) (a : Agree (kernelPub f) s.regs t.regs) :
    addr x s = addr x t := by
  unfold addr base seen
  simp only [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs,IsaWitness.Release.Export.KitLdpPost.baseVal_see,baseEq a x.rn (visibleBase vis)]

theorem stack (x : IsaWitness.Release.TwoRun.ScalarIndex.Op) (s : State) (h : stackOK s.regs.SP_EL0 x.rn)
    (eq : x.rn.toNat = 31) : IsaWitness.Forms.Impl.LdstKit.spBad (seen x s).regs = false := by
  unfold seen
  rw [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs]
  change (_ && (s.regs.SP_EL0 != Align_bits s.regs.SP_EL0 16)) = false
  simp only [h eq,Bool.and_false]

def Source (s : State) (va : BitVec 64) (len : Nat) :=
  IsaWitness.Release.TwoRun.ScalarIndex.Read.Mode va len (seeReset s) ∧ va.toNat + len ≤ 2 ^ 55 ∧
    (el0ReadByte? (seeReset s) va).isSome

def Target (allow : BitVec 64 → Prop) (c : Context) (E : Env) (s : State) (va : BitVec 64) (len alignment : Nat) :=
  allow va ∧ isAligned va alignment = true ∧ WriteNormalOK E s va len ∧
    Destination (fun a => ¬ c.sec a) (seeReset s) va len

def ReadExtra (c : Context) (x : IsaWitness.Release.TwoRun.ScalarIndex.Op) (s : State) :=
  Core c s ∧ stackOK s.regs.SP_EL0 x.rn ∧
    IsaWitness.Release.TwoRun.ScalarIndex.Read.Facts (fun a => ¬ c.sec a) (addr x s) (n x) s

theorem readFrame (c : Context) (x : IsaWitness.Release.TwoRun.ScalarIndex.Op) (w : BitVec 32) : Framed w (ReadExtra c x) := by
  constructor
  · intro s t h o m e wc
    have ax := extra_reg h.2.1 o m e wc
    refine ⟨wc,ax,?_,?_⟩
    · rw [CT0Pop.spObs o]; exact h.2.2.1
    rw [addrObs x o]
    exact CT0Indexed.reg h.2.2.2 o m wc ax.2.2.2.1
  · intro s t _ _ _ h o a b r m wc
    have ax := extra_fetch h.2.1 o a b r m wc
    refine ⟨wc,ax,?_,?_⟩
    · rw [CT0Pop.spObs o]; exact h.2.2.1
    rw [addrObs x o]
    exact CT0Indexed.fetch h.2.2.2 o a b m h.1 wc ax.2.2.2.1

def indexedRead (x : IsaWitness.Release.TwoRun.ScalarIndex.Op)
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid x.data Q V) (shape : Shape x (IsaWitness.Release.TwoRun.ScalarIndex.Read.prog x))
    (lt : -1 < x.form.seeIndex) (floor : x.form.seeFloor = none)
    (noSP : x.post = true → x.rn.toNat ≠ 31) (size : n x = 1 ∨ n x = 4 ∨ n x = 8) :
    Rule (IsaWitness.Release.TwoRun.ScalarIndex.word x) where
  before := fun f => visible f x.rn
  check := fun f => (visible f x.rn || x.rn == x.rt) && f x.rt.toNat
  view := fun _ _ s => stackOK s.regs.SP_EL0 x.rn ∧
    Source s (addr x (seeReset s)) (n x)
  extra := fun c => ReadExtra c x
  dec := by
    intro _ e c f g mono base vis
    simp only [Bool.and_eq_true] at vis
    exact CT0Indexed.pairedRead e.read x hv shape noSP lt floor f g mono vis.2 c.sec c.r0
      (ReadExtra c x) (fun _ h => h.1.2.1) (fun s h => stack x s h.2.1)
      (fun _ h => h.2.2) (fun s t h => addrEq x base h.1.regs)
  frame := fun c => readFrame c x _
  auth := by
    intro c f E s pc cur p v
    obtain ⟨⟨wc,wb,ex⟩,fr⟩ := coreAuth (c := c) f cur p
    obtain ⟨_,_,_,b⟩ := cur.ready.start
    obtain ⟨sp,al,lo,rd⟩ := v
    refine ⟨⟨wc,wb,ex,sp,?_,b.H.hdataBacked,lo,rd,size,al,cur.sep⟩,fr⟩
    exact IsaWitness.Release.Export.TwoRunLdpScope.ldpScope_of_ready fr b.H p.enc 0 (by decide) (by decide)

def WriteFor (dest : Nat → Prop) (allow : BitVec 64 → Prop) (c : Context) (x : IsaWitness.Release.TwoRun.ScalarIndex.Op) (bytes alignment : Nat) (s : State) :=
  Core c s ∧ stackOK s.regs.SP_EL0 x.rn ∧
    allow (addr x s) ∧ IsaWitness.Release.TwoRun.ScalarStore.Facts (fun a => ¬ c.sec a) (addr x s) bytes s alignment dest

abbrev WriteExtra (allow : BitVec 64 → Prop) (c : Context) :=
  WriteFor (fun a => ¬ ¬ c.sec a) allow c

theorem writeFrameFor (dest : Nat → Prop) (allow : BitVec 64 → Prop) (c : Context) (x : IsaWitness.Release.TwoRun.ScalarIndex.Op) (bytes alignment : Nat) (w : BitVec 32) : Framed w (WriteFor dest allow c x bytes alignment) := by
  constructor
  · intro s t h o m e wc
    have ax := extra_reg h.2.1 o m e wc
    refine ⟨wc,ax,?_,?_⟩
    · rw [CT0Pop.spObs o]; exact h.2.2.1
    rw [addrObs x o]
    refine ⟨h.2.2.2.1,?_⟩
    exact CT0Scalar.reg h.2.2.2.2 o m wc ax.2.2.2.1
  · intro s t _ _ _ h o a b r m wc
    have ax := extra_fetch h.2.1 o a b r m wc
    refine ⟨wc,ax,?_,?_⟩
    · rw [CT0Pop.spObs o]; exact h.2.2.1
    rw [addrObs x o]
    refine ⟨h.2.2.2.1,?_⟩
    exact CT0Scalar.fetch h.2.2.2.2 o a b m h.1 wc ax.2.2.2.1

theorem writeFrame (allow : BitVec 64 → Prop) (c : Context) (x : IsaWitness.Release.TwoRun.ScalarIndex.Op)
    (bytes alignment : Nat) (w : BitVec 32) : Framed w (WriteExtra allow c x bytes alignment) :=
  writeFrameFor _ allow c x bytes alignment w

def writeRule (allow : BitVec 64 → Prop) (x : IsaWitness.Release.TwoRun.ScalarIndex.Op) (bytes alignment : Nat)
    (size : bytes = 1 ∨ bytes = 4 ∨ bytes = 8 ∨ bytes = 16)
    (run : ∀ [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts],
      ∀ (e : Events) (c : Context) (f : Mask), visible f x.rn = true →
      Dec c f f (IsaWitness.Release.TwoRun.ScalarIndex.word x) (WriteExtra allow c x bytes alignment)) :
    Rule (IsaWitness.Release.TwoRun.ScalarIndex.word x) where
  check := fun f => visible f x.rn
  view := fun c E s => stackOK s.regs.SP_EL0 x.rn ∧
    Target allow c E s (addr x (seeReset s)) bytes alignment
  extra := fun c => WriteExtra allow c x bytes alignment
  dec := fun e c _ f mono _ vis => weaken mono (run e c f vis)
  frame := fun c => writeFrame allow c x bytes alignment _
  auth := by
    intro c f E s pc cur p v
    obtain ⟨⟨wc,wb,ex⟩,fr⟩ := coreAuth (c := c) f cur p
    obtain ⟨_,_,_,b⟩ := cur.ready.start
    obtain ⟨sp,grant,al,wr,dst⟩ := v
    exact ⟨⟨wc,wb,ex,sp,grant,IsaWitness.Release.Export.TwoRunLdpScope.ldpScope_of_ready fr b.H p.enc 0 (by decide) (by decide),
      b.H.hdataBacked,dst,wr.access.low,wr.normal,by omega,al⟩,fr⟩

def indexedWrite (x : IsaWitness.Release.TwoRun.ScalarIndex.Op)
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid x.data Q V) (shape : Shape x (IsaWitness.Release.TwoRun.ScalarIndex.Write.prog x))
    (lt : -1 < x.form.seeIndex) (floor : x.form.seeFloor = none)
    (noSP : x.post = true → x.rn.toNat ≠ 31) (size : n x = 1 ∨ n x = 4 ∨ n x = 8) :
    Rule (IsaWitness.Release.TwoRun.ScalarIndex.word x) :=
  writeRule (fun _ => True) x (n x) (n x) (by omega) (by
    intro _ e c f vis
    exact CT0Indexed.pairedWrite e.write x hv shape noSP lt floor f c.sec c.r0
      (WriteExtra (fun _ => True) c x (n x) (n x)) (fun _ h => h.1.2.1) (fun s h => stack x s h.2.1)
      (fun _ h => h.2.2.2) (fun s t h => addrEq x vis h.1.regs))

def indexedPair (x : IsaWitness.Release.TwoRun.ScalarIndex.Op) (rt2 : BitVec 5)
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid x.data Q V) (shape : Shape x (IsaWitness.Release.TwoRun.PairIndex.prog x rt2))
    (lt : -1 < x.form.seeIndex) (floor : x.form.seeFloor = none)
    (noSP : x.post = true → x.rn.toNat ≠ 31)
    (size : IsaWitness.Release.TwoRun.PairIndex.len x = 8 ∨ IsaWitness.Release.TwoRun.PairIndex.len x = 16) : Rule (IsaWitness.Release.TwoRun.ScalarIndex.word x) :=
  writeRule (IsaWitness.Release.TwoRun.PairIndex.Permission (IsaWitness.Release.TwoRun.PairIndex.len x)) x (IsaWitness.Release.TwoRun.PairIndex.len x) (IsaWitness.Release.TwoRun.PairIndex.len x / 2) (by omega) (by
    intro _ e c f vis
    have events : IsaWitness.Release.TwoRun.StpWord.EventsAt (IsaWitness.Release.TwoRun.PairIndex.len x) := by
      rcases size with w|w
      · rw [w]; exact e.pair8
      rw [w]; exact e.pair
    exact CT0Indexed.pairedStore x rt2 events size hv shape noSP lt floor f c.sec c.r0
      (WriteExtra (IsaWitness.Release.TwoRun.PairIndex.Permission (IsaWitness.Release.TwoRun.PairIndex.len x)) c x (IsaWitness.Release.TwoRun.PairIndex.len x) (IsaWitness.Release.TwoRun.PairIndex.len x / 2)) (fun _ h => h.1.2.1) (fun s h => stack x s h.2.1)
      (fun _ h => h.2.2.2) (fun _ h => h.2.2.1) (fun s t h => addrEq x vis h.1.regs))

local notation "I₀" => (IsaWitness.Forms.Export.instance
  (Q := @CensusEncQV2) (V := IsaWitness.Release.Export.FormInventory.quiet))

def storePair (x : StpOffset.Fields) : Rule (Op.stp x).encode :=
  if h : x.sf = 0#1 ∧ StpOffset.ovST x = false then
    indexedPair (IsaWitness.Release.TwoRun.PairIndex.offset x) x.Rt2
      ((IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid StpOffset.form StpOffset.data rfl)
      (IsaWitness.Release.TwoRun.PairIndex.offsetShape x h.2) (by change -1 < StpOffset.form.seeIndex; decide) rfl
      (by intro e; cases e)
      (by simp [IsaWitness.Release.TwoRun.PairIndex.len,IsaWitness.Release.TwoRun.PairIndex.offset,StpOffset.dsz,h.1] <;> decide)
  else store x

def storePost (x : StpPost.Fields) : Rule (Op.stpPost x).encode :=
  if h : x.sf = 1#1 ∧ StpPost.ovST x = false ∧ x.Rn.toNat ≠ 31 then
    indexedPair (IsaWitness.Release.TwoRun.PairIndex.post x) x.Rt2
      ((IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid StpPost.form StpPost.data rfl)
      (IsaWitness.Release.TwoRun.PairIndex.postShape x h.2.1) (by change -1 < StpPost.form.seeIndex; decide) rfl
      (fun _ => h.2.2)
      (by simp [IsaWitness.Release.TwoRun.PairIndex.len,IsaWitness.Release.TwoRun.PairIndex.post,StpPost.dsz,h.1] <;> decide)
  else reject _

def ldur (x : Ldur.Fields) : Rule (Op.ldur x).encode :=
    indexedRead (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldur x)
      ((IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid Ldur.form Ldur.data rfl)
      (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldurShape x) (by change -1 < Ldur.form.seeIndex; decide) rfl
      (by intro e; cases e) (Or.inr (by
        let w := IsaWitness.Forms.Impl.LdstKit.dbytes (Ldur.dsz x)
        change w = 4 ∨ w = 8
        unfold w Ldur.dsz
        split <;> decide))

def ldrU (x : LdrImmU.Fields) : Rule (Op.ldrU x).encode :=
    indexedRead (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldr x)
      ((IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid LdrImmU.form LdrImmU.data rfl)
      (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrShape x) (by change -1 < LdrImmU.form.seeIndex; decide) rfl
      (by intro e; cases e) (Or.inr (by
        let w := IsaWitness.Forms.Impl.LdstKit.dbytes (LdrImmU.dsz x)
        change w = 4 ∨ w = 8
        unfold w LdrImmU.dsz
        split <;> decide))

def strU (x : StrImmU.Fields) : Rule (Op.strU x).encode :=
    indexedWrite (IsaWitness.Release.TwoRun.ScalarIndex.Write.str x)
      ((IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid StrImmU.form StrImmU.data rfl)
      (IsaWitness.Release.TwoRun.ScalarIndex.Write.strShape x) (by change -1 < StrImmU.form.seeIndex; decide) rfl
      (by intro e; cases e) (Or.inr (by
        let w := IsaWitness.Forms.Impl.LdstKit.dbytes (StrImmU.dsz x)
        change w = 4 ∨ w = 8
        unfold w StrImmU.dsz
        split <;> decide))

def ldrPost (x : LdrImmPost.Fields) : Rule (Op.ldrPost x).encode :=
  if h : LdrImmPost.overlap x = false ∧ x.Rn.toNat ≠ 31 then
    indexedRead (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrPost x)
      ((IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid LdrImmPost.form LdrImmPost.data rfl)
      (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrPostShape x h.1) (by change -1 < LdrImmPost.form.seeIndex; decide) rfl
      (fun _ => h.2) (Or.inr (by
        let w := IsaWitness.Forms.Impl.LdstKit.dbytes (LdrImmPost.dsz x)
        change w = 4 ∨ w = 8
        unfold w LdrImmPost.dsz
        split <;> decide))
  else reject _

def strPost (x : StrImmPost.Fields) : Rule (Op.strPost x).encode :=
  if h : StrImmPost.overlap x = false ∧ x.Rn.toNat ≠ 31 then
    indexedWrite (IsaWitness.Release.TwoRun.ScalarIndex.Write.strPost x)
      ((IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid StrImmPost.form StrImmPost.data rfl)
      (IsaWitness.Release.TwoRun.ScalarIndex.Write.strPostShape x h.1) (by change -1 < StrImmPost.form.seeIndex; decide) rfl
      (fun _ => h.2) (Or.inr (by
        let w := IsaWitness.Forms.Impl.LdstKit.dbytes (StrImmPost.dsz x)
        change w = 4 ∨ w = 8
        unfold w StrImmPost.dsz
        split <;> decide))
  else reject _

def ldrbU (x : LdrbImmU.Fields) : Rule (Op.ldrbU x).encode :=
    indexedRead (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrbU x)
      ((IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid LdrbImmU.form LdrbImmU.data rfl)
      (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrbUShape x) (by change -1 < LdrbImmU.form.seeIndex; decide) rfl
      (by intro e; cases e) (Or.inl (by change IsaWitness.Forms.Impl.LdstKit.dbytes 8 = 1; decide))

def ldrbPost (x : LdrbImmPost.Fields) : Rule (Op.ldrbPost x).encode :=
  if h : LdrbImmPost.overlap x = false ∧ x.Rn.toNat ≠ 31 then
    indexedRead (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrb x)
      ((IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid LdrbImmPost.form LdrbImmPost.data rfl)
      (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrbShape x h.1) (by change -1 < LdrbImmPost.form.seeIndex; decide) rfl
      (fun _ => h.2) (Or.inl (by change IsaWitness.Forms.Impl.LdstKit.dbytes 8 = 1; decide))
  else reject _

def strbPost (x : StrbImmPost.Fields) : Rule (Op.strbPost x).encode :=
  if h : StrbImmPost.overlap x = false ∧ x.Rn.toNat ≠ 31 then
    indexedWrite (IsaWitness.Release.TwoRun.ScalarIndex.Write.strb x)
      ((IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid StrbImmPost.form StrbImmPost.data rfl)
      (IsaWitness.Release.TwoRun.ScalarIndex.Write.strbShape x h.1) (by change -1 < StrbImmPost.form.seeIndex; decide) rfl
      (fun _ => h.2) (Or.inl (by change IsaWitness.Forms.Impl.LdstKit.dbytes 8 = 1; decide))
  else reject _
def strbOp (x : StrbImmU.Fields) : IsaWitness.Release.TwoRun.ScalarIndex.Op :=
  ⟨StrbImmU.form,StrbImmU.data,x,[4534,4535,4536],StrbImmU.dsz x,x.Rn,x.Rt,
    StrbImmU.offset x,false,32,4463,4464⟩

theorem strbShape (x : StrbImmU.Fields) :
    IsaWitness.Release.TwoRun.ScalarIndex.Shape (strbOp x) (IsaWitness.Release.TwoRun.ScalarIndex.Write.prog (strbOp x)) := by
  intro c hc
  have hp := IsaWitness.Release.Export.KitLoad.btiCaseProg_cases StrbImmU.execSpec StrbImmU.form.seeIndex
    [4534,4535,4536] Rat x c hc
  rcases hp with hp | hp
  · exact ⟨false,hp⟩
  exact ⟨true,hp⟩

def strbU (x : StrbImmU.Fields) : Rule (Op.strbU x).encode :=
  indexedWrite (strbOp x)
    ((IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid StrbImmU.form StrbImmU.data rfl)
    (strbShape x) (by change -1 < StrbImmU.form.seeIndex; decide) rfl
    (by intro e; cases e) (Or.inl (by change IsaWitness.Forms.Impl.LdstKit.dbytes 8 = 1; decide))
def sub (x : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields) : Rule (Op.subImm x).encode :=
  core _ (fun f => visible f x.Rn || CT0Reg.checkMul f (.subImm x)) (by
    intro _ c f h
    simp only [Bool.or_eq_true] at h
    rcases h with hp | hs
    · exact regDec c (CT0StackReg.subPublic x (visibleBase hp))
    exact regDec c (CT0Reg.checkedMul (fun _ h => h) (.subImm x) hs))

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Decode
end
