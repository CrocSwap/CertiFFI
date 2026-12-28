/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.StpSeparated
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0DecodeScalar

/-! Two-run rules for saving common values into public stack slots. Both runs
must reach the same value, even if a mask forgets the source register. -/
open IsaWitness.Release.TwoRun.ScalarIndex (Op addr n seen word)
open IsaWitness.Release.TwoRun.StoreFrame (WriteFootprint)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0PublicStore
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
open CT0Decode IsaWitness.Forms.TwoRun

/-- Agreement with a shared source value. Register 31 reads as zero. -/
def Saved (rt : BitVec 5) (value : BitVec 64) (s : State) :=
  ∀ h : rt.toNat < 31, s.regs.gpr[rt.toNat] = value

variable {s t : State} {v : BitVec 64} {rt : BitVec 5}

theorem Saved.keep (h : Saved rt v s) (o : ObsKeep s t) : Saved rt v t :=
  fun hi => (o.gpr ⟨_,hi⟩).trans (h hi)

private theorem dataEq (a : Saved rt v s) (b : Saved rt v t) (n : Nat) :
    IsaWitness.Forms.Impl.LdstKit.storeData n rt s.regs =
    IsaWitness.Forms.Impl.LdstKit.storeData n rt t.regs := by
  have eq : s.regs.gpr[rt.toNat]? = t.regs.gpr[rt.toNat]? := by
    by_cases hi : rt.toNat < 31
    · simp [getElem?_pos, hi, a hi, b hi]
    simp [getElem?_neg, hi]
  unfold IsaWitness.Forms.Impl.LdstKit.storeData
  rw [eq]

private theorem scalarEq {x : IsaWitness.Release.TwoRun.ScalarIndex.Op} (a : Saved x.rt v s) (b : Saved x.rt v t) :
    IsaWitness.Release.TwoRun.ScalarIndex.Write.payload x s = IsaWitness.Release.TwoRun.ScalarIndex.Write.payload x t := by
  have preserve (u : State) (h : Saved x.rt v u) : Saved x.rt v (seen x u) := by
    unfold Saved seen
    rw [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs]
    exact h
  unfold IsaWitness.Release.TwoRun.ScalarIndex.Write.payload
  rw [dataEq (preserve s a) (preserve t b) x.dsz]

private theorem framedWith {w : BitVec 32} {D F : State → Prop}
    (fr : Framed w D) (preserve : ∀ s t, F s → ObsKeep s t → F t) :
    Framed w (fun s => D s ∧ F s) := by
  constructor
  · intro s t h o m e wc
    exact ⟨wc,(fr.reg s t ⟨h.1,h.2.1⟩ o m e wc).2,preserve s t h.2.2 o⟩
  · intro s t cfg pa upd h o a b r m wc
    exact ⟨wc,(fr.fetch s t cfg pa upd ⟨h.1,h.2.1⟩ o a b r m wc).2,preserve s t h.2.2 o⟩

def PairExtra (x : StpPre.Fields) (fp lr : BitVec 64) (c : Context) (s : State) :=
  PushFor (fun a => ¬ c.sec a) c x s ∧
    IsaWitness.Release.TwoRun.StpWord.TableFacts (fun a => ¬ c.sec a) (IsaWitness.Release.TwoRun.StpPreWord.addr x s) s ∧
    Saved x.Rt fp s ∧ Saved x.Rt2 lr s

private theorem little (x : StpPre.Fields) {pub allow : Nat → Prop}
    (h : IsaWitness.Release.TwoRun.StpWord.Facts pub (IsaWitness.Release.TwoRun.StpPreWord.addr x s) s allow) :
    IsaWitness.Forms.Impl.LdstKit.bigEnd (IsaWitness.Release.TwoRun.StpPreWord.seen s).regs = false := by
  have st := StpPreWord.starting x h
  have uc := st.scope.1.abortReady.phase.1.user
  have run :=
    IsaWitness.ModelIface.Arch.ArchFacts.LoadStore.Pair.Facts.bigEndian_run (hMF := inferInstance)
      (IsaWitness.Release.TwoRun.StpPreWord.start x s) uc.el0 uc.aarch64 uc.noAArch32Above uc.aa64el0
  have le := st.backed.littleEndian .AccessType_GPR
  simp only [IsaWitness.Std.Translate.runVal, run, Option.some.injEq] at le
  have regs : (IsaWitness.Release.TwoRun.StpPreWord.start x s).regs = (IsaWitness.Release.TwoRun.StpPreWord.seen s).regs :=
    IsaWitness.Release.Export.KitTwoRunStep.skipState_regs _ _
  rw [← regs]
  exact le

private theorem pairEq {x : StpPre.Fields} {fp lr : BitVec 64} {c : Context}
    (hs : PairExtra x fp lr c s) (ht : PairExtra x fp lr c t) :
    IsaWitness.Release.TwoRun.StpPreWord.payload x s = IsaWitness.Release.TwoRun.StpPreWord.payload x t := by
  have be := (little x hs.1.2.2).trans (little x ht.1.2.2).symm
  have a := hs.2.2
  have b := ht.2.2
  have lo := dataEq (s := IsaWitness.Release.TwoRun.StpPreWord.seen s) (t := IsaWitness.Release.TwoRun.StpPreWord.seen t)
    (rt := x.Rt) (v := fp) a.1 b.1 64
  have hi := dataEq (s := IsaWitness.Release.TwoRun.StpPreWord.seen s) (t := IsaWitness.Release.TwoRun.StpPreWord.seen t)
    (rt := x.Rt2) (v := lr) a.2 b.2 64
  unfold IsaWitness.Release.TwoRun.StpPreWord.payload IsaWitness.Release.Export.KitStp.stpData
  rw [be,lo,hi]

private theorem pairFrame (x : StpPre.Fields) (fp lr : BitVec 64) (c : Context) (w : BitVec 32) :
    Framed w (PairExtra x fp lr c) := by
  have fr := pushFrameFor (fun a => ¬ c.sec a) c x w
  constructor
  · intro s t h o m e wc
    have push := (fr.reg s t ⟨h.1,h.2.1⟩ o m e wc).2
    obtain ⟨⟨tab,sub,facts⟩,a,b⟩ := h.2.2
    refine ⟨wc,push,⟨tab,sub,?_⟩,a.keep o,b.keep o⟩
    rw [pushObs x o]
    exact CT0Stp.reg facts o m wc push.1.2.2.2.1
  · intro s t cfg pa upd h o a b r m wc
    have push := (fr.fetch s t cfg pa upd ⟨h.1,h.2.1⟩ o a b r m wc).2
    obtain ⟨⟨tab,sub,facts⟩,first,second⟩ := h.2.2
    refine ⟨wc,push,⟨tab,sub,?_⟩,first.keep o,second.keep o⟩
    rw [pushObs x o]
    exact CT0Stp.fetch facts o a b m h.1 wc push.1.2.2.2.1

def savePair (x : StpPre.Fields)
    (sf : x.sf = 1#1) (good : StpPre.ovST x = false) (sp : x.Rn.toNat = 31)
    (fp lr : BitVec 64) : Rule (Op.stpPre x).encode where
  check := fun _ => true
  view := fun c E s =>
    let va := IsaWitness.Release.TwoRun.StpPreWord.addr x (seeReset s)
    stackOK s.regs.SP_EL0 x.Rn ∧ WriteNormalOK E s va 16 ∧
    isAligned va 16 = true ∧ WriteFootprint (fun a => ¬ c.sec a) (seeReset s) va 16 ∧
    Saved x.Rt fp s ∧ Saved x.Rt2 lr s
  extra := PairExtra x fp lr
  dec := by
    intro _ _ c _ f mono _ _
    apply weaken mono
    refine CT0Stack.preStoreWith (gate := IsaWitness.Release.TwoRun.StpWord.OutsideTables)
      (allow := fun a => ¬ c.sec a) IsaWitness.Release.TwoRun.StpWord.separatedEvents x sf good sp f c.sec c.r0 (PairExtra x fp lr c)
      (fun _ a => a.1.1.2.1) ?_ (fun _ a => a.1.2.2) ?_
    · intro s a
      have al := a.1.2.1 sp
      change (_ && (s.regs.SP_EL0 != Align_bits s.regs.SP_EL0 16)) = false
      simp only [al,Bool.and_false]
    intro s t h
    obtain ⟨tab,sub,facts⟩ := h.2.1.2.2.2.1
    have start := StpPreWord.starting x facts
    exact ⟨⟨tab,sub,start.scope.1.tables,start.dest.privatePlan start.normal⟩,
      .inr (pairEq h.2.1.2.2 h.2.2.2.2)⟩
  frame := by
    intro c
    exact pairFrame x fp lr c _
  auth := by
    intro c f E s pc cur p v
    obtain ⟨st,wr,al,dst,first,second⟩ := v
    obtain ⟨⟨wc,wb,ex⟩,fr⟩ := coreAuth (c := c) f cur p
    obtain ⟨_,_,_,b⟩ := cur.ready.start
    have al8 : isAligned (IsaWitness.Release.TwoRun.StpPreWord.addr x (seeReset s)) 8 = true := by
      simp [isAligned] at al ⊢
      omega
    have facts : IsaWitness.Release.TwoRun.StpWord.Facts (fun a => ¬ c.sec a) (IsaWitness.Release.TwoRun.StpPreWord.addr x (seeReset s))
        (seeReset s) (fun a => ¬ c.sec a) :=
      ⟨IsaWitness.Release.Export.TwoRunLdpScope.ldpScope_of_ready fr b.H p.enc _ (beq_iff_eq.mp al8) wr.access.low,
        b.H.hdataBacked,dst,wr.access.low,wr.normal,al8⟩
    exact ⟨⟨wc,wb,⟨ex,st,facts⟩,facts.tables wr.access.alias,first,second⟩,fr⟩

local notation "I₀" => (IsaWitness.Forms.Export.instance
  (Q := @CensusEncQV2) (V := IsaWitness.Release.Export.FormInventory.quiet))

def ScalarExtra (x : IsaWitness.Release.TwoRun.ScalarIndex.Op) (v : BitVec 64) (c : Context) (s : State) :=
  WriteFor (fun a => ¬ c.sec a) (fun _ => True) c x (n x) (n x) s ∧ Saved x.rt v s

def saveScalar (y : StrImmU.Fields) (v : BitVec 64) : Rule (Op.strU y).encode :=
  let x := IsaWitness.Release.TwoRun.ScalarIndex.Write.str y
  { check := fun f => visible f x.rn
    view := fun c E s =>
      let va := addr x (seeReset s)
      stackOK s.regs.SP_EL0 x.rn ∧ WriteNormalOK E s va (n x) ∧ isAligned va (n x) = true ∧
      WriteFootprint (fun a => ¬ c.sec a) (seeReset s) va (n x) ∧ Saved x.rt v s
    extra := ScalarExtra x v
    dec := by
      intro _ e c _ f mono _ vis
      apply weaken mono
      refine CT0Indexed.pairedWriteWith e.write x
        ((IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid StrImmU.form StrImmU.data rfl)
        (IsaWitness.Release.TwoRun.ScalarIndex.Write.strShape y) (by intro h; cases h) (by change -1 < StrImmU.form.seeIndex; decide)
        rfl f c.sec c.r0 (ScalarExtra x v c) (fun _ h => h.1.1.2.1)
        (fun s h => stack x s h.1.2.1) (fun _ h => h.1.2.2.2) ?_
        (fun _ _ h => addrEq x vis h.1.regs)
      intro s t h
      exact .inr (scalarEq (x := x) (v := v) h.2.1.2.2.2 h.2.2.2.2.2)
    frame := by
      intro c
      apply framedWith (writeFrameFor (fun a => ¬ c.sec a) (fun _ => True) c x (n x) (n x) _)
      exact fun _ _ h o => h.keep o
    auth := by
      intro c f E s pc cur p a
      obtain ⟨sp,wr,al,dst,eq⟩ := a
      obtain ⟨⟨wc,wb,ex⟩,fr⟩ := coreAuth (c := c) f cur p
      obtain ⟨_,_,_,b⟩ := cur.ready.start
      have size : n x = 4 ∨ n x = 8 := by
        change IsaWitness.Forms.Impl.LdstKit.dbytes (StrImmU.dsz y) = 4 ∨
          IsaWitness.Forms.Impl.LdstKit.dbytes (StrImmU.dsz y) = 8
        unfold StrImmU.dsz
        split <;> decide
      exact ⟨⟨wc,wb,⟨ex,sp,trivial,IsaWitness.Release.Export.TwoRunLdpScope.ldpScope_of_ready fr b.H p.enc 0
        (by decide) (by decide),b.H.hdataBacked,dst,wr.access.low,wr.normal,by omega,al⟩,eq⟩,fr⟩ }

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0PublicStore
end
