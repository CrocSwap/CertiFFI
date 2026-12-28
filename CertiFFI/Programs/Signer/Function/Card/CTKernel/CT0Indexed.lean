/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.PairIndex
public import CertiFFI.Card.Rules.Release.TwoRun.ScalarIndexFacts
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Load
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Scalar
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Caller

/-! Two-run scalar decoding, including public address writeback. -/
open IsaWitness.Release.Export.KitTwoRunStep (skipState_choiceOcc_congr skipState_choiceState skipState_mem)
open IsaWitness.Release.TwoRun.LdpReadFacts (bigEndPre_of_userCtx)
open IsaWitness.Release.TwoRun.ScalarIndex (Op Shape addr base n seen start start_regs word)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Indexed
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Mem.Store
open IsaWitness.Release.TwoRun IsaWitness.ModelIface.Step.TwoRun
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmFrame
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.LdpReadFactsAgree
open ScalarIndex LdpReadFacts CT0ScIsZero
set_option autoImplicit false
set_option maxHeartbeats 1600000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

variable {len : Nat} {s t : State} {w : BitVec 32} {pub : Nat → Prop} {va : BitVec 64}

open IsaWitness.Forms.TwoRun
open IsaWitness.Release.Export.KitStore IsaWitness.Release.Export.KitStoreExact KitTwoRunStep CT0KernelEnv
open Sail.ConcurrencyInterfaceV1 IsaWitness.Std.Leak

theorem agreeSee (n : Int) {s t : State} {pub : List Loc} (h : Agree pub s.regs t.regs) :
    Agree pub (Register.SEE.set n s.regs) (Register.SEE.set n t.regs) := by
  intro l hl
  have e := h l hl
  change l.copy { s.regs with bank_Int := s.regs.bank_Int.set .SEE n }
    { t.regs with bank_Int := t.regs.bank_Int.set .SEE n } =
    { t.regs with bank_Int := t.regs.bank_Int.set .SEE n }
  have r := congrArg (fun q : Regs => {q with bank_Int := q.bank_Int.set .SEE n}) e
  cases l with
  | bInt k =>
    have eq := congrArg (fun q : Regs => q.bank_Int k) e
    simp only [Loc.copy, Sail.ConcurrencyInterfaceV1.RegMap.set, ↓reduceIte] at eq
    simp only [Loc.copy]
    congr 1
    funext i
    simp only [Sail.ConcurrencyInterfaceV1.RegMap.set]
    by_cases hi : i = k
    · subst i
      split <;> simp_all
    simp [hi]
  | field f => cases f <;> simpa [Loc.copy] using r
  | _ => simpa [Loc.copy] using r

theorem agreeSeen (x : Op) {pub : List Loc} (h : Agree pub s.regs t.regs) :
    Agree pub (seen x s).regs (seen x t).regs := by
  unfold seen
  rw [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs,IsaWitness.Release.Export.KitTwoRunStep.skipState_regs]
  exact agreeSee x.form.seeIndex h

theorem walkStart (x : Op) (h : WalkCongr.WalkRegsEqHDE s.regs t.regs) :
    WalkCongr.WalkRegsEqHDE (start x s).regs (start x t).regs := by
  rw [start_regs,start_regs]
  obtain ⟨a,b,c⟩ := h
  refine ⟨⟨a.pstate,a.feat,a.variant,a.tstate,a.b64,a.b128,a.b32,a.b2,?_,a.bBool,
    a.bVecBool32,a.bOptIrq,a.bSignal⟩,b,c⟩
  intro k hk
  change (s.regs.bank_Int.set .SEE x.form.seeIndex) k = (t.regs.bank_Int.set .SEE x.form.seeIndex) k
  simp only [RegMap.set]
  split
  · rfl
  exact a.bInt k hk


open IsaWitness.Forms.Impl.Forms.AddSubShift (writeX64)
open CT0Load (sysNs secretAgree)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore

def wb (x : Op) (s : State) (r : Regs) :=
  if x.post then writeX64 x.rn (base x s + x.offset) r else r

theorem wbEq (x : Op) (noSP : x.post = true → x.rn.toNat ≠ 31) (r : Regs)
    (off : Register.SPESampleInFlight.get r = false) :
    (if x.post then IsaWitness.Release.Export.KitStorePost.baseRegs x.rn (base x s + x.offset) r
      else IsaWitness.Release.Export.KitStore.storeRegs r) = wb x s r := by
  unfold wb IsaWitness.Release.Export.KitStorePost.baseRegs IsaWitness.Release.Export.KitStore.storeRegs
  split
  · rename_i h
    simp only [noSP h,ite_false]
    have e : Register.SPESampleInFlight.get (writeX64 x.rn (base x s + x.offset) r) = false := by
      unfold writeX64
      split <;> exact off
    rw [e]; rfl
  rw [off]; rfl

theorem wbAgree {f : Nat → Bool} {r q : Regs} (x : Op)
    (same : addr x s = addr x t) (h : Agree (kernelPub f) r q) :
    Agree (kernelPub f) (wb x s r) (wb x t q) := by
  unfold wb
  split
  · rename_i e
    simp only [addr,e,ite_true] at same
    rw [same]
    exact CT0StackReg.writeXAgree _ _ h
  exact h

theorem wbInv {r0 : Regs} {u : State} (x : Op) (s : State) (l : LoadInv r0 u) :
    LoadInv r0 {u with regs := wb x s u.regs} := by
  unfold wb
  split
  · exact loadInv_write x.rn _ u l
  exact l

theorem readEq (x : Op) (noSP : x.post = true → x.rn.toNat ≠ 31)
    (v : BitVec (n x * 8)) (u : State)
    (h : Debug.Off s) (e : u.regs = (seen x s).regs) :
    (IsaWitness.Release.TwoRun.ScalarIndex.Read.finish x s v u).regs =
      wb x s (writeX64 x.rt (IsaWitness.Release.TwoRun.ScalarIndex.Read.val x v) (seen x s).regs) := by
  have off : Register.SPESampleInFlight.get (seen x s).regs = false := by
    unfold seen; rw [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs]; exact h.speIdle
  have off' : Register.SPESampleInFlight.get
      (writeX64 x.rt (IsaWitness.Release.TwoRun.ScalarIndex.Read.val x v) (seen x s).regs) = false := by
    unfold writeX64
    split <;> exact off
  simp only [IsaWitness.Release.TwoRun.ScalarIndex.Read.finish,e]
  exact wbEq x noSP _ off'

theorem writeEq (x : Op) (noSP : x.post = true → x.rn.toNat ≠ 31) (h : Debug.Off s) :
    IsaWitness.Release.TwoRun.ScalarIndex.Write.postRegs x s = wb x s (seen x s).regs :=
  wbEq x noSP (seen x s).regs (by unfold seen; rw [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs]; exact h.speIdle)

theorem pairedRead (events : IsaWitness.Release.TwoRun.ScalarLoad.ReadEvents) (x : Op)
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid x.data Q V) (shape : Shape x (IsaWitness.Release.TwoRun.ScalarIndex.Read.prog x))
    (noSP : x.post = true → x.rn.toNat ≠ 31) (lt : -1 < x.form.seeIndex) (floor : x.form.seeFloor = none)
    (f g : Nat → Bool) (mono : ∀ i, f i = true → g i = true) (secret : g x.rt.toNat = true)
    (sec : Nat → Prop) (r0 : Regs) (X : State → Prop)
    (a : ∀ s, X s → AluExtra s)
    (sp : ∀ s, X s → x.rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (seen x s).regs = false)
    (facts : ∀ s, X s → IsaWitness.Release.TwoRun.ScalarIndex.Read.Facts (fun p => ¬ sec p) (addr x s) (n x) s)
    (same : ∀ s t, SLow (kernelDLab f sec (word x) r0 X) s t → addr x s = addr x t) :
    let D := kernelDLab f sec (word x) r0 X
    SPairM eraseValue D D (kernelELab g sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (word x)) ∧
      ∀ s, D.sinv s → ∃ u, (__DecodeExecute (real := Rat) .__A64 (word x) :
        SailM Unit) s = .ok () u := by
  intro D
  letI := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch.Kit_LoadStore_Reads
  refine Read.decode (L := kernelLab f sec) (I := D.sinv) (J := fun s => EndCore s ∧ True)
    events (kernelPub g) hv shape ?_ ?_ ?_ ?_ (fun _ _ => trivial) ?_
  · intro s hs
    have u := hs.1.user
    obtain ⟨_,see,impl,census⟩ := a _ hs.2.2
    exact CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex.Read.Facts.ready (facts s hs.2.2)
      ⟨⟨u.el0,u.aarch64,u.aa64el0,see ▸ lt,(fun k hk => by simp [floor] at hk),
        u.noAArch32Above,impl,u.securityEncoding,census⟩,
        hs.1.off,by unfold seen btiFault; rw [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs]; exact btiFault_of_btype hs.1.btype _ rfl,
        sp s hs.2.2⟩
  · intro s hs
    exact CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex.Read.Facts.starting x (facts s hs.2.2) |>.scope.1
  · intro s t h
    have ag := agreeSeen x (s := s) (t := t) h.1.regs
    refine ⟨⟨ag,by unfold seen; rw [skipState_choiceState,skipState_choiceState]; exact h.1.choice,
      skipState_choiceOcc_congr x.ks h.1.occ,
      by unfold seen; rw [skipState_mem,skipState_mem]; exact h.1.mem,trivial,trivial⟩,
      fun l hl => ag l (kernelPub_of_cyclePubE f (sysNs l hl).1 (sysNs l hl).2),
      walkStart x (kernelD_walk (secGpr := f) (sec := sec) (r0 := r0) (w := word x)
        (DExtra := X) h),same s t h⟩
  · intro s t h a b u v eu ev
    rw [readEq x noSP a u h.2.1.1.off eu,readEq x noSP b v h.2.2.1.off ev]
    apply wbAgree x (same s t h)
    exact secretAgree (agreeSeen x (s := s) (t := t)
      (fun l hl => h.1.regs l (kernelPub_mono mono l hl))) _ secret _ _
  · intro s h b u eq
    refine ⟨trivial,?_,trivial⟩
    have l := load_of_core h.1 h.2.1 (a s h.2.2)
    have hs := (loadInv_core r0).2.2.2.2 x.form.seeIndex s l
    have a1 := loadInv_write x.rt (IsaWitness.Release.TwoRun.ScalarIndex.Read.val x b) _ hs
    have pe := readEq x noSP b u h.1.off eq
    unfold seen at pe; rw [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs] at pe
    exact end_of_load_regs (wbInv x s a1) pe

theorem pairedWriteWith {allow : Nat → Prop} (events : IsaWitness.Release.TwoRun.ScalarStore.WriteEvents) (x : Op)
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid x.data Q V) (shape : Shape x (IsaWitness.Release.TwoRun.ScalarIndex.Write.prog x))
    (noSP : x.post = true → x.rn.toNat ≠ 31) (lt : -1 < x.form.seeIndex) (floor : x.form.seeFloor = none)
    (f : Nat → Bool)
    (sec : Nat → Prop) (r0 : Regs) (X : State → Prop)
    (a : ∀ s, X s → AluExtra s)
    (sp : ∀ s, X s → x.rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (seen x s).regs = false)
    (facts : ∀ s, X s → IsaWitness.Release.TwoRun.ScalarStore.Facts (fun p => ¬ sec p) (addr x s) (n x) s (n x) allow)
    (safe : ∀ s t, SLow (kernelDLab f sec (word x) r0 X) s t →
      IsaWitness.Release.TwoRun.StoreFrame.Private (fun p => ¬ sec p) (start x s) (addr x s) (n x) ∨
        IsaWitness.Release.TwoRun.ScalarIndex.Write.payload x s = IsaWitness.Release.TwoRun.ScalarIndex.Write.payload x t)
    (same : ∀ s t, SLow (kernelDLab f sec (word x) r0 X) s t → addr x s = addr x t) :
    let D := kernelDLab f sec (word x) r0 X
    SPairM eraseValue D D (kernelELab f sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (word x)) ∧
      ∀ s, D.sinv s → ∃ u, (__DecodeExecute (real := Rat) .__A64 (word x) :
        SailM Unit) s = .ok () u := by
  intro D
  letI := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch.Kit_LoadStore_Reads
  refine IsaWitness.Release.TwoRun.ScalarIndex.Write.decode (L := kernelLab f sec) (I := D.sinv) (J := fun s => EndCore s ∧ True)
    events hv shape ?_ ?_ ?_ ?_ ?_ (fun _ _ => trivial) ?_
  · intro s hs
    have u := hs.1.user
    obtain ⟨_,see,impl,census⟩ := a _ hs.2.2
    exact Write.ready (facts s hs.2.2)
      ⟨⟨u.el0,u.aarch64,u.aa64el0,see ▸ lt,(fun k hk => by simp [floor] at hk),
        u.noAArch32Above,impl,u.securityEncoding,census⟩,
        hs.1.off,by unfold seen btiFault; rw [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs]; exact btiFault_of_btype hs.1.btype _ rfl,
        sp s hs.2.2⟩
  · intro s hs
    exact Write.starting x (facts s hs.2.2) |>.scope.1
  · exact safe
  · intro s t h
    have ag := agreeSeen x (s := s) (t := t) h.1.regs
    refine ⟨⟨ag,by unfold seen; rw [skipState_choiceState,skipState_choiceState]; exact h.1.choice,
      skipState_choiceOcc_congr x.ks h.1.occ,
      by unfold seen; rw [skipState_mem,skipState_mem]; exact h.1.mem,trivial,trivial⟩,
      fun l hl => ag l (kernelPub_of_cyclePubE f (sysNs l hl).1 (sysNs l hl).2),
      walkStart x (kernelD_walk (secGpr := f) (sec := sec) (r0 := r0) (w := word x)
        (DExtra := X) h),same s t h⟩
  · intro s t h
    rw [writeEq x noSP h.2.1.1.off,writeEq x noSP h.2.2.1.off]
    exact wbAgree x (same s t h) (agreeSeen x h.1.regs)
  · intro s u h eq
    rw [writeEq x noSP h.1.off] at eq
    have l := load_of_core h.1 h.2.1 (a s h.2.2)
    have hs := (loadInv_core r0).2.2.2.2 x.form.seeIndex s l
    unfold seen at eq; rw [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs] at eq
    exact ⟨end_of_load_regs (wbInv x s hs) eq,trivial⟩


theorem pairedWrite (events : IsaWitness.Release.TwoRun.ScalarStore.WriteEvents) (x : Op)
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid x.data Q V) (shape : Shape x (IsaWitness.Release.TwoRun.ScalarIndex.Write.prog x))
    (noSP : x.post = true → x.rn.toNat ≠ 31) (lt : -1 < x.form.seeIndex) (floor : x.form.seeFloor = none)
    (f : Nat → Bool)
    (sec : Nat → Prop) (r0 : Regs) (X : State → Prop)
    (a : ∀ s, X s → AluExtra s)
    (sp : ∀ s, X s → x.rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (seen x s).regs = false)
    (facts : ∀ s, X s → IsaWitness.Release.TwoRun.ScalarStore.Facts (fun p => ¬ sec p) (addr x s) (n x) s)
    (same : ∀ s t, SLow (kernelDLab f sec (word x) r0 X) s t → addr x s = addr x t) :
    let D := kernelDLab f sec (word x) r0 X
    SPairM eraseValue D D (kernelELab f sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (word x)) ∧
      ∀ s, D.sinv s → ∃ u, (__DecodeExecute (real := Rat) .__A64 (word x) :
        SailM Unit) s = .ok () u := by
  refine pairedWriteWith events x hv shape noSP lt floor f sec r0 X a sp facts ?_ same
  intro s t h
  have ready := Write.starting x (facts s h.2.1.2.2)
  exact .inl (ready.dest.privatePlan ready.normal)

theorem writePairEq (x : Op) (noSP : x.post = true → x.rn.toNat ≠ 31) (h : Debug.Off s) :
    IsaWitness.Release.TwoRun.PairIndex.postRegs x s = wb x s (seen x s).regs := by
  have e := wbEq (s := s) x noSP (seen x s).regs
    (by unfold seen; rw [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs]; exact h.speIdle)
  rw [← e]
  unfold IsaWitness.Release.TwoRun.PairIndex.postRegs IsaWitness.Release.Export.KitStp.stpRegs
  cases hw : x.post <;> rfl

theorem pairedStore (x : Op) (rt2 : BitVec 5)
    (events : IsaWitness.Release.TwoRun.StpWord.EventsAt (IsaWitness.Release.TwoRun.PairIndex.len x)) (size : IsaWitness.Release.TwoRun.PairIndex.len x = 8 ∨ IsaWitness.Release.TwoRun.PairIndex.len x = 16)
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid x.data Q V) (shape : Shape x (IsaWitness.Release.TwoRun.PairIndex.prog x rt2))
    (noSP : x.post = true → x.rn.toNat ≠ 31) (lt : -1 < x.form.seeIndex) (floor : x.form.seeFloor = none)
    (f : Nat → Bool)
    (sec : Nat → Prop) (r0 : Regs) (X : State → Prop)
    (a : ∀ s, X s → AluExtra s)
    (sp : ∀ s, X s → x.rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (seen x s).regs = false)
    (facts : ∀ s, X s → IsaWitness.Release.TwoRun.ScalarStore.Facts (fun p => ¬ sec p) (addr x s) (IsaWitness.Release.TwoRun.PairIndex.len x) s (IsaWitness.Release.TwoRun.PairIndex.len x / 2))
    (allow : ∀ s, X s → IsaWitness.Release.TwoRun.PairIndex.Permission (IsaWitness.Release.TwoRun.PairIndex.len x) (addr x s))
    (same : ∀ s t, SLow (kernelDLab f sec (word x) r0 X) s t → addr x s = addr x t) :
    let D := kernelDLab f sec (word x) r0 X
    SPairM eraseValue D D (kernelELab f sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (word x)) ∧
      ∀ s, D.sinv s → ∃ u, (__DecodeExecute (real := Rat) .__A64 (word x) :
        SailM Unit) s = .ok () u := by
  intro D
  letI := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch.Kit_LoadStore_Reads
  refine IsaWitness.Release.TwoRun.PairIndex.decode (L := kernelLab f sec) (I := D.sinv) (J := fun s => EndCore s ∧ True)
    events hv shape ?_ (fun s h => allow s h.2.2) ?_ ?_ ?_ ?_ (fun _ _ => trivial) ?_
  · intro s hs
    have u := hs.1.user
    obtain ⟨_,see,impl,census⟩ := a _ hs.2.2
    exact PairIndex.ready size (facts s hs.2.2)
      ⟨⟨u.el0,u.aarch64,u.aa64el0,see ▸ lt,(fun k hk => by simp [floor] at hk),
        u.noAArch32Above,impl,u.securityEncoding,census⟩,
        hs.1.off,by unfold seen btiFault; rw [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs]; exact btiFault_of_btype hs.1.btype _ rfl,
        sp s hs.2.2⟩
  · intro s hs
    exact PairIndex.starting x (facts s hs.2.2) |>.scope.1
  · intro s hs
    have h := PairIndex.starting x (facts s hs.2.2)
    exact h.dest.privatePlan h.normal
  · intro s t h
    have ag := agreeSeen x (s := s) (t := t) h.1.regs
    refine ⟨⟨ag,by unfold seen; rw [skipState_choiceState,skipState_choiceState]; exact h.1.choice,
      skipState_choiceOcc_congr x.ks h.1.occ,
      by unfold seen; rw [skipState_mem,skipState_mem]; exact h.1.mem,trivial,trivial⟩,
      fun l hl => ag l (kernelPub_of_cyclePubE f (sysNs l hl).1 (sysNs l hl).2),
      ?_,same s t h⟩
    rw [IsaWitness.Release.TwoRun.PairIndex.startRegs,IsaWitness.Release.TwoRun.PairIndex.startRegs,← start_regs x s,← start_regs x t]
    exact walkStart x (kernelD_walk (secGpr := f) (sec := sec) (r0 := r0) (w := word x)
        (DExtra := X) h)
  · intro s t h
    rw [writePairEq x noSP h.2.1.1.off,writePairEq x noSP h.2.2.1.off]
    exact wbAgree x (same s t h) (agreeSeen x h.1.regs)
  · intro s u h eq
    rw [writePairEq x noSP h.1.off] at eq
    have l := load_of_core h.1 h.2.1 (a s h.2.2)
    have hs := (loadInv_core r0).2.2.2.2 x.form.seeIndex s l
    unfold seen at eq; rw [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs] at eq
    exact ⟨end_of_load_regs (wbInv x s hs) eq,trivial⟩


private theorem free : ∀ l ∈ IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs, BookFree l = true := by decide +kernel

open IsaWitness.Release.TwoRun.LdpScope

theorem update {c : Cfg} {pa : Nat} {upd : Option LeafUpdate}
    (h : IsaWitness.Release.TwoRun.ScalarIndex.Read.Facts pub va len s) (hc : cfgAt s s.regs._PC = some c)
    (ok : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd))
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s) :
    IsaWitness.Release.TwoRun.ScalarIndex.Read.Facts pub va len { s with mem := applyUpdate c.ee s.mem upd } := by
  obtain ⟨alt,mem,eq⟩ : ∃ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      alt.update = upd := by
    unfold okResult at ok
    split at ok
    · rename_i e
      injection ok with ok
      injection ok with _ hu
      exact ⟨_,by rw [e]; exact List.mem_singleton_self _,hu⟩
    cases ok
  subst upd
  have view := ViewKeep.viewKeep_leafUpdate hc mem sep
  exact ⟨ldpScope_applyUpdate hc rfl mem h.scope,
    IsaWitness.Release.TwoRun.DataBackedFrame.dataMemoryBacked_leafUpdate hc mem
      (IsaWitness.Release.TwoRun.LdpReadFacts.bigEndPre_of_userCtx h.scope.1.abortReady.phase.1.user) h.backed,
    h.low,by rw [view.readByte]; exact h.byte,h.size,CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex.Read.Mode.move h.mode view,view.sep h.sep⟩

theorem move (hag : Agree IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs s.regs t.regs)
    (hm : t.mem = s.mem) (hv : ViewKeep.ViewKeep s t)
    (wc : WordCore w t) (enc : t.regs.«__ThisInstrEnc» ≠ .__T16)
    (h : IsaWitness.Release.TwoRun.ScalarIndex.Read.Facts pub va len s) : IsaWitness.Release.TwoRun.ScalarIndex.Read.Facts pub va len t := by
  have step : StepReady t := ⟨wc.off,wc.user,⟨wc.emu,wc.edesr⟩,wc.btt⟩
  have hle := IsaWitness.Release.Export.S3RebuildMem.littleEndian_of_agree hag
    (bigEndPre_of_userCtx h.scope.1.abortReady.phase.1.user) (bigEndPre_of_userCtx wc.user)
    h.backed.littleEndian
  exact ⟨ldpScope_of_agree hag hm hv step wc.ns enc
    (IsaWitness.Std.Leak.FetchND.V3.hde_of_off wc.off) h.scope,
    IsaWitness.Release.TwoRun.DataBackedFrame.dataMemoryBacked_of_cfg_mem hv.cfg hm hle h.backed,
    h.low,by rw [hv.readByte]; exact h.byte,h.size,CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex.Read.Mode.move h.mode hv,hv.sep h.sep⟩

theorem reg (h : IsaWitness.Release.TwoRun.ScalarIndex.Read.Facts pub va len s) (hk : ObsKeep s t) (hm : t.mem = s.mem)
    (wc : WordCore w t) (enc : t.regs.«__ThisInstrEnc» ≠ .__T16) :
    IsaWitness.Release.TwoRun.ScalarIndex.Read.Facts pub va len t :=
  move (fun l hl => hk.out l (free l hl)) hm hk.view wc enc h

theorem fetch {c : Cfg} {pa : Nat} {upd : Option LeafUpdate}
    (h : IsaWitness.Release.TwoRun.ScalarIndex.Read.Facts pub va len s) (hk : ObsKeep s t)
    (hc : cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c)
    (ok : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,upd))
    (hm : t.mem = applyUpdate c.ee s.mem upd)
    (old : WordCore w s) (wc : WordCore w t) (enc : t.regs.«__ThisInstrEnc» ≠ .__T16) :
    IsaWitness.Release.TwoRun.ScalarIndex.Read.Facts pub va len t := by
  rw [LineCert.FetchReadyOfReady.cfgAt_fetchInstrRegs_none] at hc
  let u := {s with mem := applyUpdate c.ee s.mem upd}
  have eq : t.mem = u.mem := hm
  exact move (s := u) (fun l hl => hk.out l (free l hl)) eq
    (ViewKeep.viewKeep_of_cfg_mem (fun y => (hk.view.cfg y).trans
      (cfgAt_with_mem s _ y).symm) eq) wc enc (update h hc ok old.sep)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Indexed
end
