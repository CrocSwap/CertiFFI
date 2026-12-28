/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Stack
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Load
public import CertiFFI.Card.Rules.Release.TwoRun.LdpExactFacts
public import CertiFFI.Card.Rules.Release.TwoRun.StpPreFacts

/-! Register frames for paired reads and stack writeback. -/
open IsaWitness.Release.Export.KitTwoRunStep (skipState_mem)
open IsaWitness.Release.TwoRun.LdpExact (FactsAtN Op addr finish len seen start word)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Pop
open CT0Stack
open CT0ScIsZero
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormInventory (fullInventory)
open IsaWitness.Forms.Impl
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.KitTwoRunStep
open CertiFFI.Card.Rules.Release.TwoRun (CT0ClaimV)
open CertiFFI.Card.Walk.CT1Lift (CT1KernelCert)
open CertiFFI.Card.Walk.CT0Step (CT0FnCert)
open CertiFFI.Card.Walk
open KitL1
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6 (WordCore EndCore ObsKeep)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6 (pubBound)
open CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0KernelEnv
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 40000

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen


open IsaWitness.Forms.TwoRun IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.Release.TwoRun.LdpScope
open CertiFFI.Card.Rules.Release.TwoRun LdpExact
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk

def Inv (pub : Nat → Prop) (r0 : Regs) (s : State) : Prop :=
  LoadInv r0 s ∧ (∃ va, LdpScope pub va s) ∧
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s

theorem same {pub : Nat → Prop} {r0 : Regs} {s t : State} (hr : t.regs = s.regs)
    (hm : t.mem = s.mem) (h : Inv pub r0 s) : Inv pub r0 t := by
  obtain ⟨a,⟨va,v⟩,d⟩ := h
  exact ⟨(loadInv_core r0).2.2.2.1 s t hr (CT0AluCard.viewKeep_sameRegs hr hm) a,
    ⟨va,ldpScope_regs_mem hr hm v⟩,(ViewKeep.viewKeep_sameRegs hr hm).sep d⟩

theorem closed (pub : Nat → Prop) (r0 : Regs) :
    LdpWord.LdpStepInv pub r0 (Inv pub r0) := by
  have j := loadInv_core r0
  refine ⟨?_,?_,fun _ h => h.1.ready.off.speIdle,fun _ h => h.1.ready.off,
    fun s h => walkNonPubEq_iff.mp (j.2.2.1 s h.1),
    fun _ _ hr hm => same hr hm,?_,fun s _ h => same (s := s) rfl rfl h,?_⟩
  · rintro _ ⟨_,⟨_,v⟩,_⟩
    exact v.1
  · rintro _ ⟨_,⟨_,v⟩,_⟩
    exact v.2.1
  · rintro s _ _ _ _ ⟨l,⟨va,v⟩,d⟩ hc hw halt
    have z := ViewKeep.viewKeep_leafUpdate hc halt d
    exact ⟨j.2.2.2.1 s _ rfl (CT0AluCard.ViewKeep.ofInt z) l,
      ⟨va,ldpScope_applyUpdate hc hw halt v⟩,z.sep d⟩
  · rintro s ⟨l,⟨va,v⟩,d⟩
    exact ⟨j.2.2.2.2 _ s l,⟨va,ldpScope_see _ v⟩,(ViewKeep.viewKeep_seeSet s _).sep d⟩

def write (x : Op) (v : BitVec (IsaWitness.Release.TwoRun.LdpExact.len x * 8)) (r : Regs) :=
  let h := IsaWitness.Forms.Impl.LdstKit.halves x.width (IsaWitness.Forms.Impl.LdstKit.bigEnd r)
    (Sail.BitVec.castWidth v)
  IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 x.rt2
    (IsaWitness.Forms.Impl.LdstKit.pval false h.2)
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 x.rt
      (IsaWitness.Forms.Impl.LdstKit.pval false h.1) r)

theorem writeInv (x : Op) {s : State} {r0 : Regs} (v : BitVec (IsaWitness.Release.TwoRun.LdpExact.len x * 8)) (l : LoadInv r0 s) :
    LoadInv r0 {s with regs := write x v s.regs} := by
  unfold write
  dsimp only
  exact loadInv_write _ _ _ (loadInv_write _ _ _ l)

theorem postEq (x : Op) (sp : x.post = true → x.rn.toNat = 31) {s u : State} {r0 : Regs}
    (a : BitVec (IsaWitness.Release.TwoRun.LdpExact.len x * 8)) (l : LoadInv r0 s) (e : u.regs = (start x s).regs) :
    (finish x s a u).regs =
      let q := write x a (seen x s).regs
      if x.post then {q with SP_EL0 := s.regs.SP_EL0 + x.off} else q := by
  have eq : u.regs = (seen x s).regs := by
    unfold start at e
    rw [IsaWitness.Release.Export.KitLdpExact.enter_eq,IsaWitness.Release.Export.KitTwoRunStep.skipState_regs] at e
    exact e
  have z : LoadInv r0 (seen x s) := (loadInv_core r0).2.2.2.2 _ s l
  have off : Register.SPESampleInFlight.get (write x a (seen x s).regs) = false :=
    (writeInv x a z).ready.off.speIdle
  simp only [finish,IsaWitness.Release.Export.KitLdpExact.result,eq]
  by_cases h : x.post = true
  · have eoff : Register.SPESampleInFlight.get
        {(write x a (seen x s).regs) with SP_EL0 := s.regs.SP_EL0 + x.off} = false := off
    simp only [h,ite_true,IsaWitness.Release.Export.KitLdpExact.complete,IsaWitness.Release.Export.KitLdpPost.baseVal,sp h]
    split
    · rename_i he
      exact False.elim (Bool.false_ne_true (eoff.symm.trans he))
    · rfl
  · simp only [h,Bool.false_eq_true,ite_false,IsaWitness.Release.Export.KitLdpExact.complete]
    split
    · rename_i he
      exact False.elim (Bool.false_ne_true (off.symm.trans he))
    · rfl

open IsaWitness.Forms

theorem pairedAtWith (anchor : BitVec 64 → BitVec 64)
    (x : Op) (events : PairEventsN (len x) (fun pub va _ => FactsAtN (len x) pub (anchor va) va))
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid x.data Q V) (lt : -1 < x.form.seeIndex) (floor : x.form.seeFloor = none)
    (wb : x.post = true → x.rn.toNat = 31)
    (f : Nat → Bool) (secret : f x.rt.toNat = true) (secret2 : f x.rt2.toNat = true)
    (sec : Nat → Prop) (r0 : Regs) (X : State → Prop)
    (alu : ∀ s, X s → AluExtra s)
    (sp : ∀ s, X s → x.rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (seen x s).regs = false)
    (facts : ∀ s, X s → FactsAtN (len x) (fun p => ¬ sec p) (anchor (addr x s)) (addr x s) s)
    (addressEq : ∀ s t, SLow (kernelDLab f sec (word x) r0 X) s t → addr x s = addr x t) :
    let D := kernelDLab f sec (word x) r0 X
    SPairM eraseValue D D (kernelELab f sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (word x)) ∧
      ∀ s, D.sinv s → ∃ u, (__DecodeExecute (real := Rat) .__A64 (word x) :
        SailM Unit) s = .ok () u := by
  intro D
  have l (s : State) (h : D.sinv s) : LoadInv r0 s :=
    load_of_core h.1 h.2.1 (alu s h.2.2)
  have init (s : State) (h : D.sinv s) : Inv (fun p => ¬ sec p) r0 (start x s) := by
    have z := (CertiFFI.Card.Rules.Release.TwoRun.LdpExact.FactsAtN.starting x (facts s h.2.2))
    refine ⟨?_,⟨_,z.scope⟩,z.sep⟩
    have j := loadInv_core r0
    have eq : (start x s).regs = (seen x s).regs := by
      rw [start,IsaWitness.Release.Export.KitLdpExact.enter_eq,IsaWitness.Release.Export.KitTwoRunStep.skipState_regs]
    have mem : (start x s).mem = (seen x s).mem := by
      rw [start,IsaWitness.Release.Export.KitLdpExact.enter_eq,skipState_mem]
    exact j.2.2.2.1 _ _ eq (CT0AluCard.viewKeep_sameRegs eq mem)
      (j.2.2.2.2 _ s (l s h))
  letI := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch.Kit_LoadStore_Reads
  refine LdpExact.decodeWith events (pub := kernelPub f) (out := kernelPub f) (A := D.sinv)
    (J := fun s => EndCore s ∧ True) hv (closed (fun p => ¬ sec p) r0)
    (fun l hl => kernelPub_of_cyclePubE f (cyclePub_sub_E l (List.mem_append_right _ hl))
      (by intro i h; subst h; revert hl; revert i; decide)) (fun _ => kernelPub_of_cyclePubE f) (kernelPub_igp f) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    have u := hs.1.user
    obtain ⟨_,see,impl,census⟩ := alu _ hs.2.2
    exact CertiFFI.Card.Rules.Release.TwoRun.LdpExact.FactsAtN.ready (facts s hs.2.2)
      ⟨u.el0,u.aarch64,u.aa64el0,see ▸ lt,(fun k hk => by simp [floor] at hk),
        u.noAArch32Above,impl,u.securityEncoding,census⟩
      hs.1.off (btiFault_of_btype hs.1.btype _ rfl) (sp s hs.2.2)
  · intro s h
    exact (CertiFFI.Card.Rules.Release.TwoRun.LdpExact.FactsAtN.starting x (facts s h.2.2))
  · intro s t h
    have ag := agreeIndex x.form.seeIndex h.1.regs
    exact ⟨⟨ag,h.1.choice,h.1.occ,h.1.mem,
      fun _ e => btiFault_of_btype h.2.1.1.btype _ e,
      fun _ e => btiFault_of_btype h.2.2.1.btype _ e⟩,
      fun i hi => ag i (kernelPub_of_cyclePubE f (CT0Load.sysNs i hi).1 (CT0Load.sysNs i hi).2),
      init s h.2.1,init t h.2.2,addressEq s t h⟩
  · intro s t h a u b v pu pv
    rw [postEq x wb a (l s h.2.1) pu.1,postEq x wb b (l t h.2.2) pv.1]
    have ag : Agree (kernelPub f) (write x a (seen x s).regs) (write x b (seen x t).regs) := by
      unfold write
      dsimp only
      exact CT0Load.secretAgree (CT0Load.secretAgree (agreeIndex x.form.seeIndex h.1.regs)
        x.rt secret _ _) x.rt2 secret2 _ _
    dsimp only
    split
    · rw [spAgree (s := s.regs) (t := t.regs) h.1.regs]
      exact agreeSP ag _
    exact ag
  · intro s h a u pu
    have z := postEq x wb a (l s h) pu.1
    have j : LoadInv r0 (seen x s) := (loadInv_core r0).2.2.2.2 _ s (l s h)
    have w := writeInv x a j
    dsimp only at z
    refine ⟨?_,trivial⟩
    split at z
    · exact endSP w _ z
    exact end_of_load_regs w z

theorem pairedAt (x : Op)
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid x.data Q V) (lt : -1 < x.form.seeIndex) (floor : x.form.seeFloor = none)
    (wb : x.post = true → x.rn.toNat = 31)
    (f : Nat → Bool) (secret : f x.rt.toNat = true) (secret2 : f x.rt2.toNat = true)
    (sec : Nat → Prop) (r0 : Regs) (X : State → Prop)
    (alu : ∀ s, X s → AluExtra s)
    (sp : ∀ s, X s → x.rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (seen x s).regs = false)
    (facts : ∀ s, X s → FactsAtN (len x) (fun p => ¬ sec p) (addr x s) (addr x s) s)
    (addressEq : ∀ s t, SLow (kernelDLab f sec (word x) r0 X) s t → addr x s = addr x t) :
    let D := kernelDLab f sec (word x) r0 X
    SPairM eraseValue D D (kernelELab f sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (word x)) ∧
      ∀ s, D.sinv s → ∃ u, (__DecodeExecute (real := Rat) .__A64 (word x) :
        SailM Unit) s = .ok () u := by
  refine pairedAtWith id x ?_ hv lt floor wb f secret secret2 sec r0 X alu sp facts addressEq
  intro pub mem r I i c u g s t v y va tc D a b h sys l m rx ry left right
  letI := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch.Kit_LoadStore_Reads
  exact observe i c u g x.size h sys (l.aligned tc x.size) (m.aligned tc x.size) rx ry left right

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Pop
end
