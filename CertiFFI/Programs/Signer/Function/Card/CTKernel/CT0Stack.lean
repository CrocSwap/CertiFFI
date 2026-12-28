/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Load
public import CertiFFI.Card.Rules.Release.TwoRun.LdpExactFacts
public import CertiFFI.Card.Rules.Release.TwoRun.StpPreFacts

/-! Register frames for saving and restoring stack pairs. -/
open IsaWitness.Release.TwoRun.StpPreWord (addr payload seen start)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Stack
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

theorem endSP {s t : State} {r0 : Regs} (h : LoadInv r0 s)
    (v : BitVec 64) (eq : t.regs = {s.regs with SP_EL0 := v}) : EndCore t := by
  have hu : Debug.UserCtx t := by
    have r := h.ready.user
    constructor <;> rw [eq]
    · exact r.el0
    · exact r.aarch64
    · exact r.noAArch32Above
    · exact r.securityEncoding
    · exact r.aa64el0
    · exact r.pmuCounters
  let z := {s.regs with SP_EL0 := v}
  have off : Debug.Off {s with regs := z} := by
    refine IsaWitness.ModelIface.Step.DebugOffAgree.debugOff_of_agree h.ready.off rfl rfl rfl ?_ rfl rfl rfl
    intro l hl
    have clear : ∀ q ∈ IsaWitness.ModelIface.Step.DebugOffAgree.debugOffLocs,
        LocAlg.overlap q (Loc.field .SP_EL0) = false := by decide +kernel
    change l.copy s.regs ((Loc.field .SP_EL0).copy z s.regs) = _
    rw [LocAlg.copy_comm _ _ (clear l hl), LocAlg.copy_self]
    rfl
  have r : StepReady {s with regs := {s.regs with SP_EL0 := v}} := by
    refine ⟨off, ?_, ⟨h.ready.cycle.emulatorOff, h.ready.cycle.edesrZero⟩, h.ready.btt⟩
    have u := h.ready.user
    exact ⟨u.el0, u.aarch64, u.noAArch32Above, u.securityEncoding, u.aa64el0, u.pmuCounters⟩
  refine ⟨(stepReady_same_regs (t := t) eq r).off, hu, ?_, ?_⟩
  · rw [eq]; exact h.icntr
  · rw [eq]; exact h.ns


theorem agreeSP {s t : Regs} {pub : List Loc} (h : Agree pub s t) (v : BitVec 64) :
    Agree pub {s with SP_EL0 := v} {t with SP_EL0 := v} := by
  intro l hl
  have e := h l hl
  have r := congrArg (fun q : Regs => {q with SP_EL0 := v}) e
  cases l with
  | field f => cases f <;> simp [Loc.copy] <;> simpa [Loc.copy] using r
  | _ => simpa [Loc.copy] using r

open CertiFFI.Card.Rules.Release.TwoRun

theorem storeSP {s : State} {r0 : Regs} (h : LoadInv r0 s)
    (x : Forms.LoadStore.StpPre.Fields) (rn : x.Rn.toNat = 31) :
    IsaWitness.Release.TwoRun.StpPreWord.postRegs x s =
      {(IsaWitness.Release.TwoRun.StpPreWord.seen s).regs with SP_EL0 := IsaWitness.Release.TwoRun.StpPreWord.addr x s} := by
  have off : Register.SPESampleInFlight.get
      {(IsaWitness.Release.TwoRun.StpPreWord.seen s).regs with SP_EL0 := IsaWitness.Release.TwoRun.StpPreWord.addr x s} = false := h.ready.off.speIdle
  simp only [IsaWitness.Release.TwoRun.StpPreWord.postRegs, IsaWitness.Release.Export.KitStp.stpRegs, rn, ite_true, off, Bool.false_eq_true, ite_false]

open IsaWitness.Forms.TwoRun IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.Forms.Impl.Forms.LoadStore.StpPre
open StpPreWord
open Sail.ConcurrencyInterfaceV1

theorem agreeIndex (idx : Int) {s t : Regs} {pub : List Loc} (h : Agree pub s t) :
    Agree pub (Register.SEE.set idx s) (Register.SEE.set idx t) := by
  intro l hl
  have e := h l hl
  change l.copy { s with bank_Int := s.bank_Int.set .SEE idx }
    { t with bank_Int := t.bank_Int.set .SEE idx } = { t with bank_Int := t.bank_Int.set .SEE idx }
  have r := congrArg (fun q : Regs => {q with bank_Int := q.bank_Int.set .SEE idx}) e
  cases l with
  | bInt k =>
    have eq := congrArg (fun q : Regs => q.bank_Int k) e
    simp only [Loc.copy, RegMap.set, ↓reduceIte] at eq
    simp only [Loc.copy]
    congr 1
    funext i
    simp only [RegMap.set]
    by_cases hi : i = k
    · subst i
      split <;> simp_all
    simp [hi]
  | field f => cases f <;> simpa [Loc.copy] using r
  | _ => simpa [Loc.copy] using r

theorem walkIndex (idx : Int) {s t : Regs} (h : WalkCongr.WalkRegsEqHDE s t) :
    WalkCongr.WalkRegsEqHDE (Register.SEE.set idx s) (Register.SEE.set idx t) := by
  obtain ⟨a,b,c⟩ := h
  refine ⟨⟨a.pstate,a.feat,a.variant,a.tstate,a.b64,a.b128,a.b32,a.b2,?_,a.bBool,
    a.bVecBool32,a.bOptIrq,a.bSignal⟩,b,c⟩
  intro k hk
  change (s.bank_Int.set .SEE idx) k = (t.bank_Int.set .SEE idx) k
  simp only [RegMap.set]
  split
  · rfl
  exact a.bInt k hk

theorem spAgree {f : Nat → Bool} {s t : Regs} (ag : Agree (kernelPub f) s t) :
    s.SP_EL0 = t.SP_EL0 := by
  have m : Loc.field .SP_EL0 ∈ kernelPub f :=
    kernelPub_of_cyclePubE _ (by decide +kernel) (by intro i hi; cases hi)
  have eq := congrArg (fun q : Regs => q.SP_EL0) (ag _ m)
  exact eq

open IsaWitness.Forms
local notation "I₀" => (IsaWitness.Forms.Export.instance
  (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

theorem preStoreWith {allow : Nat → Prop} {gate : IsaWitness.Release.TwoRun.StpWord.Gate}
    (events : IsaWitness.Release.TwoRun.StpWord.GuardedEvents gate 16 8) (x : Fields) (sf : x.sf = 1#1)
    (good : ovST x = false) (rn : x.Rn.toNat = 31) (f : Nat → Bool)
    (sec : Nat → Prop) (r0 : Regs) (X : State → Prop)
    (a : ∀ s, X s → AluExtra s)
    (sp : ∀ s, X s → IsaWitness.Forms.Impl.LdstKit.spBad (seen s).regs = false)
    (facts : ∀ s, X s → IsaWitness.Release.TwoRun.StpWord.Facts (fun p => ¬ sec p) (addr x s) s allow)
    (grant : ∀ s t, SLow (kernelDLab f sec (data.encode x) r0 X) s t →
      gate (fun p => ¬ sec p) (start x s) (addr x s) 16 ∧
      (IsaWitness.Release.TwoRun.StoreFrame.Private (fun p => ¬ sec p) (start x s) (addr x s) 16 ∨ payload x s = payload x t)) :
    let D := kernelDLab f sec (data.encode x) r0 X
    SPairM eraseValue D D (kernelELab f sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (data.encode x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (data.encode x)) ∧
      ∀ s, D.sinv s → ∃ u, (__DecodeExecute (real := Rat) .__A64 (data.encode x) :
        SailM Unit) s = .ok () u := by
  intro D
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid form data rfl
  have same {s t : State} (ag : Agree (kernelPub f) s.regs t.regs) : addr x s = addr x t := by
    simp only [addr,IsaWitness.Release.Export.KitLdpPost.baseVal,rn,ite_true]
    exact congrArg (fun q => q + offset x) (spAgree (s := s.regs) (t := t.regs) ag)
  letI := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch.Kit_LoadStore_Reads
  refine IsaWitness.Release.TwoRun.StpPreWord.decode (L := kernelLab f sec) (I := D.sinv) (J := fun s => EndCore s ∧ True)
    events hv sf good (fun s h _ => sp s h.2.2) ?_ ?_ ?_ ?_ ?_ (fun _ _ => trivial) ?_
  · intro s hs
    have u := hs.1.user
    obtain ⟨_,see,impl,census⟩ := a _ hs.2.2
    exact StpPreWord.ready (facts s hs.2.2)
      ⟨u.el0,u.aarch64,u.aa64el0,see ▸ (by decide),(fun k hk => nomatch hk),
        u.noAArch32Above,impl,u.securityEncoding,census⟩
      hs.1.off (btiFault_of_btype hs.1.btype _ rfl)
  · intro s hs
    exact (starting x (facts s hs.2.2)).scope.1
  · exact grant
  · intro s t h
    have ag := agreeIndex form.seeIndex h.1.regs
    refine ⟨⟨ag,h.1.choice,h.1.occ,h.1.mem,trivial,trivial⟩,
      fun l hl => ag l (kernelPub_of_cyclePubE f (CT0Load.sysNs l hl).1 (CT0Load.sysNs l hl).2),
      ?_,same (s := s) (t := t) h.1.regs⟩
    unfold start IsaWitness.Release.Export.KitStpExact.before
    rw [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs,IsaWitness.Release.Export.KitTwoRunStep.skipState_regs]
    exact walkIndex form.seeIndex (kernelD_walk (secGpr := f) (sec := sec) (r0 := r0)
      (w := data.encode x) (DExtra := X) h)
  · intro s t h
    have u := load_of_core h.2.1.1 h.2.1.2.1 (a s h.2.1.2.2)
    have v := load_of_core h.2.2.1 h.2.2.2.1 (a t h.2.2.2.2)
    rw [storeSP u x rn,storeSP v x rn,same (s := s) (t := t) h.1.regs]
    exact agreeSP (agreeIndex form.seeIndex h.1.regs) _
  · intro s u h eq
    have l := load_of_core h.1 h.2.1 (a s h.2.2)
    rw [storeSP l x rn] at eq
    have hs := (loadInv_core r0).2.2.2.2 form.seeIndex s l
    exact ⟨endSP hs (addr x s) eq,trivial⟩

theorem preStore (events : IsaWitness.Release.TwoRun.StpWord.WriteEvents) (x : Fields) (sf : x.sf = 1#1)
    (good : ovST x = false) (rn : x.Rn.toNat = 31) (f : Nat → Bool)
    (sec : Nat → Prop) (r0 : Regs) (X : State → Prop)
    (a : ∀ s, X s → AluExtra s)
    (sp : ∀ s, X s → IsaWitness.Forms.Impl.LdstKit.spBad (seen s).regs = false)
    (facts : ∀ s, X s → IsaWitness.Release.TwoRun.StpWord.Facts (fun p => ¬ sec p) (addr x s) s) :
    let D := kernelDLab f sec (data.encode x) r0 X
    SPairM eraseValue D D (kernelELab f sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (data.encode x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (data.encode x)) ∧
      ∀ s, D.sinv s → ∃ u, (__DecodeExecute (real := Rat) .__A64 (data.encode x) :
        SailM Unit) s = .ok () u := by
  refine preStoreWith events x sf good rn f sec r0 X a sp facts ?_
  intro s t h
  have ready := starting x (facts s h.2.1.2.2)
  have priv := ready.dest.privatePlan ready.normal
  exact ⟨priv, .inl priv⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Stack
end
