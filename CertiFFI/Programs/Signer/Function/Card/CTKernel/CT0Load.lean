/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.ScalarLoadFacts
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Reg

/-! Unsigned scalar loads with a public address and a secret destination. -/
open IsaWitness.Release.Export.KitStoreExact (before)
open IsaWitness.Release.Export.KitTwoRunStep (agree_of_frames skipState_choiceOcc_congr)
open IsaWitness.Release.TwoRun.ScalarLoad (Facts Op ReadEvents addr finish n seen start word)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Load
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Mem.Store
open IsaWitness.Release.TwoRun IsaWitness.ModelIface.Step.TwoRun
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmFrame
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.LdpReadFactsAgree
open ScalarLoad LdpReadFacts
set_option autoImplicit false
set_option maxHeartbeats 1600000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

variable {len : Nat} {s t : State} {w : BitVec 32} {pub : Nat → Prop} {va : BitVec 64}

open IsaWitness.Forms.TwoRun
open IsaWitness.Release.Export.KitStore IsaWitness.Release.Export.KitStoreExact KitTwoRunStep CT0KernelEnv
open Sail.ConcurrencyInterfaceV1

theorem agreeSeen (x : Op) {pub : List Loc} (h : Agree pub s.regs t.regs) :
    Agree pub (seen x s).regs (seen x t).regs := by
  intro l hl
  have e := h l hl
  change l.copy { s.regs with bank_Int := s.regs.bank_Int.set .SEE x.form.seeIndex }
    { t.regs with bank_Int := t.regs.bank_Int.set .SEE x.form.seeIndex } =
    { t.regs with bank_Int := t.regs.bank_Int.set .SEE x.form.seeIndex }
  have r := congrArg (fun q : Regs => {q with bank_Int := q.bank_Int.set .SEE x.form.seeIndex}) e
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

theorem walkStart (x : Op) (h : WalkCongr.WalkRegsEqHDE s.regs t.regs) :
    WalkCongr.WalkRegsEqHDE (start x s).regs (start x t).regs := by
  unfold start before
  rw [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs,IsaWitness.Release.Export.KitTwoRunStep.skipState_regs]
  obtain ⟨a,b,c⟩ := h
  refine ⟨⟨a.pstate,a.feat,a.variant,a.tstate,a.b64,a.b128,a.b32,a.b2,?_,a.bBool,
    a.bVecBool32,a.bOptIrq,a.bSignal⟩,b,c⟩
  intro k hk
  change (s.regs.bank_Int.set .SEE x.form.seeIndex) k = (t.regs.bank_Int.set .SEE x.form.seeIndex) k
  simp only [RegMap.set]
  split
  · rfl
  exact a.bInt k hk

theorem sysNs : ∀ l ∈ sysReadsNs, l ∈ cyclePubE ∧ ∀ i, l ≠ Loc.gpr i := by
  intro l hl
  exact ⟨by revert l hl; decide +kernel,by revert l hl; decide +kernel⟩

theorem addrSame (x : Op) (rn : x.rn.toNat ≠ 31)
    (h : ∀ i : x.rn.toNat < 31, s.regs.gpr[x.rn.toNat]'i = t.regs.gpr[x.rn.toNat]'i) :
    addr x s = addr x t := by
  have lt : x.rn.toNat < 31 := by have := x.rn.isLt; omega
  simp only [addr,IsaWitness.Forms.Impl.Forms.AddSubShift.rd64]
  rw [show (seen x s).regs.gpr = s.regs.gpr from rfl, show (seen x t).regs.gpr = t.regs.gpr from rfl]
  simp [lt,h lt]

open CT0ScIsZero IsaWitness.Forms.Impl IsaWitness.Forms
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open CertiFFI.Card.Rules.Release.Export.SvebM1b
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance
  (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))


def val (x : Op) (a : BitVec (n x * 8)) :=
  IsaWitness.Forms.Impl.LdstKit.loadVal x.dsz 64 false (Sail.BitVec.castWidth a)

theorem postEq (x : Op) (a : BitVec (n x * 8)) (u : State)
    (h : Debug.Off s) (e : u.regs = (seen x s).regs) :
    (finish x a u).regs = IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 x.rt (val x a) (seen x s).regs := by
  have off : Register.SPESampleInFlight.get (seen x s).regs = false := h.speIdle
  simp only [finish,IsaWitness.Release.Export.KitLoad.loadRegs,e]
  have off' : Register.SPESampleInFlight.get
      (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 x.rt (val x a) (seen x s).regs) = false := by
    unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
    split <;> exact off
  unfold val at off'
  rw [off']
  rfl

theorem secretAgree {f : Nat → Bool} {r q : Regs} (ag : Agree (kernelPub f) r q)
    (d : BitVec 5) (secret : f d.toNat = true) (a b : BitVec 64) :
    Agree (kernelPub f) (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d a r) (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d b q) := by
  intro l hl
  have safe := CT0Reg.disjointWrite d secret
  have clear : ∀ w ∈ IsaWitness.Std.LdstKit.xFp d, w.overlaps l = false := by
    rcases safe.2 l hl with rfl|h
    · exact safe.1
    intro w hw
    have z := List.all_eq_true.mp h w (List.mem_cons_of_mem _ hw)
    simpa using z
  have ar := agree_of_frames (IsaWitness.Std.LdstKit.x_frames d a) r clear
  have bq := agree_of_frames (IsaWitness.Std.LdstKit.x_frames d b) q clear
  have eq : Agree [l] r q := by
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    exact ag _ hl
  have e := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans
    (IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans
      (IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts.agree_symm ar) eq) bq
  exact e l (List.mem_singleton_self l)

theorem pairedAt (events : ReadEvents) (x : Op)
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid x.data Q V) (lt : -1 < x.form.seeIndex) (floor : x.form.seeFloor = none)
    (f : Nat → Bool) (secret : f x.rt.toNat = true) (size : n x = 8)
    (sec : Nat → Prop) (r0 : Regs) (X : State → Prop)
    (a : ∀ s, X s → AluExtra s) (facts : ∀ s, X s → Facts (fun p => ¬ sec p) (addr x s) s)
    (same : ∀ s t, SLow (kernelDLab f sec (word x) r0 X) s t → addr x s = addr x t) :
    let D := kernelDLab f sec (word x) r0 X
    SPairM eraseValue D D (kernelELab f sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (word x)) ∧
      ∀ s, D.sinv s → ∃ u, (__DecodeExecute (real := Rat) .__A64 (word x) :
        SailM Unit) s = .ok () u := by
  intro D
  letI := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch.Kit_LoadStore_Reads
  refine ScalarLoad.decode (L := kernelLab f sec) (I := D.sinv) (J := fun s => EndCore s ∧ True)
    events hv ?_ ?_ ?_ ?_ (fun _ _ => trivial) ?_
  · intro s hs
    have u := hs.1.user
    obtain ⟨_,see,impl,census⟩ := a _ hs.2.2
    exact CertiFFI.Card.Rules.Release.TwoRun.ScalarLoad.Facts.ready (facts s hs.2.2) size
      ⟨u.el0,u.aarch64,u.aa64el0,see ▸ lt,(fun k hk => by simp [floor] at hk),
        u.noAArch32Above,impl,u.securityEncoding,census⟩
      hs.1.off (btiFault_of_btype hs.1.btype _ rfl)
  · intro s hs
    exact (CertiFFI.Card.Rules.Release.TwoRun.ScalarLoad.Facts.starting x (facts s hs.2.2)).scope.1
  · intro s t h
    have ag := agreeSeen x (s := s) (t := t) h.1.regs
    refine ⟨⟨ag,h.1.choice,skipState_choiceOcc_congr [x.k1,x.k2,x.k3] h.1.occ,h.1.mem,trivial,trivial⟩,
      fun l hl => ag l (kernelPub_of_cyclePubE f (sysNs l hl).1 (sysNs l hl).2),
      walkStart x (kernelD_walk (secGpr := f) (sec := sec) (r0 := r0) (w := word x)
        (DExtra := X) h),same s t h⟩
  · intro s t h a b u v eu ev
    rw [postEq x a u h.2.1.1.off eu,postEq x b v h.2.2.1.off ev]
    exact secretAgree (agreeSeen x h.1.regs) _ secret _ _
  · intro s h b u eq
    refine ⟨trivial,?_,trivial⟩
    have l := load_of_core h.1 h.2.1 (a s h.2.2)
    have hs := (loadInv_core r0).2.2.2.2 x.form.seeIndex s l
    exact end_of_load_regs (loadInv_write x.rt (val x b) _ hs) (postEq x b u h.1.off eq)

theorem addrObs (x : Op) (hk : ObsKeep s t) : addr x t = addr x s :=
  addrSame x x.base (by intro i; rw [gpr_eq hk])

open IsaWitness.Forms.Impl.Forms.LoadStore

def ldr (x : LdrImmU.Fields) (rn : x.Rn.toNat ≠ 31) (v : x.v = 1#1) : Op :=
  ⟨LdrImmU.form,LdrImmU.data,x,LdrImmU.execSpec,LdrImmU.dsz x,x.Rn,x.Rt,
    LdrImmU.offset x,rn,4471,4472,4473,rfl,by
      change IsaWitness.Forms.Impl.LdstKit.loadUProg _ (LdrImmU.regsz x) _ _ _ _ = _
      rw [show LdrImmU.regsz x = 64 by simp [LdrImmU.regsz,v]]⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Load
end
