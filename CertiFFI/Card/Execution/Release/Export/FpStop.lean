/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FpSticky

/-! # User L2 (M9) FP trap and effect prefixes. -/

@[expose] public noncomputable section
open IsaWitness.Release.Export.UserAccess
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects

namespace CertiFFI.Card.Execution.Release.Export.Access
set_option autoImplicit false
open IsaWitness.Forms IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open CertiFFI.Card.Execution.Proof.Faults

class FpEntry : Prop where
  enterTrap : ∀ seed space addr unknown flags,
    FpStop (enter (trapSyndrome (fpRecord seed space addr) unknown flags))

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts] [RestoreAlg.Facts]

namespace FpStop

omit [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts] in
private theorem init {x r : State} (h : ExecW x r) : ExecInvW [.field .FPSR] r r := by
  obtain ⟨ready, frame, kmc, it, _, _⟩ := h
  have ti : TakenInv r r :=
    ⟨rfl, fun _ hn => (hn rfl).elim,
      fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, id, fun _ => rfl, .inr rfl⟩, fun _ ht => ht⟩
  exact ⟨⟨⟨ready, frame, kmc, it, fun _ => rfl, ti⟩,
    fun k _ => LocAlg.copy_self k _⟩, RestoreAlg.Facts.restore_self _ _⟩

theorem bumped {x s : State} (site : Nat) (h : ExecW x s) : ExecW s (bumpState site s) :=
  (execInvW_of_sameRegs_takenInv' (t := bumpState site s) (init h) rfl
    (takenInv_congr' rfl rfl (init h).1.1.2.2.2.2.2)).1.1

theorem control : ControlClosed FpStop := by
  constructor
  · intro check yes no hy hn x s h e t hr
    rw [run_test_l2] at hr
    split at hr
    · exact hy h hr
    · exact hn h hr
  · intro site p hp x s h e t hr
    rw [run_bump_l2] at hr
    exact hp (s := bumpState site s) (bumped site h) hr

theorem choose {α : Type} {site : Nat} {d : Undef α} {k : α → Prog} (hd : d.Safe)
    (h : ∀ v, FpStop (k v)) : FpStop (.choose site d k) := by
  intro x s hs e t hr
  obtain ⟨v, hv⟩ := undef_pure_l2 d hd (nextLabel site s) (bumpState site s)
  rw [run_choose_l2, EStateM.bind, hv] at hr
  exact h v (s := bumpState site s) (bumped site hs) hr

variable [leaves : IsaWitness.Cycle.Proof.S3V2Top.Leaves]

omit [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts] in
theorem write {p : Prog} {f : Regs → Regs}
    (fr : Footprint.Frames [.field .FPSR] f)
    (pr : ∀ s : State, ProjRegsFP (projRegs s) (projRegs {s with regs := f s.regs}))
    (hp : FpStop p) :
    FpStop (.setRegs (fun _ => f) [.field .FPSR] p) := by
  intro x s h e t hr
  rw [run_setRegs_l2] at hr
  let w : Footprint := [.field .FPSR]
  have set : CensusSet w (fun _ => f) w := ⟨fun _ h => h, .inl (by decide +kernel)⟩
  have entry : ∀ k ∈ Exception.Iesb.entryReadLocs, ∀ l ∈ w,
      LocAlg.overlap k l = false := by decide +kernel
  have hw : ExecW s {s with regs := f s.regs} :=
    leaves.prog_runOK_execInvTS_sets (E := fun _ => True) (cs := []) (rks := [])
      (Q := fun _ _ => True) (Term := fun _ => False) s w (by simp [w])
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
      (.setRegs (fun _ => f) w .done) (.inl ⟨entry, trivial⟩)
      (ProgSetsSatI.setRegs set .done) (.setRegs .done) (.setRegs .done)
      trivial (.setRegs (fun _ => fr) .done) trivial s (init h)
  obtain ⟨he, ht, hc, hp'⟩ := hp hw hr
  exact ⟨he, ht, hc, projRegsFP_trans (pr s) hp'⟩

variable [FpEntry]

omit leaves in
theorem trap (except : FPExc) : FpStop (takeFP except) :=
  by
    unfold takeFP trapProgram
    refine choose ?_ (fun _ => control.bump ?_)
    · exact trivial
    apply choose
    · exact fun _ _ => ⟨_, rfl⟩
    intro seed
    apply choose
    · exact fun _ _ => ⟨_, rfl⟩
    intro space
    apply choose
    · exact trivial
    intro addr
    apply choose
    · exact trivial
    intro unknown
    exact FpEntry.enterTrap _ _ _ _ _

theorem process (except : FPExc) (fpcr : BitVec 64) {p : Prog} (hp : FpStop p) :
    FpStop (processException except fpcr p) := by
  have flag : FpStop (setFlag except p) :=
    write (setCumulative_frames except) (fun s => projRegsFP_setCumulative s except) hp
  unfold processException
  apply control.bump
  unfold exceptionGate Impl.SimdAccess.testRegs
  split
  · refine control.test (askFullA64 control ?_) (trap except)
    intro b
    cases b
    · exact flag
    · exact trap except
  · exact flag

end FpStop
end CertiFFI.Card.Execution.Release.Export.Access
