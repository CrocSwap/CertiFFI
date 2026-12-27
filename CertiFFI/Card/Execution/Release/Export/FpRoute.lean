/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.FpEntryExit

/-! FP trap routing checks EL2 availability along the branch that takes the exception. -/

open IsaWitness.Release.Export.Access (FpEntry FpStop)
@[expose] public noncomputable section
open IsaWitness.Release.Export.UserAccess
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Forms
namespace CertiFFI.Card.Execution.Release.Export.Access
set_option autoImplicit false

private def StopAt (s : State) (p : Prog) : Prop :=
  ∀ {e t}, p.run s = .error (.User e) t →
    e = .Error_ExceptionTaken () ∧ CycleEpilogueReady t ∧ fpTrapExit t ∧
      ProjRegsFP (projRegs s) (projRegs t)

private theorem testAt {s : State} {p q : Prog} {c : Regs → Bool}
    (yes : c s.regs = true → StopAt s p) (no : c s.regs = false → StopAt s q) :
    StopAt s (Impl.SimdAccess.testRegs c p q) := by
  intro e t run
  rw [Impl.SimdAccess.testRegs, run_test_l2] at run
  cases h : c s.regs
  · exact no h (by simpa [h] using run)
  · exact yes h (by simpa [h] using run)

private theorem takeRun {s t : State} {el : BitVec 2} {rec : ExceptionRecord} {e : exception}
    (h : (Impl.Forms.ScalarFP.take el rec).run s = .error (.User e) t) :
    AArch64_TakeException el rec s.regs._PC 0 s = .error (.User e) t := by
  change EStateM.bind (AArch64_TakeException el rec s.regs._PC 0)
    (fun _ => Prog.done.run) s = _ at h
  unfold EStateM.bind at h
  cases hr : AArch64_TakeException el rec s.regs._PC 0 s <;> rw [hr] at h
  · cases h
  · exact h

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]

private theorem askAt {k : Bool → Prog} (yes : ∀ {x s}, ExecW x s →
    SimdAccess.el2At s.regs = true → StopAt s (k true)) (no : FpStop (k false)) :
    FpStop (Impl.SimdAccess.askEL2 k) := by
  intro x s h
  change StopAt s _
  unfold Impl.SimdAccess.askEL2
  refine testAt (fun h2 => testAt (fun h3 => ?_) (fun h3 => yes h ?_)) (fun _ => @no x s h)
  · change StopAt s (.bump 490 _)
    have step := IsaWitness.Release.Export.Access.FpStop.bumped 490 h
    intro e t run
    rw [run_bump_l2] at run
    refine testAt (s := bumpState 490 s) (fun ns => yes step ?_)
      (fun _ => testAt (fun se => ?_) (fun _ => @no _ _ step)) run
    · change Impl.SimdAccess.nonSecure s.regs = true at ns
      change (Impl.SimdAccess.hasEL2 s.regs && (!Impl.SimdAccess.hasEL3 s.regs ||
        Impl.SimdAccess.nonSecure s.regs || (Impl.SimdAccess.secureEL2 s.regs &&
          Impl.SimdAccess.secureEL2Allowed s.regs))) = true
      simp [h2, ns]
    · change Impl.SimdAccess.secureEL2 s.regs = true at se
      intro e t hr
      simp only [Impl.BtiStep.bumps, List.foldr_cons, List.foldr_nil, run_bump_l2] at hr
      have endStep := IsaWitness.Release.Export.Access.FpStop.bumped 488 (IsaWitness.Release.Export.Access.FpStop.bumped 487 (IsaWitness.Release.Export.Access.FpStop.bumped 490 step))
      refine testAt (fun ok => yes endStep ?_) (fun _ => @no _ _ endStep) hr
      change Impl.SimdAccess.secureEL2Allowed s.regs = true at ok
      change (Impl.SimdAccess.hasEL2 s.regs && (!Impl.SimdAccess.hasEL3 s.regs ||
        Impl.SimdAccess.nonSecure s.regs || (Impl.SimdAccess.secureEL2 s.regs &&
          Impl.SimdAccess.secureEL2Allowed s.regs))) = true
      simp [h2, se, ok]
  · change (Impl.SimdAccess.hasEL2 s.regs && (!Impl.SimdAccess.hasEL3 s.regs ||
      Impl.SimdAccess.nonSecure s.regs || (Impl.SimdAccess.secureEL2 s.regs &&
        Impl.SimdAccess.secureEL2Allowed s.regs))) = true
    simp [h2, h3]

variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Ec.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Feat.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]

theorem fpEntry : FpEntry := by
  constructor
  intro seed space addr unknown flags
  let recd := trapSyndrome (fpRecord seed space addr) unknown flags
  have kind : recd.exceptype = .Exception_FPTrappedException := rfl
  have one : FpStop (Impl.Forms.ScalarFP.take EL1 recd) := by
    intro x s h e t run
    exact fpEntryExit h kind (.inl rfl) (fun he => absurd he (by decide)) (takeRun run)
  unfold enter
  apply askAt
  · intro x s h enabled
    refine testAt (fun _ => ?_) (fun _ => @one x s h)
    intro e t run
    exact fpEntryExit h kind (.inr rfl) (fun _ => enabled) (takeRun run)
  · exact one

variable [IsaWitness.Cycle.Proof.S3V2Top.Leaves]

theorem fpStopPrefix (except : FPExc) (fpcr : BitVec 64) {p : Prog} (hp : FpStop p) :
    FpStop (takeFP except) ∧ FpStop (processException except fpcr p) := by
  letI := fpEntry
  exact ⟨IsaWitness.Release.Export.Access.FpStop.trap except, IsaWitness.Release.Export.Access.FpStop.process except fpcr hp⟩

theorem fpEffectsPrefix {α : Type} {m : Effects α} (hm : FpOnly m)
    {k : α → Prog} (hk : ∀ a, FpStop (k a)) :
    ∀ {x s : State}, ExecW x s → ∀ {e t}, (m.lower k).run s = .error (.User e) t →
      e = .Error_ExceptionTaken () ∧ CycleEpilogueReady t ∧ fpTrapExit t ∧
        ProjRegsFP (projRegs s) (projRegs t) := by
  letI := fpEntry
  intro x s h e t run
  exact (IsaWitness.Release.Export.Access.FpOnly.lower hm hk) h run

end CertiFFI.Card.Execution.Release.Export.Access
