/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.DecodeNoErrRetK

/-!
# `Release.TwoRun.RetDecodeRun`: every normal return of `RET`'s decode, characterized

* `btiStep_decode_run_at`: for a `BtiStep` form, a normal return `t` of the decode is a normal
  return of the exec program from the `SEE`-written state `s2` (same memory), given no branch-target
  fault after the `SEE` write.
* `ret_decode_run`: for `RET Xn` from a `StepReady` state with GCS not implemented, every normal
  return `t` of the decode has `t.mem = s.mem` and `t.regs = retWrite a u.regs` for some
  `StepReady` `u` that differs from `retRegs (SEE.set see s.regs)` only on `CycleAmbient`
  (`Footprint.restore CycleAmbient R0 u.regs = R0`), with `a` the normalized target.
Not a CT0 claim.
-/

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl
open IsaWitness.Std (State UserReady btiFault Form FormData Case Prog Atom featureAt ProfOp
  Footprint CycleAmbient)
open IsaWitness.Std.UserView (StepReady)
set_option autoImplicit false

/-- A normal return of a `BtiStep` form's decode is a normal return of its exec program after the
`SEE` write (no branch-target fault there). -/
theorem btiStep_decode_run_at {form : Form} {d : FormData form} {E : BtiStep.ExecSpec d.Fields}
    {see : Int} {ks : List Nat} (hcases : d.cases = BtiStep.cases E see ks) (hstep : d.Step)
    {real : Type} [SailReal real] [SailReal.Laws real] (x : d.Fields) (pc : Int) {s t : State}
    (hu : UserReady form s)
    (hbf : ∀ s2 : State, s2.regs = Register.SEE.set see s.regs → btiFault s2 = false)
    (h : (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .ok () t) :
    ∃ s2 : State, s2.regs = Register.SEE.set see s.regs ∧ s2.mem = s.mem ∧
      (E.prog x).run s2 = .ok () t := by
  have eq : ∀ c ∈ d.cases, c.ctx.Holds s.regs →
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = (c.prog real x).run s := by
    intro c hc hctx
    unfold FormData.Step at hstep
    split at hstep
    · exact hstep c hc real x pc s hu hctx
    · exact hstep c hc real x pc s hu hctx
  by_cases hbti : featureAt s.regs .FEAT_BTI = true
  · have hmem : BtiStep.caseOn E see ks ∈ d.cases := by
      rw [hcases]; simp [BtiStep.cases]
    rw [eq _ hmem (by
      intro a ha
      simp only [BtiStep.caseOn, List.mem_singleton] at ha
      subst ha
      simp [Atom.holds, hbti])] at h
    obtain ⟨s2, hr, hm, he⟩ := decodePrefix_run_mem see ks _ s
    simp only [BtiStep.caseOn] at h
    rw [he] at h
    have hf : btiFault s2 = false := hbf s2 hr
    refine ⟨s2, hr, hm, ?_⟩
    simpa only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, hf, Bool.false_eq_true, ↓reduceIte] using h
  · have hmem : BtiStep.caseOff E see ks ∈ d.cases := by
      rw [hcases]; simp [BtiStep.cases]
    rw [eq _ hmem (by
      intro a ha
      simp only [BtiStep.caseOff, List.mem_singleton] at ha
      subst ha
      simpa [Atom.holds] using hbti)] at h
    obtain ⟨s2, hr, hm, he⟩ := decodePrefix_run_mem see ks _ s
    simp only [BtiStep.caseOff] at h
    rw [he] at h
    exact ⟨s2, hr, hm, h⟩

/-- Every normal return of `RET Xn`'s decode from a `StepReady` state with GCS not implemented. -/
theorem ret_decode_run {real : Type} [SailReal real] [SailReal.Laws real]
    (x : Forms.Branch.RET.Fields) (pc : Int) {s t : State}
    (hu : UserReady Forms.Branch.RET.form s)
    (hbf : ∀ s2 : State, s2.regs =
      Register.SEE.set Forms.Branch.RET.form.seeIndex s.regs → btiFault s2 = false)
    (hsr : StepReady s) (hg : featureAt s.regs .FEAT_GCS = false)
    (h : (__DecodeA64 (real := real) pc (Forms.Branch.RET.data.encode x) : SailM Unit) s =
      .ok () t) :
    t.mem = s.mem ∧ ∃ u : State, StepReady u ∧
      Footprint.restore CycleAmbient
        (CertiFFI.Card.Rules.Release.Export.SvebM1b.retRegs
          (Register.SEE.set Forms.Branch.RET.form.seeIndex s.regs)) u.regs =
        CertiFFI.Card.Rules.Release.Export.SvebM1b.retRegs
          (Register.SEE.set Forms.Branch.RET.form.seeIndex s.regs) ∧
      t.regs = CertiFFI.Card.Rules.Release.Export.SvebM1b.retWrite
        (Forms.Branch.normalizedAddress
          (CertiFFI.Card.Rules.Release.Export.SvebM1b.retRegs
            (Register.SEE.set Forms.Branch.RET.form.seeIndex s.regs))
          (Forms.Branch.Compare.gprValue x.Rn.toNat
            (Register.SEE.set Forms.Branch.RET.form.seeIndex s.regs))) u.regs := by
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3ProfileOff
  haveI := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨s2, hr, hm, hrun⟩ := btiStep_decode_run_at rfl
    IsaWitness.Release.FormsStep.BranchGcs.step_ret_form x pc hu hbf h
  have hWK := IsaWitness.Export.RetWriteKeep.stepReady_ret s Forms.Branch.RET.form.seeIndex hsr
  have hpw : CycleAmbient.Pairwise IsaWitness.Std.Exception.Disj := by
    unfold IsaWitness.Std.Exception.Disj CycleAmbient; decide
  let R0 := CertiFFI.Card.Rules.Release.Export.SvebM1b.retRegs
    (Register.SEE.set Forms.Branch.RET.form.seeIndex s.regs)
  obtain ⟨t', hok, u, ⟨hKu, hKm, hKr⟩, ht', hm'⟩ :=
    CertiFFI.Card.Rules.Release.Export.SvebM1b.ret_prog_run_K x.Rn s2
      (by rw [hr]; exact CertiFFI.Card.Rules.Release.Export.ExcCallOk.gcsPushAtOff hg)
    (fun u => StepReady u ∧ u.mem = s.mem ∧ Footprint.restore CycleAmbient R0 u.regs = R0)
    (fun st h1 h2 => ⟨IsaWitness.Export.RetWriteKeep.stepReady_same_regs
        (by rw [h1, hr]; rfl) hWK, h2.trans hm, by
          rw [h1, hr]
          exact IsaWitness.Std.Exception.restore_self _ _⟩)
    (fun st op ⟨hs, hsm, hsr'⟩ => by
      obtain ⟨t, run, mem, tags, ev, -, rest⟩ :=
        IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff st op hs.off hs.user
      have dbg := IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.call_profile_readinessDebug_of_off
        hs.off op run
      exact ⟨t, run, IsaWitness.Std.UserView.CycleExecuteFrames.stepReady_of_quiet hs mem tags
        ev rest dbg, mem.trans hsm,
        IsaWitness.Std.Exception.restore_trans hpw _ _ _ hsr' rest⟩)
  have htt : t' = t := by
    have := hok.symm.trans (show _ = _ from hrun)
    cases this; rfl
  subst htt
  refine ⟨hm'.trans hKm, u, hKu, hKr, ?_⟩
  rw [ht', hr]

end CertiFFI.Card.Rules.Release.TwoRun
