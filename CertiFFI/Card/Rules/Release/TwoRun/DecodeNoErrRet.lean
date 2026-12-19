/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.DecodeNoErr
public import CertiFFI.Card.Rules.Release.Export.SvebRet
public import IsaWitness.Release.Export.FormsStepBranchGcs

/-!
# `Release.TwoRun.DecodeNoErrRet`: `RET`'s decode cannot fail (CT0)

* `btiStep_decode_ok_at`: `btiStep_decode_ok` with the exec program's normal return asked only at
  the states after the decode's `SEE` write (registers `SEE.set see s.regs`, memory of `s`).
* `ret_decode_ok`: the card's `RET Xn` decode returns normally from a `UserReady` state with no
  branch-target fault after the `SEE` write (`hbf`), the guarded control stack off for the access
  (`gcsPushAt = false`) and profile calls that return keeping registers and memory (`hprof`, as in
  `SvebRet.ret_prog_run`). So `RET`'s `hnoerr` holds there.
Not a CT0 claim.
-/

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl
open IsaWitness.Std (State UserReady btiFault Form FormData Case Prog Atom featureAt Call ProfOp)
set_option autoImplicit false

theorem bumps_run_mem (p : Prog) : ∀ (ks : List Nat) (u : State),
    ∃ u2 : State, u2.regs = u.regs ∧ u2.mem = u.mem ∧ (BtiStep.bumps ks p).run u = p.run u2
  | [], u => ⟨u, rfl, rfl, rfl⟩
  | k :: ks, u => by
    obtain ⟨l, u1, hu⟩ := occLabel_ok k u
    obtain ⟨u2, hr, hm, he⟩ := bumps_run_mem p ks u1
    have e1 : u1.regs = u.regs ∧ u1.mem = u.mem := by
      simp only [PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at hu
      cases hu
      exact ⟨rfl, rfl⟩
    refine ⟨u2, hr.trans e1.1, hm.trans e1.2, ?_⟩
    show (Prog.bump k (BtiStep.bumps ks p)).run u = p.run u2
    simp only [Prog.run, bind, EStateM.bind, hu, he]

theorem decodePrefix_run_mem (see : Int) (ks : List Nat) (p : Prog) (s : State) :
    ∃ s2 : State, s2.regs = Register.SEE.set see s.regs ∧ s2.mem = s.mem ∧
      (BtiStep.decodePrefix see ks p).run s = p.run s2 := by
  obtain ⟨u2, hr, hm, he⟩ := bumps_run_mem p ks { s with regs := Register.SEE.set see s.regs }
  refine ⟨u2, hr, hm, ?_⟩
  simp only [BtiStep.decodePrefix, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
    EStateM.get, set, EStateM.set]
  exact he

/-- `btiStep_decode_ok`, the exec program's normal return asked only after the `SEE` write. -/
theorem btiStep_decode_ok_at {form : Form} {d : FormData form} {E : BtiStep.ExecSpec d.Fields}
    {see : Int} {ks : List Nat} (hcases : d.cases = BtiStep.cases E see ks) (hstep : d.Step)
    {real : Type} [SailReal real] [SailReal.Laws real] (x : d.Fields) (pc : Int) {s : State}
    (hu : UserReady form s)
    (hbf : ∀ s2 : State, s2.regs = Register.SEE.set see s.regs → btiFault s2 = false)
    (hp : ∀ s2 : State, s2.regs = Register.SEE.set see s.regs → s2.mem = s.mem →
      ∃ t, (E.prog x).run s2 = .ok () t) :
    ∃ t, (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .ok () t := by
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
      simp [Atom.holds, hbti])]
    obtain ⟨s2, hr, hm, he⟩ := decodePrefix_run_mem see ks _ s
    simp only [BtiStep.caseOn]
    rw [he]
    have hf : btiFault s2 = false := hbf s2 hr
    obtain ⟨t, ht⟩ := hp s2 hr hm
    exact ⟨t, by simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, hf, Bool.false_eq_true, ↓reduceIte, ht]⟩
  · have hmem : BtiStep.caseOff E see ks ∈ d.cases := by
      rw [hcases]; simp [BtiStep.cases]
    rw [eq _ hmem (by
      intro a ha
      simp only [BtiStep.caseOff, List.mem_singleton] at ha
      subst ha
      simpa [Atom.holds] using hbti)]
    obtain ⟨s2, hr, hm, he⟩ := decodePrefix_run_mem see ks _ s
    simp only [BtiStep.caseOff]
    rw [he]
    exact hp s2 hr hm

/-- `RET Xn`'s decode returns normally (GCS off for the access, profile calls returning). -/
theorem ret_decode_ok {real : Type} [SailReal real] [SailReal.Laws real]
    (x : Forms.Branch.RET.Fields) (pc : Int) {s : State} (hu : UserReady Forms.Branch.RET.form s)
    (hbf : ∀ s2 : State, s2.regs =
      Register.SEE.set Forms.Branch.RET.form.seeIndex s.regs → btiFault s2 = false)
    (hgcs : Forms.Branch.gcsPushAt (Register.SEE.set Forms.Branch.RET.form.seeIndex s.regs) =
      false)
    (hprof : ∀ (st : State) (op : ProfOp), st.regs = CertiFFI.Card.Rules.Release.Export.SvebM1b.retRegs
        (Register.SEE.set Forms.Branch.RET.form.seeIndex s.regs) → st.mem = s.mem →
      ∃ t, (Call.profile op).run st = .ok () t ∧ t.regs = st.regs ∧ t.mem = st.mem) :
    ∃ t, (__DecodeA64 (real := real) pc (Forms.Branch.RET.data.encode x) : SailM Unit) s =
      .ok () t := by
  refine btiStep_decode_ok_at rfl IsaWitness.Release.FormsStep.BranchGcs.step_ret_form x pc hu
    hbf ?_
  intro s2 hr hm
  obtain ⟨t, ht, -, -⟩ := CertiFFI.Card.Rules.Release.Export.SvebM1b.ret_prog_run x.Rn s2
    (by rw [hr]; exact hgcs)
    (fun st op h1 h2 => hprof st op (by rw [h1, hr]) (by rw [h2, hm]))
  exact ⟨t, ht⟩

end CertiFFI.Card.Rules.Release.TwoRun
