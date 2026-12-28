/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitTwoRunStep
public import CertiFFI.Card.Walk.RegionRelLoop
public import CertiFFI.Card.Walk.CT1Lift
public import CertiFFI.Card.Walk.OpStepSys

/-!
# `CertiFFI.Card.Walk.CT0Step`: generic CT0 step lifters and function-class combinators (D2983)

Program-agnostic CT0 proof engine connecting `KitTwoRunStep` and `RegionRelLoop.LockstepCert`
to all four constant-time kernel function classes:
1. Pure-register / ALU / shift / multiply / csel / move / bitfield / reverse steps
   (`spair_pure_prog_drop`, `spair_pure_prog_pub`).
2. Control-flow steps (`spair_branch_pub`, `spair_bl_pub`, `spair_ret_pub`).
3. System-instruction envelope steps (`spair_sb`, `spair_mrs_dit`, `spair_msr_imm_dit`,
   `spair_msr_imm_ssbs`, `spair_msr_dit`) using `KitEnvelopeSys`.
4. Public-address memory load and value-erased store steps (`spair_mem_load`, `spair_mem_store`).
5. Composable `CT0FnCert` pairing `LockstepCert` (-> canonical `CT0ClaimV`) with
   `CT1ListingSpec` / `CT1KernelCert` across straight-line leaves, acyclic call DAGs,
   serial/guarded public-trip-count loops, and system-instruction envelopes.
-/

open IsaWitness.Release.Export.KitTwoRunStep (sameObs_of_events_eq sameObs_of_events_push)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.CT0Step
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Forms
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.Export.KitTwoRunStep
open CertiFFI.Card.Rules.Release.Export.KitEnvelopeSys
open CertiFFI.Card.Walk.Listing
open CertiFFI.Card.Walk.TwoRunTable
open CertiFFI.Card.Walk.CT1Lift
open CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.RegionRelLoop
set_option autoImplicit false

/-! ## 1. Helper: `Agree` preservation from single-run `Prog` frame -/

/-- Lift single-run `Agree [l] s.regs t.regs` on both runs to `Agree pub' t.regs t'.regs`,
handling both frame-preserved locations (`l ∉ ws`) and explicitly equal public outputs. -/
theorem agree_after_step [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts] [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    {pub pub' ws : List Loc} {s t s' t' : State}
    (hpre : Agree pub s.regs s'.regs)
    (hf1 : ∀ l : Loc, ws.all (fun w => !w.overlaps l) = true → Agree [l] s.regs t.regs)
    (hf2 : ∀ l : Loc, ws.all (fun w => !w.overlaps l) = true → Agree [l] s'.regs t'.regs)
    (hpub : ∀ l ∈ pub',
      (l ∈ pub ∧ ws.all (fun w => !w.overlaps l) = true) ∨ Agree [l] t.regs t'.regs) :
    Agree pub' t.regs t'.regs := by
  intro l hl
  rcases hpub l hl with ⟨hmem, hdisj⟩ | heq
  · have h1 : Agree [l] t.regs s.regs :=
      IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts.agree_symm (hf1 l hdisj)
    have h2 : Agree [l] s.regs s'.regs := fun l' hl' => by
      simp only [List.mem_singleton] at hl'
      rw [hl']
      exact hpre l hmem
    have h3 : Agree [l] s'.regs t'.regs := hf2 l hdisj
    have h12 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans h1 h2
    have h123 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans h12 h3
    exact h123 l (List.mem_singleton_self l)
  · exact heq l (List.mem_singleton_self l)

/-! ## 2. Class 1: Pure register / ALU / shift / mul / csel / mov / bitfield / rev -/

/-- Generic two-run pairing for any call-free, choice-free `Prog` (`Writes ws`, `FramesOK`),
supporting both secret destinations (dropped from `Lb.lab.pub`) and public destinations
(discharged via `hpub`). Zero memory events -> `SameObs eraseValue` automatically. -/
theorem spair_pure_prog [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts] [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    {S₀ Se Lb : SLab} {p : Prog} {ws : List Loc}
    (hw : p.Writes ws) (hf : p.FramesOK) (hc : p.Calls []) (hnc : ProgNoChoose p)
    {s s' t t' : State} (hs : SLow S₀ s s')
    (hr1 : p.run s = .ok () t) (hr2 : p.run s' = .ok () t')
    (hocc : t.choiceOcc = t'.choiceOcc)
    (hpubMem : ∀ pa, Lb.lab.pubMem pa → S₀.lab.pubMem pa)
    (hpub : ∀ l ∈ Lb.lab.pub,
      (l ∈ S₀.lab.pub ∧ ws.all (fun w => !w.overlaps l) = true) ∨ Agree [l] t.regs t'.regs)
    (hinv1 : Lb.lab.inv t.regs) (hinv2 : Lb.lab.inv t'.regs)
    (hsinv1 : Lb.sinv t) (hsinv2 : Lb.sinv t') :
    SPairAt eraseValue Se Lb (fun _ _ => True) p.run p.run s s' := by
  obtain ⟨hm1, he1, hcs1, hfr1⟩ := Prog.single_frame_of_writes hw hf hc hnc hr1
  obtain ⟨hm2, he2, hcs2, hfr2⟩ := Prog.single_frame_of_writes hw hf hc hnc hr2
  unfold SPairAt
  rw [hr1, hr2]
  refine ⟨trivial, sameObs_of_events_eq he1 he2, ?_, hsinv1, hsinv2⟩
  refine ⟨agree_after_step hs.1.regs hfr1 hfr2 hpub, ?_, hocc, ?_, hinv1, hinv2⟩
  · rw [hcs1, hcs2]; exact hs.1.choice
  · intro pa hpa
    rw [hm1, hm2]
    exact hs.1.mem pa (hpubMem pa hpa)

/-! ## 3. Class 2: Control flow (`condBranch`, `cbz`, `jump`, `bl`, `ret`) -/

/-- Generic two-run pairing for any deterministic control-flow instruction (`t.events = s.events`,
`t.mem = s.mem`, `t.choiceState = s.choiceState`, `t.choiceOcc = t'.choiceOcc`). -/
theorem spair_ctrl_singleRun {S₀ Se Lb : SLab} {real : Type} [SailReal real]
    (pc : Int) (w : BitVec 32) {s s' t t' : State} (hs : SLow S₀ s s')
    (hr1 : (__DecodeA64 (real := real) pc w : SailM Unit) s = .ok () t)
    (hr2 : (__DecodeA64 (real := real) pc w : SailM Unit) s' = .ok () t')
    (hm1 : t.mem = s.mem) (hm2 : t'.mem = s'.mem)
    (he1 : t.events = s.events) (he2 : t'.events = s'.events)
    (hcs1 : t.choiceState = s.choiceState) (hcs2 : t'.choiceState = s'.choiceState)
    (hocc : t.choiceOcc = t'.choiceOcc)
    (hregs : Agree Lb.lab.pub t.regs t'.regs)
    (hpubMem : ∀ pa, Lb.lab.pubMem pa → S₀.lab.pubMem pa)
    (hinv1 : Lb.lab.inv t.regs) (hinv2 : Lb.lab.inv t'.regs)
    (hsinv1 : Lb.sinv t) (hsinv2 : Lb.sinv t') :
    SPairAt eraseValue Se Lb (fun _ _ => True)
      (__DecodeA64 (real := real) pc w) (__DecodeA64 (real := real) pc w) s s' := by
  unfold SPairAt
  rw [hr1, hr2]
  refine ⟨trivial, sameObs_of_events_eq he1 he2, ?_, hsinv1, hsinv2⟩
  refine ⟨hregs, ?_, hocc, ?_, hinv1, hinv2⟩
  · rw [hcs1, hcs2]; exact hs.1.choice
  · intro pa hpa
    rw [hm1, hm2]
    exact hs.1.mem pa (hpubMem pa hpa)

/-! ## 4. Class 3: Envelope system instructions (`SB`, `MRS`/`MSR` DIT, `MSR` imm DIT/SSBS) -/

/-- Two-run pairing for `SB` (speculation barrier): appends the identical `.barrier (.Barrier_SB ())`
event on both runs, leaving memory and choice state unchanged. -/
theorem spair_sb_prog {S₀ Se Lb : SLab} (b : Bool) {s s' : State} (hs : SLow S₀ s s')
    (hbt1 : btiFault { s with regs := Register.SEE.set (IsaWitness.Forms.Impl.Forms.System.Sb.form.seeIndex) s.regs } = false)
    (hbt2 : btiFault { s' with regs := Register.SEE.set (IsaWitness.Forms.Impl.Forms.System.Sb.form.seeIndex) s'.regs } = false)
    (hfeat1 : featureAt s.regs .FEAT_SB = true)
    (hfeat2 : featureAt s'.regs .FEAT_SB = true)
    (hregs : Agree Lb.lab.pub
      (Register.SEE.set IsaWitness.Forms.Impl.Forms.System.Sb.form.seeIndex s.regs)
      (Register.SEE.set IsaWitness.Forms.Impl.Forms.System.Sb.form.seeIndex s'.regs))
    (hpubMem : ∀ pa, Lb.lab.pubMem pa → S₀.lab.pubMem pa)
    (hinv1 : Lb.lab.inv (Register.SEE.set IsaWitness.Forms.Impl.Forms.System.Sb.form.seeIndex s.regs))
    (hinv2 : Lb.lab.inv (Register.SEE.set IsaWitness.Forms.Impl.Forms.System.Sb.form.seeIndex s'.regs))
    (hsinv1 : Lb.sinv { s with
      regs := Register.SEE.set IsaWitness.Forms.Impl.Forms.System.Sb.form.seeIndex s.regs,
      events := s.events.push (.barrier (.Barrier_SB ())) })
    (hsinv2 : Lb.sinv { s' with
      regs := Register.SEE.set IsaWitness.Forms.Impl.Forms.System.Sb.form.seeIndex s'.regs,
      events := s'.events.push (.barrier (.Barrier_SB ())) }) :
    let p := IsaWitness.Forms.Impl.BtiStep.decodePrefix
      IsaWitness.Forms.Impl.Forms.System.Sb.form.seeIndex []
      (IsaWitness.Forms.Impl.EodCases.eodW b
        ((IsaWitness.Forms.Impl.FeatureProgram.wrap .FEAT_SB
          (IsaWitness.Forms.Impl.Forms.System.callBody fun _ => Call.barrier (.Barrier_SB ()))).prog ()))
    SPairAt eraseValue Se Lb (fun _ _ => True) p.run p.run s s' := by
  intro p
  have hr1 := sb_run b s hbt1 hfeat1
  have hr2 := sb_run b s' hbt2 hfeat2
  unfold SPairAt
  rw [hr1, hr2]
  refine ⟨trivial, sameObs_of_events_push rfl rfl, ?_, hsinv1, hsinv2⟩
  refine ⟨hregs, hs.1.choice, hs.1.occ, fun pa hpa => hs.1.mem pa (hpubMem pa hpa), hinv1, hinv2⟩

/-- Two-run pairing for `MRS Xt, DIT`: reads public `PSTATE.DIT` with zero memory events. -/
theorem spair_mrs_dit_prog [IsaWitness.ModelIface.Step.StepFacts]
    {S₀ Se Lb : SLab} (rt : BitVec 5) (b : Bool) {s s' : State} (hs : SLow S₀ s s')
    (hbt1 : btiFault { s with regs := Register.SEE.set IsaWitness.Forms.System.Missing11.Mrs.form.seeIndex s.regs } = false)
    (hbt2 : btiFault { s' with regs := Register.SEE.set IsaWitness.Forms.System.Missing11.Mrs.form.seeIndex s'.regs } = false)
    (hTme1 : featureAt s.regs .FEAT_TME = false) (hTme2 : featureAt s'.regs .FEAT_TME = false)
    (hel1 : s.regs.PSTATE.EL = EL0) (hel2 : s'.regs.PSTATE.EL = EL0)
    (hregs : Agree Lb.lab.pub
      (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 rt (0#39 +++ s.regs.PSTATE.DIT +++ 0#24)
        (Register.SEE.set IsaWitness.Forms.System.Missing11.Mrs.form.seeIndex s.regs))
      (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 rt (0#39 +++ s'.regs.PSTATE.DIT +++ 0#24)
        (Register.SEE.set IsaWitness.Forms.System.Missing11.Mrs.form.seeIndex s'.regs)))
    (hpubMem : ∀ pa, Lb.lab.pubMem pa → S₀.lab.pubMem pa)
    (hinv1 : Lb.lab.inv (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 rt (0#39 +++ s.regs.PSTATE.DIT +++ 0#24)
      (Register.SEE.set IsaWitness.Forms.System.Missing11.Mrs.form.seeIndex s.regs)))
    (hinv2 : Lb.lab.inv (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 rt (0#39 +++ s'.regs.PSTATE.DIT +++ 0#24)
      (Register.SEE.set IsaWitness.Forms.System.Missing11.Mrs.form.seeIndex s'.regs)))
    (hsinv1 : Lb.sinv { skipState [2895, 2896]
        { s with regs := Register.SEE.set IsaWitness.Forms.System.Missing11.Mrs.form.seeIndex s.regs } with
      regs := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 rt (0#39 +++ s.regs.PSTATE.DIT +++ 0#24)
        (Register.SEE.set IsaWitness.Forms.System.Missing11.Mrs.form.seeIndex s.regs) })
    (hsinv2 : Lb.sinv { skipState [2895, 2896]
        { s' with regs := Register.SEE.set IsaWitness.Forms.System.Missing11.Mrs.form.seeIndex s'.regs } with
      regs := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 rt (0#39 +++ s'.regs.PSTATE.DIT +++ 0#24)
        (Register.SEE.set IsaWitness.Forms.System.Missing11.Mrs.form.seeIndex s'.regs) }) :
    let p := IsaWitness.Forms.Impl.BtiStep.decodePrefix
      IsaWitness.Forms.System.Missing11.Mrs.form.seeIndex []
      (IsaWitness.Forms.System.Missing11.Mrs.body b ⟨1, 3, 4, 2, 5, rt⟩)
    SPairAt eraseValue Se Lb (fun _ _ => True) p.run p.run s s' := by
  intro p
  have hr1 := mrs_dit_run rt b s hbt1 hTme1 hel1
  have hr2 := mrs_dit_run rt b s' hbt2 hTme2 hel2
  unfold SPairAt
  rw [hr1, hr2]
  refine ⟨trivial, sameObs_of_events_eq (by simp [skipState, bumpState]) (by simp [skipState, bumpState]), ?_, hsinv1, hsinv2⟩
  refine ⟨hregs, by simp [skipState, bumpState, hs.1.choice], (by simp [skipState, bumpState, hs.1.occ]), fun pa hpa => by simp [skipState, bumpState]; exact hs.1.mem pa (hpubMem pa hpa), hinv1, hinv2⟩

/-- Two-run pairing for `MSR DIT, #imm` (`crm`): sets public `PSTATE.DIT` with zero memory events. -/
theorem spair_msr_imm_dit_prog [IsaWitness.ModelIface.Step.StepFacts]
    {S₀ Se Lb : SLab} (crm : BitVec 4)
    (hok : IsaWitness.Forms.System.Missing11.MsrImmediate.rawEncode ⟨3, crm, 2⟩ ≠ 0xD500405F#32 ∧
      IsaWitness.Forms.System.Missing11.MsrImmediate.rawEncode ⟨3, crm, 2⟩ ≠ 0xD500401F#32)
    (b : Bool) {s s' : State} (hs : SLow S₀ s s')
    (hbt1 : btiFault { s with regs := Register.SEE.set IsaWitness.Forms.System.Missing11.MsrImmediate.form.seeIndex s.regs } = false)
    (hbt2 : btiFault { s' with regs := Register.SEE.set IsaWitness.Forms.System.Missing11.MsrImmediate.form.seeIndex s'.regs } = false)
    (hTme1 : featureAt s.regs .FEAT_TME = false) (hTme2 : featureAt s'.regs .FEAT_TME = false)
    (hfeat1 : featureAt s.regs .FEAT_DIT = true) (hfeat2 : featureAt s'.regs .FEAT_DIT = true)
    (hregs :
      let v1 := Register.SEE.set IsaWitness.Forms.System.Missing11.MsrImmediate.form.seeIndex s.regs
      let v2 := Register.SEE.set IsaWitness.Forms.System.Missing11.MsrImmediate.form.seeIndex s'.regs
      Agree Lb.lab.pub
        { v1 with PSTATE := { v1.PSTATE with DIT := BitVec.access crm 0 } }
        { v2 with PSTATE := { v2.PSTATE with DIT := BitVec.access crm 0 } })
    (hpubMem : ∀ pa, Lb.lab.pubMem pa → S₀.lab.pubMem pa)
    (hinv1 :
      let v1 := Register.SEE.set IsaWitness.Forms.System.Missing11.MsrImmediate.form.seeIndex s.regs
      Lb.lab.inv { v1 with PSTATE := { v1.PSTATE with DIT := BitVec.access crm 0 } })
    (hinv2 :
      let v2 := Register.SEE.set IsaWitness.Forms.System.Missing11.MsrImmediate.form.seeIndex s'.regs
      Lb.lab.inv { v2 with PSTATE := { v2.PSTATE with DIT := BitVec.access crm 0 } })
    (hsinv1 :
      let v1 : State := { s with regs := Register.SEE.set IsaWitness.Forms.System.Missing11.MsrImmediate.form.seeIndex s.regs }
      Lb.sinv { skipState [4662, 4663] v1 with
        regs := { v1.regs with PSTATE := { v1.regs.PSTATE with DIT := BitVec.access crm 0 } } })
    (hsinv2 :
      let v2 : State := { s' with regs := Register.SEE.set IsaWitness.Forms.System.Missing11.MsrImmediate.form.seeIndex s'.regs }
      Lb.sinv { skipState [4662, 4663] v2 with
        regs := { v2.regs with PSTATE := { v2.regs.PSTATE with DIT := BitVec.access crm 0 } } }) :
    let y : IsaWitness.Forms.System.Missing11.MsrImmediate.Fields := ⟨⟨3, crm, 2⟩, hok⟩
    let p := IsaWitness.Forms.Impl.BtiStep.decodePrefix
      IsaWitness.Forms.System.Missing11.MsrImmediate.form.seeIndex []
      (IsaWitness.Forms.Impl.EodCases.eodW b (IsaWitness.Forms.System.Missing11.MsrImmediate.complete y))
    SPairAt eraseValue Se Lb (fun _ _ => True) p.run p.run s s' := by
  intro y p
  have hr1 := msr_imm_dit_run crm hok b s hbt1 hTme1 hfeat1
  have hr2 := msr_imm_dit_run crm hok b s' hbt2 hTme2 hfeat2
  unfold SPairAt
  rw [hr1, hr2]
  refine ⟨trivial, sameObs_of_events_eq (by simp [skipState, bumpState]) (by simp [skipState, bumpState]), ?_, hsinv1, hsinv2⟩
  refine ⟨hregs, by simp [skipState, bumpState, hs.1.choice], (by simp [skipState, bumpState, hs.1.occ]), fun pa hpa => by simp [skipState, bumpState]; exact hs.1.mem pa (hpubMem pa hpa), hinv1, hinv2⟩

/-- Two-run pairing for `MSR SSBS, #imm` (`crm`): sets public `PSTATE.SSBS` with zero memory events. -/
theorem spair_msr_imm_ssbs_prog [IsaWitness.ModelIface.Step.StepFacts]
    {S₀ Se Lb : SLab} (crm : BitVec 4)
    (hok : IsaWitness.Forms.System.Missing11.MsrImmediate.rawEncode ⟨3, crm, 1⟩ ≠ 0xD500405F#32 ∧
      IsaWitness.Forms.System.Missing11.MsrImmediate.rawEncode ⟨3, crm, 1⟩ ≠ 0xD500401F#32)
    (b : Bool) {s s' : State} (hs : SLow S₀ s s')
    (hbt1 : btiFault { s with regs := Register.SEE.set IsaWitness.Forms.System.Missing11.MsrImmediate.form.seeIndex s.regs } = false)
    (hbt2 : btiFault { s' with regs := Register.SEE.set IsaWitness.Forms.System.Missing11.MsrImmediate.form.seeIndex s'.regs } = false)
    (hTme1 : featureAt s.regs .FEAT_TME = false) (hTme2 : featureAt s'.regs .FEAT_TME = false)
    (hfeat1 : featureAt s.regs .FEAT_SSBS = true) (hfeat2 : featureAt s'.regs .FEAT_SSBS = true)
    (hregs :
      let v1 := Register.SEE.set IsaWitness.Forms.System.Missing11.MsrImmediate.form.seeIndex s.regs
      let v2 := Register.SEE.set IsaWitness.Forms.System.Missing11.MsrImmediate.form.seeIndex s'.regs
      Agree Lb.lab.pub
        { v1 with PSTATE := { v1.PSTATE with SSBS := BitVec.access crm 0 } }
        { v2 with PSTATE := { v2.PSTATE with SSBS := BitVec.access crm 0 } })
    (hpubMem : ∀ pa, Lb.lab.pubMem pa → S₀.lab.pubMem pa)
    (hinv1 :
      let v1 := Register.SEE.set IsaWitness.Forms.System.Missing11.MsrImmediate.form.seeIndex s.regs
      Lb.lab.inv { v1 with PSTATE := { v1.PSTATE with SSBS := BitVec.access crm 0 } })
    (hinv2 :
      let v2 := Register.SEE.set IsaWitness.Forms.System.Missing11.MsrImmediate.form.seeIndex s'.regs
      Lb.lab.inv { v2 with PSTATE := { v2.PSTATE with SSBS := BitVec.access crm 0 } })
    (hsinv1 :
      let v1 : State := { s with regs := Register.SEE.set IsaWitness.Forms.System.Missing11.MsrImmediate.form.seeIndex s.regs }
      Lb.sinv { skipState [4662, 4663] v1 with
        regs := { v1.regs with PSTATE := { v1.regs.PSTATE with SSBS := BitVec.access crm 0 } } })
    (hsinv2 :
      let v2 : State := { s' with regs := Register.SEE.set IsaWitness.Forms.System.Missing11.MsrImmediate.form.seeIndex s'.regs }
      Lb.sinv { skipState [4662, 4663] v2 with
        regs := { v2.regs with PSTATE := { v2.regs.PSTATE with SSBS := BitVec.access crm 0 } } }) :
    let y : IsaWitness.Forms.System.Missing11.MsrImmediate.Fields := ⟨⟨3, crm, 1⟩, hok⟩
    let p := IsaWitness.Forms.Impl.BtiStep.decodePrefix
      IsaWitness.Forms.System.Missing11.MsrImmediate.form.seeIndex []
      (IsaWitness.Forms.Impl.EodCases.eodW b (IsaWitness.Forms.System.Missing11.MsrImmediate.complete y))
    SPairAt eraseValue Se Lb (fun _ _ => True) p.run p.run s s' := by
  intro y p
  have hr1 := msr_imm_ssbs_run crm hok b s hbt1 hTme1 hfeat1
  have hr2 := msr_imm_ssbs_run crm hok b s' hbt2 hTme2 hfeat2
  unfold SPairAt
  rw [hr1, hr2]
  refine ⟨trivial, sameObs_of_events_eq (by simp [skipState, bumpState]) (by simp [skipState, bumpState]), ?_, hsinv1, hsinv2⟩
  refine ⟨hregs, by simp [skipState, bumpState, hs.1.choice], (by simp [skipState, bumpState, hs.1.occ]), fun pa hpa => by simp [skipState, bumpState]; exact hs.1.mem pa (hpubMem pa hpa), hinv1, hinv2⟩

/-- Two-run pairing for register `MSR DIT, Xt`: restores public `PSTATE.DIT` from `X[rt]`
with zero memory events (R2 LOW-2). -/
theorem spair_msr_dit_prog [IsaWitness.ModelIface.Step.StepFacts]
    {S₀ Se Lb : SLab} (rt : BitVec 5) (b : Bool) {s s' : State} (hs : SLow S₀ s s')
    (hbt1 : btiFault { s with regs := Register.SEE.set IsaWitness.Forms.System.Missing11.Msr.form.seeIndex s.regs } = false)
    (hbt2 : btiFault { s' with regs := Register.SEE.set IsaWitness.Forms.System.Missing11.Msr.form.seeIndex s'.regs } = false)
    (hTme1 : featureAt s.regs .FEAT_TME = false) (hTme2 : featureAt s'.regs .FEAT_TME = false)
    (hu1 : Debug.UserCtx s) (hu2 : Debug.UserCtx s')
    (hpmu : IsaWitness.Std.SysTable.pmuMaskSites
        (Register.SEE.set IsaWitness.Forms.System.Missing11.Msr.form.seeIndex s.regs) =
      IsaWitness.Std.SysTable.pmuMaskSites
        (Register.SEE.set IsaWitness.Forms.System.Missing11.Msr.form.seeIndex s'.regs))
    (hregs :
      let v1 := Register.SEE.set IsaWitness.Forms.System.Missing11.Msr.form.seeIndex s.regs
      let v2 := Register.SEE.set IsaWitness.Forms.System.Missing11.Msr.form.seeIndex s'.regs
      let d1 := BitVec.setWidth 1 (BitVec.join1 [BitVec.access (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 rt s.regs) 24])
      let d2 := BitVec.setWidth 1 (BitVec.join1 [BitVec.access (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 rt s'.regs) 24])
      Agree Lb.lab.pub
        { v1 with PSTATE := { v1.PSTATE with DIT := d1 } }
        { v2 with PSTATE := { v2.PSTATE with DIT := d2 } })
    (hpubMem : ∀ pa, Lb.lab.pubMem pa → S₀.lab.pubMem pa)
    (hinv1 :
      let v1 := Register.SEE.set IsaWitness.Forms.System.Missing11.Msr.form.seeIndex s.regs
      let d1 := BitVec.setWidth 1 (BitVec.join1 [BitVec.access (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 rt s.regs) 24])
      Lb.lab.inv { v1 with PSTATE := { v1.PSTATE with DIT := d1 } })
    (hinv2 :
      let v2 := Register.SEE.set IsaWitness.Forms.System.Missing11.Msr.form.seeIndex s'.regs
      let d2 := BitVec.setWidth 1 (BitVec.join1 [BitVec.access (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 rt s'.regs) 24])
      Lb.lab.inv { v2 with PSTATE := { v2.PSTATE with DIT := d2 } })
    (hsinv1 :
      let v1 : State := { s with regs := Register.SEE.set IsaWitness.Forms.System.Missing11.Msr.form.seeIndex s.regs }
      let d1 := BitVec.setWidth 1 (BitVec.join1 [BitVec.access (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 rt s.regs) 24])
      Lb.sinv { skipState ([2897] ++ IsaWitness.Std.SysTable.pmuMaskSites v1.regs ++ [2898, 2899]) v1 with
        regs := { v1.regs with PSTATE := { v1.regs.PSTATE with DIT := d1 } } })
    (hsinv2 :
      let v2 : State := { s' with regs := Register.SEE.set IsaWitness.Forms.System.Missing11.Msr.form.seeIndex s'.regs }
      let d2 := BitVec.setWidth 1 (BitVec.join1 [BitVec.access (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 rt s'.regs) 24])
      Lb.sinv { skipState ([2897] ++ IsaWitness.Std.SysTable.pmuMaskSites v2.regs ++ [2898, 2899]) v2 with
        regs := { v2.regs with PSTATE := { v2.regs.PSTATE with DIT := d2 } } }) :
    let p := IsaWitness.Forms.Impl.BtiStep.decodePrefix
      IsaWitness.Forms.System.Missing11.Msr.form.seeIndex []
      (IsaWitness.Forms.System.Missing11.Msr.body b ⟨1, 3, 4, 2, 5, rt⟩)
    SPairAt eraseValue Se Lb (fun _ _ => True) p.run p.run s s' := by
  intro p
  have hr1 := msr_dit_run rt b s hbt1 hTme1 hu1
  have hr2 := msr_dit_run rt b s' hbt2 hTme2 hu2
  unfold SPairAt
  rw [hr1, hr2]
  have hskip_events : ∀ (ks : List Nat) (u : State), (skipState ks u).events = u.events := fun ks => by
    induction ks with
    | nil => intro u; rfl
    | cons k ks ih => intro u; exact ih (bumpState k u)
  have hskip_choice : ∀ (ks : List Nat) (u : State), (skipState ks u).choiceState = u.choiceState := fun ks => by
    induction ks with
    | nil => intro u; rfl
    | cons k ks ih => intro u; exact ih (bumpState k u)
  have hskip_mem : ∀ (ks : List Nat) (u : State), (skipState ks u).mem = u.mem := fun ks => by
    induction ks with
    | nil => intro u; rfl
    | cons k ks ih => intro u; exact ih (bumpState k u)
  have hskip_occ : ∀ (ks : List Nat) (u1 u2 : State), u1.choiceOcc = u2.choiceOcc →
      (skipState ks u1).choiceOcc = (skipState ks u2).choiceOcc := fun ks => by
    induction ks with
    | nil => intro _ _ h; exact h
    | cons k ks ih =>
      intro u1 u2 h
      exact ih (bumpState k u1) (bumpState k u2) (by simp [bumpState, h])
  refine ⟨trivial, sameObs_of_events_eq (hskip_events _ _) (hskip_events _ _), ?_, hsinv1, hsinv2⟩
  refine ⟨hregs, by rw [hskip_choice, hskip_choice]; exact hs.1.choice, ?_, ?_, hinv1, hinv2⟩
  · rw [← hpmu]
    exact hskip_occ _ _ _ hs.1.occ
  · intro pa hpa
    rw [hskip_mem, hskip_mem]
    exact hs.1.mem pa (hpubMem pa hpa)

/-! ## 5. Class 4: Public-address memory loads and value-erased stores -/

/-- Generic two-run pairing for a public-address memory load: identical event list appended
(walk reads + explicit `.memRead` at identical `va`/`pa`/`size`/`kind`), memory unchanged. -/
theorem spair_mem_load {S₀ Se Lb : SLab} {real : Type} [SailReal real]
    (pc : Int) (w : BitVec 32) {s s' t t' : State} (hs : SLow S₀ s s')
    (hr1 : (__DecodeA64 (real := real) pc w : SailM Unit) s = .ok () t)
    (hr2 : (__DecodeA64 (real := real) pc w : SailM Unit) s' = .ok () t')
    (hm1 : t.mem = s.mem) (hm2 : t'.mem = s'.mem)
    (hobs : SameObs eraseValue s t s' t')
    (hcs1 : t.choiceState = s.choiceState) (hcs2 : t'.choiceState = s'.choiceState)
    (hocc : t.choiceOcc = t'.choiceOcc)
    (hregs : Agree Lb.lab.pub t.regs t'.regs)
    (hpubMem : ∀ pa, Lb.lab.pubMem pa → S₀.lab.pubMem pa)
    (hinv1 : Lb.lab.inv t.regs) (hinv2 : Lb.lab.inv t'.regs)
    (hsinv1 : Lb.sinv t) (hsinv2 : Lb.sinv t') :
    SPairAt eraseValue Se Lb (fun _ _ => True)
      (__DecodeA64 (real := real) pc w) (__DecodeA64 (real := real) pc w) s s' := by
  unfold SPairAt
  rw [hr1, hr2]
  refine ⟨trivial, hobs, ?_, hsinv1, hsinv2⟩
  refine ⟨hregs, ?_, hocc, ?_, hinv1, hinv2⟩
  · rw [hcs1, hcs2]; exact hs.1.choice
  · intro pa hpa
    rw [hm1, hm2]
    exact hs.1.mem pa (hpubMem pa hpa)

/-- Generic two-run pairing for a public-address memory store (including post-index `STP`):
erased write event matches (`SameObs eraseValue`), and public memory bytes are preserved. -/
theorem spair_mem_store {S₀ Se Lb : SLab} {real : Type} [SailReal real]
    (pc : Int) (w : BitVec 32) {s s' t t' : State} (hs : SLow S₀ s s')
    (hr1 : (__DecodeA64 (real := real) pc w : SailM Unit) s = .ok () t)
    (hr2 : (__DecodeA64 (real := real) pc w : SailM Unit) s' = .ok () t')
    (hobs : SameObs eraseValue s t s' t')
    (hcs1 : t.choiceState = s.choiceState) (hcs2 : t'.choiceState = s'.choiceState)
    (hocc : t.choiceOcc = t'.choiceOcc)
    (hregs : Agree Lb.lab.pub t.regs t'.regs)
    (hmem : ∀ pa, Lb.lab.pubMem pa → t.mem.get? pa = t'.mem.get? pa)
    (hinv1 : Lb.lab.inv t.regs) (hinv2 : Lb.lab.inv t'.regs)
    (hsinv1 : Lb.sinv t) (hsinv2 : Lb.sinv t') :
    SPairAt eraseValue Se Lb (fun _ _ => True)
      (__DecodeA64 (real := real) pc w) (__DecodeA64 (real := real) pc w) s s' := by
  unfold SPairAt
  rw [hr1, hr2]
  refine ⟨trivial, hobs, ?_, hsinv1, hsinv2⟩
  refine ⟨hregs, ?_, hocc, hmem, hinv1, hinv2⟩
  rw [hcs1, hcs2]; exact hs.1.choice

/-! ## 6. Composable function-level `CT0FnCert` across all 4 kernel function classes -/

/-- A function-level CT0 + CT1 certificate over `UserCycle Rat fullInventory` with value-erased
observations `eraseValue`: bundles a `LockstepCert` from `S₀` to `S₁` with a multi-function
`CT1KernelCert fns` covering the function and all its transitive callees. -/
structure CT0FnCert (fns : List Listing.Text) (S₀ S₁ : SLab) where
  ct1 : CT1KernelCert fns
  lock : LockstepCert Rat fullInventory eraseValue S₀ S₁

/-- Extract canonical `CT1KernelCert fns ∧ CT0ClaimV` from any `CT0FnCert`. -/
theorem CT0FnCert.toCT1AndCT0ClaimV {fns : List Listing.Text} {S₀ S₁ : SLab}
    (c : CT0FnCert fns S₀ S₁) :
    CT1KernelCert fns ∧ CT0ClaimV Rat fullInventory eraseValue c.lock.sched c.lock.steps :=
  c.lock.toCT1KernelAndCT0ClaimV c.ct1

/-- Class 1 (straight-line leaf): compose `n` consecutive 1-step `LockstepCert`s with a single
listing's `CT1ListingSpec`. -/
def CT0FnCert.straightLeaf {t : Listing.Text} (hct1 : CT1ListingSpec t)
    (S : Nat → SLab) (n : Nat)
    (hsteps : ∀ i : Nat, i < n → LockstepCert Rat fullInventory eraseValue (S i) (S (i + 1))) :
    CT0FnCert [t] (S 0) (S n) where
  ct1 := ⟨fun _ ht => by cases List.mem_singleton.mp ht; exact hct1⟩
  lock := LockstepCert.chain S n hsteps

/-- Class 2 (acyclic call-DAG composition): compose caller prefix + callee `CT0FnCert` + caller
suffix, merging their `CT1KernelCert` function lists. -/
def CT0FnCert.callDag {fns₁ fns₂ : List Listing.Text} {S₀ S₁ S₂ S₃ : SLab}
    (hct1Caller : CT1KernelCert fns₁)
    (hPre : LockstepCert Rat fullInventory eraseValue S₀ S₁)
    (hCallee : CT0FnCert fns₂ S₁ S₂)
    (hPost : LockstepCert Rat fullInventory eraseValue S₂ S₃) :
    CT0FnCert (fns₁ ++ fns₂) S₀ S₃ where
  ct1 := ⟨fun t ht => by
    rcases List.mem_append.mp ht with h1 | h2
    · exact hct1Caller.allSpec t h1
    · exact hCallee.ct1.allSpec t h2⟩
  lock := LockstepCert.call hPre hCallee.lock hPost

/-- Class 3 (serial do-while public-trip-count loop): compose `N` back-edge iterations + 1 exit
iteration with a `CT1KernelCert`. -/
def CT0FnCert.dowhile {fns : List Listing.Text} (hct1 : CT1KernelCert fns)
    (S : Nat → SLab) (SExit : SLab) (N : Nat)
    (hBack : ∀ k : Nat, k < N → LockstepCert Rat fullInventory eraseValue (S (k + 1)) (S k))
    (hExit : LockstepCert Rat fullInventory eraseValue (S 0) SExit) :
    CT0FnCert fns (S N) SExit where
  ct1 := hct1
  lock := LockstepCert.dowhile S SExit N hBack hExit

/-- Class 4 (system-instruction envelope): compose DIT/SSBS/SB prologue + inner `CT0FnCert` +
zeroing-loop + DIT/SSBS/SB epilogue into the top-level kernel `CT0FnCert`. -/
def CT0FnCert.envelope {fnsEnv fnsInner : List Listing.Text} {S₀ S₁ S₂ S₃ S₄ : SLab}
    (hct1Env : CT1KernelCert fnsEnv)
    (hPrologue : LockstepCert Rat fullInventory eraseValue S₀ S₁)
    (hInner : CT0FnCert fnsInner S₁ S₂)
    (hZeroLoop : LockstepCert Rat fullInventory eraseValue S₂ S₃)
    (hEpilogue : LockstepCert Rat fullInventory eraseValue S₃ S₄) :
    CT0FnCert (fnsEnv ++ fnsInner) S₀ S₄ where
  ct1 := ⟨fun t ht => by
    rcases List.mem_append.mp ht with h1 | h2
    · exact hct1Env.allSpec t h1
    · exact hInner.ct1.allSpec t h2⟩
  lock := ((hPrologue.seq hInner.lock).seq hZeroLoop).seq hEpilogue

end CertiFFI.Card.Walk.CT0Step
end
