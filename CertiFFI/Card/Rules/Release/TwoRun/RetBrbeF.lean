/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.RetBrbeFDefs
public import CertiFFI.Card.Rules.Release.TwoRun.RetWordP
public import CertiFFI.Card.Rules.Release.TwoRun.RetFrameKeep

/-!
# `Release.TwoRun.RetBrbeF`: RET's decode pair with BRBE absent, not off (D2049 (2), option (b))

`RetOff` pairs RET's branch-profiling calls at `ProfOffInv = ProfInv ∧ SpeOffR ∧ BrbeOffR`.
`BrbeOffR` includes `MDCR_EL3.SBRBE = 0`, a register value no chip or OS premise fixes. This file
pairs RET at `ProfOffInvF = ProfInv ∧ SpeOffR ∧ featureAt FEAT_BRBE = false` instead. The chip
premise `CycleInterruptEntryConfig` (via `EntryLivenessConfig`) gives `FEAT_BRBE = false`.

The guard is the model's. `BranchTo`'s profiling tail calls `BRBEBranch` only under
`HaveBRBExt () && <branch kind>` (`ArmFull/Fn/M0240.lean:160-168`), and `HaveBRBExt () =
IsFeatureImplemented FEAT_BRBE` (`ArmFull/Fn/M0144.lean:647-648`). The form inventory states that
tail as `Forms.Branch.profileTarget`: `testRegs (featureAt · .FEAT_BRBE && recordsBranch kind)`
around the `brbeBranch` call (`Forms/Common/Data1.lean`). Under `FEAT_BRBE = false` that test is
false in both runs (`QuietPBS.testF`), so the `BRBEBranch` call is never reached and needs no
pairing, whatever `SBRBE` holds.

* `QuietPBS`: `QuietPB` whose profiling calls are only `SPEBranch` (`SpeProf`).
* `pair_quietPBS`: `pair_quietPB` from the SPE pairing `SpeProfilePair` alone.
* `speProfilePair_off`: `SpeProfilePair` from `SpeOffR` (the SPE half of
  `branchProfilePair_profOff`).
* `quietPBS_profileTarget`: the BRBE test is false (`testF`) under `FEAT_BRBE = false`.
  `not_quietPBS_profileTarget` is the plant: with one invariant state where `FEAT_BRBE = true`,
  no `QuietPBS` derivation of a RET tail exists, so the guard is load-bearing.
* `sret_decode_pair_offPF`, `ret_decodeExecute_spair_offSRPF`, `retWord_spairPF`: the RET pairs
  of `RetPrecise`/`RetWordP` at `ProfOffInvF`, with the closure record `RetStepInvF`.
* `RetStepInvF.of_parts`: `RetStepInv.of_parts` with `featureAt FEAT_BRBE = false` in place of
  `BrbeOffR`.

Add-only: the `BrbeOffR` route is unchanged.
-/

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.RetBrbeF
open CertiFFI.Card.Rules.Release.Export
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Step.TwoRun.ProfileOff
open IsaWitness.Std.UserView.SpeQuery (speReads)
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
open IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormsStep.BranchGcs
set_option autoImplicit false

section rules
variable {er : Event → Event} [A : Facts]

/-- `pair_quietPB` for `QuietPBS`, from the SPE pairing alone. -/
theorem pair_quietPBS {L : Lab} {R W : List Loc}
    (hR : ∀ l ∈ R, l ∈ L.pub)
    (hclosed : ∀ l ∈ L.pub, ∀ w ∈ W, w.overlaps l = true → w = l)
    (hinv : ∀ (g : Regs → Regs) (fp : Footprint), fp.Frames g → (∀ w ∈ fp, w ∈ W) →
      ∀ r, L.inv r → L.inv (g r))
    (hcall : SpeProfilePair er L) :
    ∀ {p : Prog}, p.Reads R → p.FramesOK → p.Writes W → QuietPBS L.inv p →
      ProgPair er L L L p p := by
  have ag : ∀ {s s' : State}, Low L s s' → Agree R s.regs s'.regs :=
    fun h l hl => h.regs l (hR l hl)
  intro p hr
  induction hr with
  | done => intro _ _ _; exact pair_done (Lab.Le.refl _)
  | @setRegs g fp k hg _ ih =>
    intro hf hw hq
    cases hf with | setRegs fr hk =>
    cases hw with | setRegs hsub hk' =>
    cases hq with | setRegs hk'' =>
    refine pair_setRegs (low_setRegs_pub fr fr
      (fun s s' h => hg s s' s.regs s'.regs (ag h) (ag h)) (fun l hl => ?_) (fun _ h => h)
      (fun s h => hinv _ _ (fr s) hsub _ h) (fun s h => hinv _ _ (fr s) hsub _ h))
      (ih hk hk' hk'')
    by_cases ho : ∃ w ∈ fp, w.overlaps l = true
    · obtain ⟨w, hw, hov⟩ := ho
      left
      rw [← hclosed l hl w (hsub w hw) hov]
      exact hw
    · right
      refine ⟨hl, fun w hw => ?_⟩
      cases h : w.overlaps l
      · rfl
      · exact absurd ⟨w, hw, h⟩ ho
  | bump _ ih =>
    intro hf hw hq
    cases hf with | bump hk =>
    cases hw with | bump hk' =>
    cases hq with | bump hk'' =>
    exact pair_bump (ih hk hk' hk'')
  | skip hks _ ih =>
    intro hf hw hq
    cases hf with | skip hk =>
    cases hw with | skip hk' =>
    cases hq with | skip hk'' =>
    exact pair_skip (fun s s' h => hks _ _ (ag h)) (ih hk hk' hk'')
  | peek hfv _ ih =>
    intro hf hw hq
    cases hf with | peek hk =>
    cases hw with | peek hk' =>
    cases hq with | peek hk'' =>
    exact pair_peek (V := Eq) (fun s s' h => hfv _ _ (ag h))
      (fun a b hab => by subst hab; exact ih a (hk a) (hk' a) (hk'' a))
  | choose _ ih =>
    intro hf hw hq
    cases hf with | choose hk =>
    cases hw with | choose hk' =>
    cases hq with
    | chooseBits hk'' =>
      exact pair_choose (fun l s s' h => pair_undefBits _ l h)
        (fun v => ih v (hk v) (hk' v) (hk'' v))
  | @test c t e hcv _ _ iht ihe =>
    intro hf hw hq
    cases hf with | test hft hfe =>
    cases hw with | test hwt hwe =>
    cases hq with
    | test hqt hqe =>
      exact pair_test (fun s s' h => hcv s s' (ag h)) (iht hft hwt hqt) (ihe hfe hwe hqe)
    | testF hc hqe => exact pair_test_false hc hc (ihe hfe hwe hqe)
    | testT hc hqt =>
      intro s s' h
      show PairAt er L L _ (if c s then t.run else e.run) (if c s' then t.run else e.run) s s'
      rw [hc s h.inv, hc s' h.inv']
      exact iht hft hwt hqt s s' h
  | @call α c k hcv _ ih =>
    intro hf hw hq
    cases hf with | call hk =>
    cases hw with | call hk' =>
    cases hq with | profile hbr hk'' =>
    refine pair_call (V := Eq) (fun s s' h => ?_)
      (fun a b hab => by subst hab; exact ih a (hk a) (hk' a) (hk'' a))
    rw [← hcv s s' (ag h)]
    exact hcall (c s) (hbr s) s s' h
  | raise hev =>
    intro _ _ _
    exact pair_raise (fun s s' h => hev s s' (ag h)) (Lab.Le.refl _)

end rules

section quiet
variable {I : Regs → Prop} (hB : ∀ r, I r → featureAt r .FEAT_BRBE = false)
include hB

/-- RET's profiling tail with BRBE absent: the BRBE test is false, the SPE call remains. -/
theorem quietPBS_profileTarget (target address : BitVec 64)
    (kind : IsaWitness.ModelIface.Model.BranchType) (conditional : Bool) :
    QuietPBS I (Impl.Forms.Branch.profileTarget target address kind conditional) :=
  .testF (fun s h => show (featureAt s.regs .FEAT_BRBE && _) = false by rw [hB _ h]; rfl)
    (.test (.profile (fun _ => rfl) fun _ => .setRegs .done) (.setRegs .done))

theorem quietPBS_branchProg (target : BitVec 64) (kind : IsaWitness.ModelIface.Model.BranchType)
    (conditional : Bool) :
    QuietPBS I (Impl.Forms.Branch.branchProg target kind conditional) :=
  .setRegs (.skip (.peek fun _ => quietPBS_profileTarget hB _ _ _ _))

end quiet

/-- **Plant.** The BRBE guard is load-bearing: if one invariant state has `FEAT_BRBE`, no
`QuietPBS` derivation of a taken RET tail exists. Its BRBE test is not false there, and the call
behind it is `BRBEBranch`, not an SPE call. -/
theorem not_quietPBS_profileTarget {I : Regs → Prop} (s : State) (hs : I s.regs)
    (hb : featureAt s.regs .FEAT_BRBE = true) (target address : BitVec 64) (conditional : Bool) :
    ¬ QuietPBS I (Impl.Forms.Branch.profileTarget target address .BranchType_RET conditional) := by
  intro h
  dsimp only [Impl.Forms.Branch.profileTarget, IsaWitness.Std.SimdAccess.testRegs,
    Impl.SimdAccess.testRegs] at h
  cases h with
  | test ht _ => cases ht with | profile hc _ => exact absurd (hc s) Bool.false_ne_true
  | testF hc _ =>
    have := hc s hs
    simp only [hb, Bool.true_and] at this
    exact absurd this (by decide)
  | testT _ ht => cases ht with | profile hc _ => exact absurd (hc s) Bool.false_ne_true

section frames
variable [A : Facts] [IsaWitness.ModelIface.Step.StepFacts]

/-- `ProfOffInvF` is kept by a register write whose footprint misses `PSTATE.BTYPE`,
`FeatureImpl` and `speReads`. -/
theorem profOffInvF_frames {fp : Footprint} {g : Regs → Regs} (fr : fp.Frames g)
    (hb : ∀ w ∈ fp, w.overlaps (.pstate .BTYPE) = false)
    (hf : ∀ w ∈ fp, w.overlaps (.field .FeatureImpl) = false)
    (hs : ∀ w ∈ fp, ∀ l ∈ speReads, w.overlaps l = false) {r : Regs} (h : ProfOffInvF r) :
    ProfOffInvF (g r) :=
  have ef := A.agree_of_frames fr hf r
  ⟨profInv_frames fr hb hf h.1,
    speOffR_agree h.2.1 fun l hl =>
      A.agree_of_frames fr (fun w hw => hs w hw l hl) r l (List.mem_singleton_self l),
    (Impl.FeatureGate.feature_agree _ ef (List.mem_singleton_self _)) ▸ h.2.2⟩

variable [ra : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]

/-- `ProfOffInvF` survives `CycleAmbient`-only changes. -/
theorem profOffInvF_amb {r r' : Regs} (hi : ProfOffInvF r)
    (h : Footprint.restore CycleAmbient r r' = r) : ProfOffInvF r' := by
  have hb := agree_of_restoreAmb h (l := .pstate .BTYPE) (by decide)
  have hf := agree_of_restoreAmb h (l := .field .FeatureImpl) (by decide)
  have hbt : r.PSTATE.BTYPE = r'.PSTATE.BTYPE :=
    IsaWitness.Std.SimdAccess.agree_pstateField hb .BTYPE (List.mem_singleton_self _)
  have hfe := fun f => Impl.FeatureGate.feature_agree f hf (List.mem_singleton_self _)
  exact ⟨⟨hbt ▸ hi.1.1, (hfe _) ▸ hi.1.2⟩,
    speOffR_agree hi.2.1 (agree_list_of_restoreAmb h (by decide)), (hfe _) ▸ hi.2.2⟩

variable {er : Event → Event} [IsaWitness.ModelIface.ModelFacts.ForArch]

set_option maxRecDepth 8000 in
/-- The SPE call is two-run related at every label whose invariant implies `SpeOffR` and survives
`CycleAmbient` changes (the SPE half of `branchProfilePair_profOff`). -/
theorem speProfilePair_off {L : Lab} (hI : ∀ r, L.inv r → SpeOffR r)
    (hspe : ∀ l ∈ speReads, l ∈ L.pub) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ L.pub)
    (hamb : ∀ l ∈ L.pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (hinv : ∀ r r', L.inv r → Footprint.restore CycleAmbient r r' = r → L.inv r') :
    SpeProfilePair er L := by
  intro α c hc
  cases c with
  | profile op =>
    cases op with
    | speBranch tg bt cd tk =>
      exact quiet_pairM (fun s h => speBranch_quietR s (hI _ h) tg bt cd tk) hamb hinv
        fun s s' t t' h e e' => (speBranch_occ (hI _ h.inv) (hI _ h.inv')
          (fun l hl => h.regs l (hspe l hl)) (IsaWitness.Std.agree_b64 h.regs .PMSIDR_EL1 hpm)
          h.choice h.occ
          tg bt cd tk e e').2
    | _ => exact absurd hc Bool.false_ne_true
  | _ => exact absurd hc Bool.false_ne_true

end frames

section precise
variable {er : Event → Event} [A : Facts] {L : Lab} (hI : ∀ r, L.inv r → ProfInv r)
    (hB : ∀ r, L.inv r → featureAt r .FEAT_BRBE = false)
    (hclosed : ∀ l ∈ L.pub, ∀ w ∈ retWritesP, w.overlaps l = true → w = l)
    (hinv : ∀ (g : Regs → Regs) (fp : Footprint), fp.Frames g → (∀ w ∈ fp, w ∈ retWritesP) →
      ∀ r, L.inv r → L.inv (g r))
    (hcall : SpeProfilePair er L)
    (hbr : ∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ L.pub)
include hI hB hclosed hinv hcall hbr

/-- RET's target check, the GCS gate off and BRBE absent in both runs. -/
theorem targetCheck_pairF (target : BitVec 64) :
    ProgPair er L L L (Impl.Forms.Branch.Return.targetCheck target)
      (Impl.Forms.Branch.Return.targetCheck target) :=
  pair_skip (fun s s' h => by
      rw [RetPrecise.gcsPushSites_off (hI _ h.inv).2, RetPrecise.gcsPushSites_off (hI _ h.inv').2])
    (pair_test_false (fun s h => gcsPushAt_off (hI _ h).2)
      (fun s h => gcsPushAt_off (hI _ h).2)
      (pair_quietPBS hbr hclosed hinv hcall (RetPrecise.tail_reads target)
        (RetPrecise.tail_frames target) (RetPrecise.tail_writes target)
        (.setRegs (quietPBS_branchProg hB _ _ _))))

/-- RET's program, `Rn` public, BRBE absent. -/
theorem program_pairF (rn : BitVec 5)
    (hrn : ∀ hn : rn.toNat < 31, Loc.gpr ⟨rn.toNat, hn⟩ ∈ L.pub) :
    ProgPair er L L L (Impl.Forms.Branch.Return.program rn)
      (Impl.Forms.Branch.Return.program rn) :=
  pair_bump (pair_peek (V := Eq)
    (fun s s' h => by
      unfold Impl.Forms.Branch.Compare.gprValue
      split
      · rename_i hn
        exact IsaWitness.Std.agree_gpr h.regs ⟨rn.toNat, hn⟩ (hrn hn)
      · rfl)
    (fun a b hab => by
      subst hab
      exact targetCheck_pairF hI hB hclosed hinv hcall hbr a))
end precise

section decode
variable {er : Event → Event} [A : Facts]
variable [ra : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
variable [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.ModelFacts.ForArch]

/-- RET at `⟨pub, pubMem, ProfOffInvF⟩`: `sret_decode_pair_offP` with BRBE absent in place of
`BrbeOffR`. -/
theorem sret_decode_pair_offPF (hstep : Impl.Forms.Branch.RET.data.Step)
    {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    (x : Impl.Forms.Branch.RET.data.Fields)
    (hrn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub)
    (hbr : ∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ pub)
    (hspe : ∀ l ∈ speReads, l ∈ pub) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ pub)
    (hamb : ∀ l ∈ pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (real : Type) [SailReal real] (pc : Int)
    (hok : ∀ s t, UserReady Impl.Forms.Branch.RET.form s → sinv s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .ok () t → sinv t)
    (herr : ∀ s e t, UserReady Impl.Forms.Branch.RET.form s → sinv s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .error e t → sinv t)
    {s s' : State} (hu : UserReady Impl.Forms.Branch.RET.form s)
    (hu' : UserReady Impl.Forms.Branch.RET.form s')
    (hs : SLow ⟨{ pub := pub, pubMem := pubMem, inv := ProfOffInvF }, sinv⟩ s s') :
    SPairAt er ⟨{ pub := pub, pubMem := pubMem, inv := ProfOffInvF }, sinv⟩
      ⟨{ pub := pub, pubMem := pubMem, inv := ProfOffInvF }, sinv⟩ (fun _ _ => True)
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x)) s s' :=
  have hw : ∀ w ∈ retWritesP, isVlow w = false := by decide
  have hwb : ∀ w ∈ retWritesP,
      w.overlaps (.pstate .BTYPE) = false ∧ w.overlaps (.field .FeatureImpl) = false := by decide
  have hws : ∀ w ∈ retWritesP, ∀ l ∈ speReads, w.overlaps l = false := by decide
  have hcl := closed_of_noVlow hvl hw
  have hinvW : ∀ (g : Regs → Regs) (fp : Footprint), fp.Frames g → (∀ w ∈ fp, w ∈ retWritesP) →
      ∀ r, ProfOffInvF r → ProfOffInvF (g r) := fun _ _ fr hsub _ h =>
    profOffInvF_frames fr (fun w hm => (hwb w (hsub w hm)).1)
      (fun w hm => (hwb w (hsub w hm)).2) (fun w hm => hws w (hsub w hm)) h
  have hsee : ∀ l ∈ pub, l ∈ IsaWitness.Std.BtiStep.seeFootprint ∨
      (l ∈ pub ∧ ∀ w ∈ IsaWitness.Std.BtiStep.seeFootprint, w.overlaps l = false) := fun l hl => by
    cases ho : (Loc.bInt .SEE).overlaps l
    · exact .inr ⟨hl, fun w hw => by
        simp only [IsaWitness.Std.BtiStep.seeFootprint, List.mem_singleton] at hw
        subst hw; exact ho⟩
    · exact .inl (by rw [← hcl l hl _ see_mem_writes ho]; exact List.mem_singleton_self _)
  have hseeI : ∀ (see : Int) r, ProfOffInvF r → ProfOffInvF (Register.SEE.set see r) :=
    fun _ _ h =>
      profOffInvF_frames (IsaWitness.Std.BtiStep.see_frames _) (by decide) (by decide)
        (by decide) h
  SPairAt.ofPairAt
    (decode_pair Impl.Forms.Branch.RET.data rfl hstep
      (Export.covers Impl.Forms.Branch.RET.form Impl.Forms.Branch.RET.data rfl)
      (btiCases_ctx _ _ _ hf) real x
      (fun c hc => pair_btiCases (L := ⟨pub, pubMem, ProfOffInvF⟩) Impl.Forms.Branch.RET.exec
        Impl.Forms.Branch.RET.form.seeIndex [4009] hsee (hseeI _)
        (fun (r : Regs) (h : ProfOffInvF r) => profInv_noBti h.1) x
        (program_pairF (L := ⟨pub, pubMem, ProfOffInvF⟩)
          (fun (r : Regs) (h : ProfOffInvF r) => h.1) (fun (r : Regs) (h : ProfOffInvF r) => h.2.2)
          hcl hinvW
          (speProfilePair_off (L := ⟨pub, pubMem, ProfOffInvF⟩)
            (fun (r : Regs) (h : ProfOffInvF r) => h.2.1) hspe hpm
            hamb (fun _ _ h hr => profOffInvF_amb h hr)) hbr x.Rn hrn) c hc real)
      pc hu hu' hs.1)
    (fun _ t h => hok s t hu hs.2.1 h)
    (fun _ t' h => hok s' t' hu' hs.2.2 h)
    (fun e t h => herr s e t hu hs.2.1 h)
    (fun e' t' h => herr s' e' t' hu' hs.2.2 h)
end decode

/-! ## The closure record and E-ret with BRBE absent -/

section word
variable {I : State → Prop}

/-- `UserReady RET` at a record state with `SEE = -1`. -/
theorem RetStepInvF.userReady (hI : RetStepInvF I) {s : State} (h : I s)
    (hs : Register.SEE.get s.regs = -1) : UserReady Impl.Forms.Branch.RET.form s := by
  have u := (hI.ready s h).user
  exact ⟨u.el0, u.aarch64, u.aa64el0, hs ▸ (by decide), (fun k hk => nomatch hk),
    u.noAArch32Above, hI.impl s h, u.securityEncoding, hI.census s h⟩

/-- `haltedAt` is off at a record state. -/
theorem RetStepInvF.halt [IsaWitness.ModelIface.Step.StepFacts] (hI : RetStepInvF I) :
    ∀ s, I s → haltedAt s.regs = false :=
  fun s h => IsaWitness.ModelIface.Step.Export.TwoRunHaltedOff.haltedAt_false_of_debugOff
    (hI.ready s h).off

/-- The record from card-level parts: `RetStepInv.of_parts` with `FEAT_BRBE = false` in place of
`BrbeOffR`. -/
theorem RetStepInvF.of_parts [IsaWitness.ModelIface.Step.StepFacts]
    (hkeep : ∀ s t, I s → RetWord.RetFrame s t → I t)
    (off : ∀ s, I s → Debug.Off s) (user : ∀ s, I s → Debug.UserCtx s)
    (emu : ∀ s, I s → EmulatorTerminationOff s.regs) (edesr : ∀ s, I s → EdesrZero s.regs)
    (btt : ∀ s, I s → IsaWitness.Std.UserView.BttNotReset s.regs)
    (prof : ∀ s, I s → ProfInv s.regs)
    (brbe : ∀ s, I s → featureAt s.regs .FEAT_BRBE = false)
    (impl : ∀ s, I s → ImplementationParametersWellFormed s.regs)
    (census : ∀ s, I s → CensusReady s.regs) : RetStepInvF I :=
  ⟨hkeep, fun s h => ⟨off s h, user s h, ⟨emu s h, edesr s h⟩, btt s h⟩,
    fun s h => ⟨prof s h, speOffR_of_answers (off s h).speOff, brbe s h⟩, impl, census⟩

variable {er : Event → Event} {real : Type} [SailReal real] [SailReal.Laws real]
variable [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.ModelFacts.ForArch]
variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]

omit [SailReal.Laws real]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts] in
/-- `RetWord.ret_decodeExecute_spair_offSRP` at `ProfOffInvF`. -/
theorem ret_decodeExecute_spair_offSRPF {pub : List Loc} {pubMem : Nat → Prop}
    {I R : State → Prop} {I' : Regs → Prop}
    (hI : ∀ s, I s → ProfOffInvF s.regs) (hI' : ∀ s, I s → I' s.regs)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    (x : Impl.Forms.Branch.RET.data.Fields)
    (hrn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub)
    (hbr : ∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ pub)
    (hspe : ∀ l ∈ speReads, l ∈ pub) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ pub)
    (hamb : ∀ l ∈ pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (hhalt : ∀ s, I s → haltedAt s.regs = false)
    (hready : ∀ s, I s → R s → UserReady Impl.Forms.Branch.RET.form s)
    (hok : ∀ (pc : Int) s t, UserReady Impl.Forms.Branch.RET.form s → I s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .ok () t → I t)
    (herr : ∀ (pc : Int) s e t, UserReady Impl.Forms.Branch.RET.form s → I s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .error e t → I t)
    (hnoerr : ∀ (pc : Int) s e t, I s → R s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .error e t → False) :
    SPairM er ⟨⟨pub, pubMem, I'⟩, fun s => I s ∧ R s⟩
      ⟨⟨pub, pubMem, I'⟩, fun s => I s ∧ R s⟩
      ⟨⟨pub, pubMem, I'⟩, I⟩ Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x)) :=
  SPairM.mono (SLab.le_invSwap fun s h => hI s h.1) (SLab.le_invSwap fun s h => hI' s h.1)
    (SLab.le_invSwap hI') (fun _ _ h => h)
    (decodeExecute_spair_of_srule_R Impl.Forms.Branch.RET.data.encode x hpc hready hhalt
      hnoerr fun pc _ _ hu hu' hs =>
        sret_decode_pair_offPF IsaWitness.Release.FormsStep.BranchGcs.step_ret_form hf hvl x hrn hbr hspe hpm hamb real pc (hok pc)
          (herr pc) hu hu' hs)

/-- **E-ret with BRBE absent**: `RetWord.retWord_spairP` from `RetStepInvF`. -/
theorem retWord_spairPF {P : List Loc} {pubMem : Nat → Prop} {R : State → Prop}
    (x : Impl.Forms.Branch.RET.data.Fields) (hI : RetStepInvF I)
    (hR : ∀ s, R s → Register.SEE.get s.regs = -1)
    (hf : Loc.field .FeatureImpl ∈ P) (hpc : Loc.field ._PC ∈ P)
    (hvl : ∀ l ∈ P, isVlow l = false)
    (hrn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ P)
    (hbr : ∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ P)
    (hspe : ∀ l ∈ speReads, l ∈ P) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ P)
    (hamb : ∀ l ∈ P, ∀ w ∈ CycleAmbient, w.overlaps l = false) :
    SPairM er ⟨aluLab P pubMem, fun s => I s ∧ R s⟩ ⟨aluLab P pubMem, fun s => I s ∧ R s⟩
      ⟨aluLab P pubMem, I⟩ Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x))
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x)) :=
  have hbf : ∀ s, I s → ∀ s2 : State, s2.regs =
      Register.SEE.set Impl.Forms.Branch.RET.form.seeIndex s.regs → btiFault s2 = false :=
    fun s h => btiFault_of_btype (hI.prof s h).1.1
  ret_decodeExecute_spair_offSRPF (er := er) (real := real)
    (pubMem := pubMem) (R := R) (I' := NoBti) (fun s h => hI.prof s h)
    (fun s h => profInv_noBti (hI.prof s h).1) hf hpc hvl x hrn hbr hspe hpm hamb hI.halt
    (fun s h hr => hI.userReady h (hR s hr))
    (fun pc s t hu h hd => hI.keep s t h
      (RetWord.ret_decode_run_flat x pc hu (hbf s h) (hI.ready s h) (hI.prof s h).1.2 hd))
    (fun pc s e t hu h he => by
      obtain ⟨t', ht⟩ := ret_decode_ok_ready x pc hu (hbf s h) (hI.ready s h) (hI.prof s h).1.2
      rw [ht] at he; cases he)
    (fun pc s e t h hr he => by
      obtain ⟨t', ht⟩ := ret_decode_ok_ready x pc
        (hI.userReady h (hR s hr)) (hbf s h) (hI.ready s h) (hI.prof s h).1.2
      rw [ht] at he; cases he)

end word

end CertiFFI.Card.Rules.Release.TwoRun.RetBrbeF
