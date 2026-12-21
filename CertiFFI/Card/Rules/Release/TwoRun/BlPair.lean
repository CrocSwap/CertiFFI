/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.RetBrbeF
public import CertiFFI.Card.Rules.Release.Export.KitBranchStep

/-! Branch-with-link pairing with guarded control stack and branch recording absent. -/
@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.BlPair
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.RetBrbeF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.ModelIface.Step.TwoRun.ProfileOff
open IsaWitness.Std.UserView.SpeQuery (speReads)
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
open IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormsStep.BranchGcs
open Impl.Forms.Branch
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

local notation "R" => (Loc.field RField._PC :: Impl.Forms.Branch.branchReads)

theorem pcEq {r t : Regs} (h : Agree R r t) : r._PC = t._PC := by
  have e := congrArg (fun q : Regs => q._PC) (h (.field ._PC) (by simp))
  exact e

theorem linkReads (x : BitVec 26) : (BL.linkAndBranch x).Reads R := by
  have sub {r t : Regs} (h : Agree R r t) : Agree Impl.Forms.Branch.branchReads r t :=
    fun l hl => h l (List.mem_cons_of_mem _ hl)
  refine .peek (fun r t h => by simp only [BL.returnAddress,pcEq h]) fun a =>
    .setRegs ?_ (.peek (fun r t h => by simp only [BL.target,pcEq h]) fun v => ?_)
  · intro s t r u _ _ l hl
    obtain rfl := List.mem_singleton.mp hl
    simp [Loc.copy, Register.R30]
    ext i hi : 1
    simp [Vector.getElem_set, show (30 : Fin 31).val = 30 from rfl]
  have q := RetPrecise.tail_reads v
  unfold Return.tail branchProg at q
  cases q with | setRegs _ q =>
  cases q with | setRegs _ q =>
  cases q with | skip hs q =>
  cases q with | peek hp q =>
  refine .setRegs ?_ (.skip (fun r t h => hs _ _ (sub h))
    (.peek (fun r t h => hp _ _ (sub h)) fun b => ?_))
  · intro s t r u _ _ l hl
    obtain rfl := List.mem_singleton.mp hl
    rfl
  have qc := q b
  unfold profileTarget Impl.SimdAccess.testRegs at qc
  cases qc with | test hb _ qc =>
  cases qc with | test hk qcall qwrite =>
  cases qwrite with | setRegs hw _ =>
  have w : (Impl.Forms.Branch.writeTarget b).Reads R :=
    .setRegs (fun s t r u h j => hw s t r u (sub h) (sub j)) .done
  refine .test (fun s t h => hb s t (sub h)) (.call (fun _ _ _ => rfl) fun _ =>
    .test (fun s t h => hk s t (sub h)) (.call (fun _ _ _ => rfl) (fun _ => w)) w)
    (.test (fun s t h => hk s t (sub h)) (.call (fun _ _ _ => rfl) (fun _ => w)) w)

theorem linkFrames (real : Type) [SailReal real] {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid BL.data Q V) (x : BitVec 26) : (BL.linkAndBranch x).FramesOK := by
  have a := hv.framesOk (Impl.BtiStep.caseOff BL.exec BL.form.seeIndex [])
    (List.mem_cons_self ..) real x
  change (Prog.setRegs _ _ (BL.program x)).FramesOK at a
  cases a with | setRegs _ a =>
  unfold BL.program Impl.SimdAccess.testRegs at a
  cases a with | skip a =>
  cases a with | test _ h => exact h

theorem linkWrites (x : BitVec 26) : (BL.linkAndBranch x).Writes retWritesP := by
  refine .peek (fun a => .setRegs (by decide +kernel) (.peek fun v => ?_))
  refine .setRegs (by decide +kernel) (.skip (.peek fun b => ?_))
  have w : (Impl.Forms.Branch.writeTarget b).Writes retWritesP :=
    .setRegs (by decide +kernel) .done
  exact .test (.call fun _ => .test (.call fun _ => w) w)
    (.test (.call fun _ => w) w)

variable {er : Event → Event} [A : Facts]

theorem program (real : Type) [SailReal real] {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid BL.data Q V) (x : BitVec 26)
    {pub : List Loc} {pubMem : Nat → Prop}
    (hpc : Loc.field ._PC ∈ pub) (hbr : ∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ pub)
    (hc : ∀ l ∈ pub, ∀ w ∈ retWritesP, w.overlaps l = true → w = l)
    (hw : ∀ (g : Regs → Regs) (fp : Footprint), fp.Frames g → (∀ w ∈ fp, w ∈ retWritesP) →
      ∀ r, ProfOffInvF r → ProfOffInvF (g r))
    (hspe : SpeProfilePair er ⟨pub,pubMem,ProfOffInvF⟩) :
    ProgPair er ⟨pub,pubMem,ProfOffInvF⟩ ⟨pub,pubMem,ProfOffInvF⟩ ⟨pub,pubMem,ProfOffInvF⟩
      (BL.program x) (BL.program x) := by
  have sub : ∀ l ∈ R, l ∈ pub := by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | m
    · exact hpc
    exact hbr l m
  refine pair_skip (fun s s' h => ?_) (pair_test_false
    (fun s h => gcsPushAt_off h.1.2) (fun s h => gcsPushAt_off h.1.2)
    (pair_quietPBS sub hc hw hspe (linkReads x) (linkFrames real hv x) (linkWrites x) ?_))
  · rw [RetPrecise.gcsPushSites_off h.inv.1.2,RetPrecise.gcsPushSites_off h.inv'.1.2]
  exact .peek fun _ => .setRegs (.peek fun _ => quietPBS_branchProg
    (fun (r : Regs) (h : ProfOffInvF r) => h.2.2) _ _ _)

variable [ra : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
variable [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.ModelFacts.ForArch]

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
theorem decodeAt (hv : FormValid BL.data Q V) {pub : List Loc} (hpc : Loc.field ._PC ∈ pub) {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    (x : BL.data.Fields)
    (hbr : ∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ pub)
    (hspe : ∀ l ∈ speReads, l ∈ pub) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ pub)
    (hamb : ∀ l ∈ pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (real : Type) [SailReal real] (pc : Int)
    (hok : ∀ s t, UserReady BL.form s → sinv s →
      (__DecodeA64 (real := real) pc (BL.data.encode x) : SailM Unit) s =
        .ok () t → sinv t)
    (herr : ∀ s e t, UserReady BL.form s → sinv s →
      (__DecodeA64 (real := real) pc (BL.data.encode x) : SailM Unit) s =
        .error e t → sinv t)
    {s s' : State} (hu : UserReady BL.form s)
    (hu' : UserReady BL.form s')
    (hs : SLow ⟨{ pub := pub, pubMem := pubMem, inv := ProfOffInvF }, sinv⟩ s s') :
    SPairAt er ⟨{ pub := pub, pubMem := pubMem, inv := ProfOffInvF }, sinv⟩
      ⟨{ pub := pub, pubMem := pubMem, inv := ProfOffInvF }, sinv⟩ (fun _ _ => True)
      (__DecodeA64 (real := real) pc (BL.data.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (BL.data.encode x)) s s' :=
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
    (decode_pair BL.data rfl hv.step
      (Export.covers BL.form BL.data rfl)
      (btiCases_ctx _ _ _ hf) real x
      (fun c hc => pair_btiCases (L := ⟨pub, pubMem, ProfOffInvF⟩) BL.exec
        BL.form.seeIndex [] hsee (hseeI _)
        (fun (r : Regs) (h : ProfOffInvF r) => profInv_noBti h.1) x
        (program real hv x hpc hbr hcl hinvW
          (speProfilePair_off (L := ⟨pub, pubMem, ProfOffInvF⟩)
            (fun (r : Regs) (h : ProfOffInvF r) => h.2.1) hspe hpm
            hamb (fun _ _ h hr => profOffInvF_amb h hr))) c hc real)
      pc hu hu' hs.1)
    (fun _ t h => hok s t hu hs.2.1 h)
    (fun _ t' h => hok s' t' hu' hs.2.2 h)
    (fun e t h => herr s e t hu hs.2.1 h)
    (fun e' t' h => herr s' e' t' hu' hs.2.2 h)
variable {real : Type} [SailReal real]

theorem decode (hv : FormValid BL.data Q V) {pub : List Loc} {pubMem : Nat → Prop}
    {I Pre : State → Prop} {I' : Regs → Prop}
    (hI : ∀ s, I s → ProfOffInvF s.regs) (hI' : ∀ s, I s → I' s.regs)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    (x : BL.data.Fields)
    (hbr : ∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ pub)
    (hspe : ∀ l ∈ speReads, l ∈ pub) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ pub)
    (hamb : ∀ l ∈ pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (hhalt : ∀ s, I s → haltedAt s.regs = false)
    (hready : ∀ s, I s → Pre s → UserReady BL.form s)
    (hok : ∀ (pc : Int) s t, UserReady BL.form s → I s →
      (__DecodeA64 (real := real) pc (BL.data.encode x) : SailM Unit) s =
        .ok () t → I t)
    (herr : ∀ (pc : Int) s e t, UserReady BL.form s → I s →
      (__DecodeA64 (real := real) pc (BL.data.encode x) : SailM Unit) s =
        .error e t → I t)
    (hnoerr : ∀ (pc : Int) s e t, I s → Pre s →
      (__DecodeA64 (real := real) pc (BL.data.encode x) : SailM Unit) s =
        .error e t → False) :
    SPairM er ⟨⟨pub, pubMem, I'⟩, fun s => I s ∧ Pre s⟩
      ⟨⟨pub, pubMem, I'⟩, fun s => I s ∧ Pre s⟩
      ⟨⟨pub, pubMem, I'⟩, I⟩ Eq
      (__DecodeExecute (real := real) .__A64 (BL.data.encode x))
      (__DecodeExecute (real := real) .__A64 (BL.data.encode x)) :=
  SPairM.mono (SLab.le_invSwap fun s h => hI s h.1) (SLab.le_invSwap fun s h => hI' s h.1)
    (SLab.le_invSwap hI') (fun _ _ h => h)
    (decodeExecute_spair_of_srule_R BL.data.encode x hpc hready hhalt
      hnoerr fun pc _ _ hu hu' hs =>
        decodeAt hv hpc hf hvl x hbr hspe hpm hamb real pc (hok pc)
          (herr pc) hu hu' hs)


end CertiFFI.Card.Rules.Release.TwoRun.BlPair
