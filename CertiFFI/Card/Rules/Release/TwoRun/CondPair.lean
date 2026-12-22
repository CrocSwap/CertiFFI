/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.RetBrbeF
public import CertiFFI.Card.Rules.Release.Export.KitBranchStep

/-! Direct branch pairing with public control inputs and profile controls. -/
@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CondPair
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


theorem takenReads {pub : List Loc} (br : ∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ pub)
    (v : BitVec 64) (cond : Bool) : (branchProg v .BranchType_DIR cond).Reads pub := by
  have sub {r t : Regs} (h : Agree pub r t) : Agree Impl.Forms.Branch.branchReads r t :=
    fun l hl => h l (br l hl)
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
  have w : (Impl.Forms.Branch.writeTarget b).Reads pub :=
    .setRegs (fun s t r u h j => hw s t r u (sub h) (sub j)) .done
  refine .test (fun s t h => hb s t (sub h)) (.call (fun _ _ _ => rfl) fun _ =>
    .test (fun s t h => hk s t (sub h)) (.call (fun _ _ _ => rfl) (fun _ => w)) w)
    (.test (fun s t h => hk s t (sub h)) (.call (fun _ _ _ => rfl) (fun _ => w)) w)

theorem takenWrites (v : BitVec 64) (cond : Bool) :
    (branchProg v .BranchType_DIR cond).Writes retWritesP := by
  refine .setRegs (by decide +kernel) (.skip (.peek fun b => ?_))
  have w : (Impl.Forms.Branch.writeTarget b).Writes retWritesP :=
    .setRegs (by decide +kernel) .done
  exact .test (.call fun _ => .test (.call fun _ => w) w)
    (.test (.call fun _ => w) w)

def controlReads := Loc.nzcv :: Loc.field RField.FeatureImpl :: Loc.field RField._PC ::
  Impl.Forms.Branch.branchReads

theorem reads (x : BCond.Fields) {pub : List Loc} (hbr : ∀ l ∈ controlReads, l ∈ pub) :
    (Cond.program x.cond x.imm19).Reads pub := by
  refine .bump (.test ?_ (.peek ?_ fun v => ?_)
    (.test ?_ (.choose fun _ => .call (fun _ _ _ => rfl) (fun _ => .done)) .done))
  · intro s t h
    have e := congrArg (fun q : Regs => Impl.Forms.Conditional.holds x.cond q.PSTATE)
      (h .nzcv (hbr _ (by simp [controlReads])))
    simpa [Loc.copy,Impl.Forms.Conditional.holds] using e
  · intro r t h
    have eq := congrArg (fun q : Regs => q._PC)
      (h (.field ._PC) (hbr _ (by simp [controlReads])))
    have pc : r._PC = t._PC := eq
    simp only [Cond.target,pc]
  · exact takenReads (fun _ h => hbr _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))) v true
  · intro s t h
    have e := congrArg (fun q : Regs => q.FeatureImpl)
      (h (.field .FeatureImpl) (hbr _ (by simp [controlReads])))
    have z : s.regs.FeatureImpl = t.regs.FeatureImpl := e
    exact IsaWitness.Std.featureAt_congr z _

theorem writes (x : BCond.Fields) : (Cond.program x.cond x.imm19).Writes retWritesP := by
  refine .bump (.test (.peek fun v => ?_) (.test (.choose fun _ => .call fun _ => .done) .done))
  exact takenWrites v true

variable {er : Event → Event} [A : Facts]

variable [ra : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
variable [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.ModelFacts.ForArch]

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
variable {form : Form} {d : FormData form}

structure Direct (d : FormData form) (x : d.Fields) (pub : List Loc) where
  exec : Impl.BtiStep.ExecSpec d.Fields
  registered : Export.data form = some d
  law : d.lawful = false
  casesEq : d.cases = Impl.BtiStep.cases exec form.seeIndex []
  later : -1 < form.seeIndex
  floor : form.seeFloor = none
  reads : (exec.prog x).Reads pub
  writes : (exec.prog x).Writes retWritesP
  quiet : QuietPBS ProfOffInvF (exec.prog x)

noncomputable def conditional (x : BCond.Fields) {pub : List Loc}
    (hbr : ∀ l ∈ controlReads, l ∈ pub) : Direct BCond.data x pub where
  exec := BCond.exec
  registered := rfl
  law := rfl
  casesEq := rfl
  later := by decide
  floor := rfl
  reads := reads x hbr
  writes := writes x
  quiet := .bump (.test (.peek fun _ => quietPBS_branchProg
    (fun (r : Regs) (h : ProfOffInvF r) => h.2.2) _ _ _)
    (.test (.chooseBits fun _ => .profile (fun _ => rfl) fun _ => .done) .done))

noncomputable def jump (x : BitVec 26) {pub : List Loc}
    (pc : Loc.field ._PC ∈ pub) (br : ∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ pub) :
    Direct B.data x pub where
  exec := B.exec
  registered := rfl
  law := rfl
  casesEq := rfl
  later := by decide
  floor := rfl
  reads := by
    refine .peek ?_ (fun v => takenReads br v false)
    intro s t h
    have e := congrArg (fun q : Regs => q._PC) (h _ pc)
    have eq : s._PC = t._PC := e
    simp only [B.target,eq]
  writes := .peek fun v => takenWrites v false
  quiet := .peek fun _ => quietPBS_branchProg
    (fun (r : Regs) (h : ProfOffInvF r) => h.2.2) _ _ _

noncomputable def cbz (x : CBZ.Fields) {pub : List Loc}
    (pc : Loc.field ._PC ∈ pub) (feat : Loc.field .FeatureImpl ∈ pub)
    (br : ∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ pub)
    (rt : ∀ i : Fin 31, i.val = x.Rt.toNat → Loc.gpr i ∈ pub) :
    Direct CBZ.data x pub where
  exec := CBZ.exec
  registered := rfl
  law := rfl
  casesEq := rfl
  later := by decide
  floor := rfl
  reads := by
    refine .test ?_ (.peek ?_ fun v => takenReads br v true)
      (.test ?_ (.choose fun _ => .call (fun _ _ _ => rfl) (fun _ => .done)) .done)
    · intro s t h
      have eq : Compare.gprValue x.Rt.toNat s.regs = Compare.gprValue x.Rt.toNat t.regs := by
        unfold Compare.gprValue
        split
        · rename_i lt
          let i : Fin 31 := ⟨_,lt⟩
          have a := congrArg (fun r : Regs => r.gpr[i]) (h _ (rt i rfl))
          simpa [Loc.copy,i] using a
        rfl
      simp only [Compare.operand,eq]
    · intro s t h
      have e := congrArg (fun q : Regs => q._PC) (h _ pc)
      have eq : s._PC = t._PC := e
      simp only [Compare.target,eq]
    · intro s t h
      have e := congrArg (fun q : Regs => q.FeatureImpl) (h _ feat)
      have z : s.regs.FeatureImpl = t.regs.FeatureImpl := e
      exact IsaWitness.Std.featureAt_congr z _
  writes := .test (.peek fun v => takenWrites v true)
    (.test (.choose fun _ => .call fun _ => .done) .done)
  quiet := .test (.peek fun _ => quietPBS_branchProg
    (fun (r : Regs) (h : ProfOffInvF r) => h.2.2) _ _ _)
    (.test (.chooseBits fun _ => .profile (fun _ => rfl) fun _ => .done) .done)

theorem decodeAt (hv : FormValid d Q V) {pub : List Loc} {pubMem : Nat → Prop} {sinv : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    (x : d.Fields)
    (spec : Direct d x pub)
    (hspe : ∀ l ∈ speReads, l ∈ pub) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ pub)
    (hamb : ∀ l ∈ pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (real : Type) [SailReal real] (pc : Int)
    (hok : ∀ s t, UserReady form s → sinv s →
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s =
        .ok () t → sinv t)
    (herr : ∀ s e t, UserReady form s → sinv s →
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s =
        .error e t → sinv t)
    {s s' : State} (hu : UserReady form s)
    (hu' : UserReady form s')
    (hs : SLow ⟨{ pub := pub, pubMem := pubMem, inv := ProfOffInvF }, sinv⟩ s s') :
    SPairAt er ⟨{ pub := pub, pubMem := pubMem, inv := ProfOffInvF }, sinv⟩
      ⟨{ pub := pub, pubMem := pubMem, inv := ProfOffInvF }, sinv⟩ (fun _ _ => True)
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (d.encode x)) s s' :=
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
    (decode_pair d spec.law hv.step
      (Export.covers form d spec.registered)
      (by rw [spec.casesEq]; exact btiCases_ctx _ _ _ hf) real x
      (fun c hc => pair_btiCases (L := ⟨pub, pubMem, ProfOffInvF⟩) spec.exec
        form.seeIndex [] hsee (hseeI _)
        (fun (r : Regs) (h : ProfOffInvF r) => profInv_noBti h.1) x
        (pair_quietPBS (fun _ h => h) hcl hinvW
          (speProfilePair_off (L := ⟨pub, pubMem, ProfOffInvF⟩)
            (fun (r : Regs) (h : ProfOffInvF r) => h.2.1) hspe hpm
            hamb (fun _ _ h hr => profOffInvF_amb h hr)) spec.reads (by
            have a := hv.framesOk (Impl.BtiStep.caseOff spec.exec form.seeIndex [])
              (by rw [spec.casesEq]; exact List.mem_cons_self ..) real x
            change (Prog.setRegs _ _ (spec.exec.prog x)).FramesOK at a
            cases a with | setRegs _ h => exact h) spec.writes spec.quiet) c (spec.casesEq ▸ hc) real)
      pc hu hu' hs.1)
    (fun _ t h => hok s t hu hs.2.1 h)
    (fun _ t' h => hok s' t' hu' hs.2.2 h)
    (fun e t h => herr s e t hu hs.2.1 h)
    (fun e' t' h => herr s' e' t' hu' hs.2.2 h)
variable {real : Type} [SailReal real]

theorem decode (hv : FormValid d Q V) {pub : List Loc} {pubMem : Nat → Prop}
    {I Pre : State → Prop} {I' : Regs → Prop}
    (hI : ∀ s, I s → ProfOffInvF s.regs) (hI' : ∀ s, I s → I' s.regs)
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hvl : ∀ l ∈ pub, isVlow l = false)
    (x : d.Fields)
    (spec : Direct d x pub)
    (hspe : ∀ l ∈ speReads, l ∈ pub) (hpm : Loc.bBitVec_64 .PMSIDR_EL1 ∈ pub)
    (hamb : ∀ l ∈ pub, ∀ w ∈ CycleAmbient, w.overlaps l = false)
    (hhalt : ∀ s, I s → haltedAt s.regs = false)
    (hready : ∀ s, I s → Pre s → UserReady form s)
    (hok : ∀ (pc : Int) s t, UserReady form s → I s →
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s =
        .ok () t → I t)
    (herr : ∀ (pc : Int) s e t, UserReady form s → I s →
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s =
        .error e t → I t)
    (hnoerr : ∀ (pc : Int) s e t, I s → Pre s →
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s =
        .error e t → False) :
    SPairM er ⟨⟨pub, pubMem, I'⟩, fun s => I s ∧ Pre s⟩
      ⟨⟨pub, pubMem, I'⟩, fun s => I s ∧ Pre s⟩
      ⟨⟨pub, pubMem, I'⟩, I⟩ Eq
      (__DecodeExecute (real := real) .__A64 (d.encode x))
      (__DecodeExecute (real := real) .__A64 (d.encode x)) :=
  SPairM.mono (SLab.le_invSwap fun s h => hI s h.1) (SLab.le_invSwap fun s h => hI' s h.1)
    (SLab.le_invSwap hI') (fun _ _ h => h)
    (decodeExecute_spair_of_srule_R d.encode x hpc hready hhalt
      hnoerr fun pc _ _ hu hu' hs =>
        decodeAt hv hf hvl x spec hspe hpm hamb real pc (hok pc)
          (herr pc) hu hu' hs)


end CertiFFI.Card.Rules.Release.TwoRun.CondPair
