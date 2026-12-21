/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.Base.Interface.TwoRun
public import CertiFFI.Card.Rules.Release.Export.TwoRunCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CT0VE
public import CertiFFI.Card.Rules.Release.TwoRun.CT0VL
public import CertiFFI.Card.Rules.Release.Export.KitEnvelopeSys
public import CertiFFI.Card.Rules.Release.Export.SvebRegFormDefs
public import CertiFFI.Card.Rules.Release.Export.KitL1CondDefs
public import CertiFFI.Card.Walk.RegionRelLoop

/-!
# `Release.Export.KitTwoRunStep`: generic two-run step lifters for `LockstepCert` / `CT0ClaimV`

Card-interface-clean generic two-run machinery lifting single-run Sail execution and
`FormValid` effect programs (`Prog`) into `SPairM` / `StepPair` / `LockstepCert`:

1. `Prog.single_frame_of_writes`: single-run structural induction on `p : Prog` proving that
   any call-free, choice-free program with `p.Writes ws` and `p.FramesOK` preserves `mem`,
   `events`, `choiceState`, and every register location disjoint from `ws`.
2. `decodeExecute_spair_of_singleRun` & `decodeA64_spair_of_singleRun`: universal bridges
   from any single-run execution equality to `SPairM` / `SPairAt`.
3. `decodeA64_spair_of_formValid`: lifts any `FormValid` case-program pairing to `__DecodeA64`.
4. `sameObs_of_events_eq`, `sameObs_of_events_push`, `sameObs_eraseValue_memWrite`:
   observation equality helpers for pure-reg/branch/sys, public-address loads, and value-erased stores.
5. `lockstepCert_of_topLevel_nsRE`: single-step `LockstepCert` constructor from
   `CT0VE.topLevel_spair_nsRE`, `CT0VL.lockstepV_of_top`, and `StepPair.upgrade`.
-/

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.KitTwoRunStep
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Forms
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.Export.TwoRunCycle
open CertiFFI.Card.Walk.RegionRelLoop
set_option autoImplicit false

/-! ## 1. `skipSites` frame lemmas -/

theorem skipSites_ok (ks : List Nat) (s : State) :
    ∃ occ', skipSites ks s = .ok () { s with choiceOcc := occ' } := by
  induction ks generalizing s with
  | nil => exact ⟨s.choiceOcc, rfl⟩
  | cons k ks ih =>
    simp only [skipSites, bind, EStateM.bind, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
    exact ih { s with choiceOcc := s.choiceOcc.insert k ((s.choiceOcc.getD k 0) + 1) }

theorem skipSites_det (ks : List Nat) (s s' : State) (hocc : s.choiceOcc = s'.choiceOcc) :
    ∃ occ', skipSites ks s = .ok () { s with choiceOcc := occ' } ∧
      skipSites ks s' = .ok () { s' with choiceOcc := occ' } := by
  induction ks generalizing s s' with
  | nil => exact ⟨s.choiceOcc, rfl, by rw [hocc]; rfl⟩
  | cons k ks ih =>
    simp only [skipSites, bind, EStateM.bind, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
    have hocc' : s.choiceOcc.insert k ((s.choiceOcc.getD k 0) + 1) =
        s'.choiceOcc.insert k ((s'.choiceOcc.getD k 0) + 1) := by rw [hocc]
    exact ih _ _ hocc'

/-! ## 2. Single-run `Prog` frame induction (`Prog.Calls []` + `Writes` + `FramesOK`) -/

/-- A program has no `choose` nodes (true for all non-UNDEF deterministic instruction paths). -/
inductive ProgNoChoose : Prog → Prop where
  | done : ProgNoChoose .done
  | setRegs {g fp k} : ProgNoChoose k → ProgNoChoose (.setRegs g fp k)
  | bump {site k} : ProgNoChoose k → ProgNoChoose (.bump site k)
  | skip {ks k} : ProgNoChoose k → ProgNoChoose (.skip ks k)
  | peek {α} {f : Regs → α} {k} : (∀ v, ProgNoChoose (k v)) → ProgNoChoose (.peek f k)
  | test {c t e} : ProgNoChoose t → ProgNoChoose e → ProgNoChoose (.test c t e)
  | call {α} {c : State → Call α} {k} : (∀ v, ProgNoChoose (k v)) → ProgNoChoose (.call c k)
  | raise {e} : ProgNoChoose (.raise e)

theorem agree_of_frames [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {fp : Footprint} {f : Regs → Regs} (hfr : fp.Frames f) (r : Regs)
    {l : Loc} (hov : ∀ w ∈ fp, w.overlaps l = false) :
    Agree [l] r (f r) :=
  IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore (hfr r) hov

theorem Prog.single_frame_of_writes [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {p : Prog} {ws : List Loc}
    (hw : p.Writes ws) (hf : p.FramesOK) (hc : p.Calls []) (hnc : ProgNoChoose p) :
    ∀ {s t : State}, p.run s = .ok () t →
      t.mem = s.mem ∧ t.events = s.events ∧ t.choiceState = s.choiceState ∧
      (∀ l : Loc, ws.all (fun w => !w.overlaps l) = true → Agree [l] s.regs t.regs) := by
  induction p with
  | done =>
    intro s t hr
    simp only [Prog.run, pure, EStateM.pure, EStateM.Result.ok.injEq] at hr
    rcases hr with ⟨_, rfl⟩
    exact ⟨rfl, rfl, rfl, fun l _ => TwoRunRegAgree.agree_refl [l] s.regs⟩
  | setRegs g fp k ih =>
    cases hw with | setRegs hsub hwk =>
    cases hf with | setRegs hfr hfk =>
    cases hc with | setRegs hck =>
    cases hnc with | setRegs hnck =>
    intro s t hr
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      set, MonadStateOf.set, EStateM.set] at hr
    obtain ⟨hm, he, hcs, hag⟩ := ih hwk hfk hck hnck hr
    refine ⟨hm, he, hcs, fun l hl => ?_⟩
    have hdisj : ∀ w ∈ fp, w.overlaps l = false := by
      intro w hw_mem
      have hmem : w ∈ ws := hsub w hw_mem
      have hall := List.all_eq_true.mp hl w hmem
      simpa using hall
    have hstep : Agree [l] s.regs (g s s.regs) := agree_of_frames (hfr s) s.regs hdisj
    exact IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans hstep (hag l hl)
  | bump site k ih =>
    cases hw with | bump hwk =>
    cases hf with | bump hfk =>
    cases hc with | bump hck =>
    cases hnc with | bump hnck =>
    intro s t hr
    simp only [Prog.run, bind, EStateM.bind, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at hr
    obtain ⟨hm, he, hcs, hag⟩ := ih hwk hfk hck hnck hr
    exact ⟨hm, he, hcs, hag⟩
  | skip ks k ih =>
    cases hw with | skip hwk =>
    cases hf with | skip hfk =>
    cases hc with | skip hck =>
    cases hnc with | skip hnck =>
    intro s t hr
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at hr
    obtain ⟨occ', hsk⟩ := skipSites_ok (ks s.regs) s
    rw [hsk] at hr
    dsimp only at hr
    obtain ⟨hm, he, hcs, hag⟩ := ih hwk hfk hck hnck hr
    exact ⟨hm, he, hcs, hag⟩
  | peek f k ih =>
    cases hw with | peek hwk =>
    cases hf with | peek hfk =>
    cases hc with | peek hck =>
    cases hnc with | peek hnck =>
    intro s t hr
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at hr
    exact ih (f s.regs) (hwk _) (hfk _) (hck _) (hnck _) hr
  | choose site u k =>
    cases hnc
  | test c t_br e_br iht ihe =>
    cases hw with | test hwt hwe =>
    cases hf with | test hft hfe =>
    cases hc with | test hct hce =>
    cases hnc with | test hnct hnce =>
    intro s t hr
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at hr
    by_cases hcond : c s = true
    · simp only [hcond, ↓reduceIte] at hr
      exact iht hwt hft hct hnct hr
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hr
      exact ihe hwe hfe hce hnce hr
  | call c k =>
    cases hc with | call hmem _ =>
    intro s _ _
    exact nomatch hmem s
  | raise e =>
    intro s t hr
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      throw] at hr
    cases hr

/-! ## 3. Universal single-run -> two-run `SPairM` / `SPairAt` bridges -/

/-- Universal single-run bridge for `__DecodeExecute .__A64 w`: any single-run execution
equality plus a two-run relation on the post-states yields `SPairM`. -/
theorem decodeExecute_spair_of_singleRun {er : Event → Event} {S₀ Se Lb : SLab}
    {real : Type} [SailReal real] (w : BitVec 32)
    (Post : State → State → Prop)
    (hrun : ∀ s, S₀.sinv s →
      ∃ t, (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () t ∧ Post s t)
    (hrel : ∀ s s' t t', SLow S₀ s s' → Post s t → Post s' t' →
      SameObs er s t s' t' ∧ SLow Lb t t') :
    SPairM er S₀ Se Lb Eq
      (__DecodeExecute (real := real) .__A64 w)
      (__DecodeExecute (real := real) .__A64 w) := by
  intro s s' hs
  obtain ⟨t, ht, hp⟩ := hrun s hs.2.1
  obtain ⟨t', ht', hp'⟩ := hrun s' hs.2.2
  unfold SPairAt
  rw [ht, ht']
  exact ⟨rfl, hrel s s' t t' hs hp hp'⟩

/-- Universal single-run bridge for `__DecodeA64 pc w`. -/
theorem decodeA64_spair_of_singleRun {er : Event → Event} {Se Lb : SLab}
    {real : Type} [SailReal real] (pc : Int) (w : BitVec 32)
    (Post : State → State → Prop)
    {s s' : State}
    (hrun1 : ∃ t, (__DecodeA64 (real := real) pc w : SailM Unit) s = .ok () t ∧ Post s t)
    (hrun2 : ∃ t', (__DecodeA64 (real := real) pc w : SailM Unit) s' = .ok () t' ∧ Post s' t')
    (hrel : ∀ t t', Post s t → Post s' t' → SameObs er s t s' t' ∧ SLow Lb t t') :
    SPairAt er Se Lb (fun _ _ => True)
      (__DecodeA64 (real := real) pc w)
      (__DecodeA64 (real := real) pc w) s s' := by
  obtain ⟨t, ht, hp⟩ := hrun1
  obtain ⟨t', ht', hp'⟩ := hrun2
  unfold SPairAt
  rw [ht, ht']
  exact ⟨trivial, hrel t t' hp hp'⟩

/-- Lift any `FormValid` per-case program execution to `SPairAt` on `__DecodeA64`. -/
theorem decodeA64_spair_of_formValid {er : Event → Event} {S₀ Se Lb : SLab}
    {form : Form} {d : FormData form} {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid d Q V) {real : Type} [SailReal real] [SailReal.Laws real]
    (x : d.Fields) (pc : Int)
    (Post : State → State → Prop)
    {s s' : State} (hs : SLow S₀ s s')
    (hu : UserReady form s) (hu' : UserReady form s')
    (hprog : ∀ c ∈ d.cases, ∀ u : State, UserReady form u → c.ctx.Holds u.regs → S₀.sinv u →
      ∃ t, (c.prog real x).run u = .ok () t ∧ Post u t)
    (hrel : ∀ t t', Post s t → Post s' t' → SameObs er s t s' t' ∧ SLow Lb t t') :
    SPairAt er Se Lb (fun _ _ => True)
      (__DecodeA64 (real := real) pc (d.encode x))
      (__DecodeA64 (real := real) pc (d.encode x)) s s' := by
  obtain ⟨c₁, hc₁, hctx₁⟩ := hv.covers s hu
  obtain ⟨c₂, hc₂, hctx₂⟩ := hv.covers s' hu'
  have hstep1 : (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s =
      (c₁.prog real x).run s := by
    have hst := hv.step
    unfold FormData.Step at hst
    split at hst
    · exact hst c₁ hc₁ real x pc s hu hctx₁
    · exact hst c₁ hc₁ real x pc s hu hctx₁
  have hstep2 : (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s' =
      (c₂.prog real x).run s' := by
    have hst := hv.step
    unfold FormData.Step at hst
    split at hst
    · exact hst c₂ hc₂ real x pc s' hu' hctx₂
    · exact hst c₂ hc₂ real x pc s' hu' hctx₂
  obtain ⟨t, ht, hp⟩ := hprog c₁ hc₁ s hu hctx₁ hs.2.1
  obtain ⟨t', ht', hp'⟩ := hprog c₂ hc₂ s' hu' hctx₂ hs.2.2
  unfold SPairAt
  rw [hstep1, hstep2, ht, ht']
  exact ⟨trivial, hrel t t' hp hp'⟩

/-! ## 4. Observation equality helpers (`SameObs eraseValue`) -/

/-- No events appended on either run -> `SameObs er`. -/
theorem sameObs_of_events_eq {er : Event → Event} {s t s' t' : State}
    (h1 : t.events = s.events) (h2 : t'.events = s'.events) :
    SameObs er s t s' t' :=
  ⟨[], [], by simp [h1], by simp [h2], rfl⟩

/-- Identical single event appended on both runs -> `SameObs er` (e.g. `SB` barrier or
public-address `.memRead`). -/
theorem sameObs_of_events_push {er : Event → Event} {s t s' t' : State} {e : Event}
    (h1 : t.events = s.events.push e) (h2 : t'.events = s'.events.push e) :
    SameObs er s t s' t' :=
  ⟨[e], [e], by simp [h1], by simp [h2], rfl⟩

/-- Single `.memWrite` with identical `(pa, n, va, k, tag)` and arbitrary values -> `SameObs eraseValue`. -/
theorem sameObs_eraseValue_memWrite {s t s' t' : State}
    {pa n : Nat} {va : Option Nat} {k : Access_kind arm_acc_type}
    {v₁ v₂ : Option (BitVec (8 * n))} {tag : Option Bool}
    (h1 : t.events = s.events.push (.memWrite pa n va k v₁ tag))
    (h2 : t'.events = s'.events.push (.memWrite pa n va k v₂ tag)) :
    SameObs eraseValue s t s' t' :=
  ⟨[.memWrite pa n va k v₁ tag], [.memWrite pa n va k v₂ tag],
    by simp [h1], by simp [h2], rfl⟩

/-! ## 5. Single-step `LockstepCert` from `topLevel_spair_nsRE` -/

/-- Construct a 1-step `LockstepCert` directly from `CT0VE.topLevel_spair_nsRE`,
`CT0VL.lockstepV_of_top`, and single-run invariant upgrade `hup`. -/
def lockstepCert_of_topLevel_nsRE
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    {real : Type} [SailReal real] {inv : InventoryWitnesses} {er : Event → Event}
    {S S₀ Se Lb S' : SLab}
    (hle : Se.Le Lb)
    (hlab : Lb.lab = S'.lab)
    (hup : ∀ s t, S.sinv s → UserCycle real inv s t → S'.sinv t)
    (hoff : ∀ s, S₀.sinv s → Debug.Off s)
    (hq : ∀ s, S₀.sinv s → Debug.UserCtx s ∧
      featureAt s.regs .FEAT_NMI = false ∧
      IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs)
    (htme : ∀ s, S₀.sinv s → featureAt s.regs .FEAT_TME = false)
    (hbtt : ∀ s, S₀.sinv s → BttNotReset s.regs)
    (hagreeP : ∀ s s' : State, SLow S₀ s s' → Agree pollLocs s.regs s'.regs)
    (hsinvT : ∀ s t : State, S₀.sinv s → t.regs = s.regs → t.mem = s.mem → S₀.sinv t)
    (hrest : ∀ s t, S₀.sinv s →
      (__TopLevel (real := real) () : SailM Unit) s = .ok () t → CycleRest real inv s t)
    (hsee : ∀ s s', SLow S s s' → SLow S₀ (seeReset s) (seeReset s'))
    (hnsR : ∀ s, S₀.sinv s → ∀ (req : InterruptReq) (s0 u : State),
      cycleDraws s = .ok req s0 → TakePendingInterrupts req s0 = .ok false u →
      ∀ (b : Bool) (r : State),
      (do resetCheck; (userBody (real := real) : SailM Unit)) u ≠
        .error (.User (.Error_SError b)) r)
    (hbody : SPairM er S₀ Se Lb Eq
      (__InstructionExecute (real := real) () : SailM Unit)
      (__InstructionExecute (real := real) ())) :
    LockstepCert real inv er S S' :=
  let huser : ∀ s, S₀.sinv s → Debug.UserCtx s := fun s h => (hq s h).1
  let htop : SPairM er S₀ Se Lb Eq (__TopLevel (real := real) () : SailM Unit)
      (__TopLevel (real := real) ()) :=
    topLevel_spair_nsRE (er := er) hle hoff huser htme (hpoll_of_quiet hq)
      (fun _ => tpiChoicePair_discharged huser htme hagreeP hsinvT) hbtt hbody hnsR
  let hlock : ∀ s s' t, SLow S s s' → UserCycle real inv s t → ∃ t', UserCycle real inv s' t' := by
    intro s s' t hs hc
    have hs0 := hsee s s' hs
    have hsp := htop (seeReset s) (seeReset s') hs0
    unfold SPairAt at hsp
    have hok : (__TopLevel (real := real) () : SailM Unit) (seeReset s) = .ok () t := hc.1
    rw [hok] at hsp
    cases hok' : (__TopLevel (real := real) () : SailM Unit) (seeReset s') with
    | error e u => rw [hok'] at hsp; exact hsp.elim
    | ok a t' =>
      cases a
      have hr := hrest (seeReset s') t' hs0.2.2 hok'
      exact ⟨t', hok', hr.1, hr.2.1, hr.2.2⟩
  let hsp0 : StepPair er (UserCycle real inv) S ⟨Lb.lab, S'.sinv⟩ :=
    StepPair.upgrade (stepPair_userCycle hsee (stepPair_instrCycle htop)) hup
  let hsp : StepPair er (UserCycle real inv) S S' := by
    have hEq : (⟨Lb.lab, S'.sinv⟩ : SLab) = S' := by cases S'; simp only [SLab.mk.injEq, and_true]; exact hlab
    rwa [hEq] at hsp0
  LockstepCert.single hlock hsp


/-! ## 6. Generic `RegShape` -> exact post-state + `SPairM` on `__DecodeExecute` (all 38 pure reg tags) -/

theorem skipState_events (ks : List Nat) (s : State) : (skipState ks s).events = s.events := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

theorem skipState_mem (ks : List Nat) (s : State) : (skipState ks s).mem = s.mem := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

theorem skipState_choiceState (ks : List Nat) (s : State) :
    (skipState ks s).choiceState = s.choiceState := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

theorem skipState_regs (ks : List Nat) (s : State) : (skipState ks s).regs = s.regs := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

theorem skipState_choiceOcc_congr (ks : List Nat) {s s' : State}
    (h : s.choiceOcc = s'.choiceOcc) :
    (skipState ks s).choiceOcc = (skipState ks s').choiceOcc := by
  induction ks generalizing s s' with
  | nil => exact h
  | cons k ks ih => exact ih (by simp [bumpState, h])

theorem skipSites_eq_skipState (ks : List Nat) (s : State) :
    skipSites ks s = .ok () (skipState ks s) := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih =>
    simp only [skipSites, skipState, List.foldl_cons, bind, EStateM.bind, PreSail.occLabel,
      modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
    exact ih (bumpState k s)

theorem bumps_run_exact (ks : List Nat) (k : Prog) (s : State) :
    (IsaWitness.Forms.Impl.BtiStep.bumps ks k).run s = k.run (skipState ks s) := by
  induction ks generalizing s with
  | nil => rfl
  | cons a ks ih =>
    change (Prog.bump a (IsaWitness.Forms.Impl.BtiStep.bumps ks k)).run s = _
    simp only [Prog.run, bind, EStateM.bind, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
    exact ih (bumpState a s)

theorem regShape_run_exact {see : Int} {ks sites : List Nat} {W : Regs → Regs} {fp : Footprint}
    {p : Prog} (hshape : CertiFFI.Card.Rules.Release.Export.SvebM1b.RegShape see ks sites W fp p)
    (s : State)
    (hbti : btiFault (skipState ks { s with regs := Register.SEE.set see s.regs }) = false) :
    p.run s = .ok ()
      { skipState sites (skipState ks { s with regs := Register.SEE.set see s.regs }) with
        regs := W (Register.SEE.set see s.regs) } := by
  obtain ⟨bti, rfl⟩ := hshape
  have hdec : ∀ (q : Prog),
      (IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks q).run s =
        q.run (skipState ks { s with regs := Register.SEE.set see s.regs }) := fun q => by
    unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix
    change (Prog.setRegs _ _ (IsaWitness.Forms.Impl.BtiStep.bumps ks q)).run s = _
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      set, MonadStateOf.set, EStateM.set]
    exact bumps_run_exact ks q _
  have hreg : ∀ u : State,
      (CertiFFI.Card.Rules.Release.Export.SvebM1b.regProg sites W fp).run u =
        .ok () { skipState sites u with regs := W u.regs } := fun u => by
    unfold CertiFFI.Card.Rules.Release.Export.SvebM1b.regProg
    refine (bumps_run_exact sites _ u).trans ?_
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      set, MonadStateOf.set, EStateM.set, pure, EStateM.pure, skipState_regs]
  refine (hdec _).trans ?_
  cases bti with
  | false =>
    change (CertiFFI.Card.Rules.Release.Export.SvebM1b.regProg sites W fp).run _ = _
    refine (hreg _).trans ?_
    rw [skipState_regs]
  | true =>
    change (Prog.test btiFault
      (.call (fun s => .exc (.branchTargetException (pcBits s))) fun _ =>
        CertiFFI.Card.Rules.Release.Export.SvebM1b.regProg sites W fp)
      (CertiFFI.Card.Rules.Release.Export.SvebM1b.regProg sites W fp)).run _ = _
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, hbti,
      Bool.false_eq_true, ↓reduceIte]
    refine (hreg _).trans ?_
    rw [skipState_regs]

/-- Universal `RegShape` -> `SPairM` and `hok` on `__DecodeExecute .__A64 (d.encode x)`:
handles ALL pure register/ALU/shift/mul/csel/mov/bitfield/rev instructions in one theorem. -/
theorem regShape_decodeExecute_spair
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    {form : Form} {d : FormData form} {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid d Q V)
    {S₀ Lb : SLab}
    {see : Int} {ks sites : List Nat} {W : Regs → Regs} {fp : Footprint}
    (x : d.Fields)
    (hshape : ∀ c ∈ d.cases,
      CertiFFI.Card.Rules.Release.Export.SvebM1b.RegShape see ks sites W fp (c.prog Rat x))
    (hfr : fp.Frames W)
    (hpc : Loc.field ._PC ∈ S₀.lab.pub)
    (hready : ∀ s, S₀.sinv s → UserReady form s)
    (hhalt : ∀ s, S₀.sinv s → haltedAt s.regs = false)
    (hbti : ∀ s, S₀.sinv s →
      btiFault (skipState ks { s with regs := Register.SEE.set see s.regs }) = false)
    (hpubMem : ∀ pa, Lb.lab.pubMem pa → S₀.lab.pubMem pa)
    (hpub : ∀ l ∈ Lb.lab.pub,
      (l ∈ S₀.lab.pub ∧
        (Loc.bInt .SEE :: fp).all (fun w => !w.overlaps l) = true) ∨
      ∀ s s', SLow S₀ s s' →
        Agree [l] (W (Register.SEE.set see s.regs)) (W (Register.SEE.set see s'.regs)))
    (hinv : ∀ s, S₀.sinv s → Lb.lab.inv (W (Register.SEE.set see s.regs)))
    (hsinv : ∀ s, S₀.sinv s →
      Lb.sinv ({ skipState sites (skipState ks { s with regs := Register.SEE.set see s.regs }) with
          regs := W (Register.SEE.set see s.regs) })) :
    SPairM eraseValue S₀ S₀ Lb Eq
      (__DecodeExecute (real := Rat) .__A64 (d.encode x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (d.encode x)) := by
  have hdecA64 : ∀ (pc : Int) (s : State), S₀.sinv s →
      (__DecodeA64 (real := Rat) pc (d.encode x) : SailM Unit) s =
        .ok () ({ skipState sites (skipState ks { s with regs := Register.SEE.set see s.regs }) with
            regs := W (Register.SEE.set see s.regs) }) := by
    intro pc s hs
    have hu := hready s hs
    obtain ⟨c, hc, hctx⟩ := hv.covers s hu
    have hst := hv.step
    unfold FormData.Step at hst
    have hstep : (__DecodeA64 (real := Rat) pc (d.encode x) : SailM Unit) s = (c.prog Rat x).run s := by
      split at hst
      · exact hst c hc Rat x pc s hu hctx
      · exact hst c hc Rat x pc s hu hctx
    rw [hstep]
    exact regShape_run_exact (hshape c hc) s (hbti s hs)
  have hsp : SPairM eraseValue S₀ S₀ Lb Eq
      (__DecodeExecute (real := Rat) .__A64 (d.encode x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (d.encode x)) := by
    have h1 : SPairM eraseValue
        ⟨S₀.lab, fun s => S₀.sinv s ∧ True⟩
        ⟨S₀.lab, fun s => S₀.sinv s ∧ True⟩
        Lb Eq
        (__DecodeExecute (real := Rat) .__A64 (d.encode x) : SailM Unit)
        (__DecodeExecute (real := Rat) .__A64 (d.encode x)) := by
      refine decodeExecute_spair_of_srule_R d.encode x hpc
        (fun s h _ => hready s h) hhalt
        (fun pc s e t h _ herr => by rw [hdecA64 pc s h] at herr; cases herr) ?_
      intro pc s s' _ _ hs
      unfold SPairAt
      rw [hdecA64 pc s hs.2.1, hdecA64 pc s' hs.2.2]
      refine ⟨trivial, sameObs_of_events_eq ?_ ?_, ?_, hsinv s hs.2.1, hsinv s' hs.2.2⟩
      · rw [skipState_events]; exact skipState_events ks _
      · rw [skipState_events]; exact skipState_events ks _
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro l hl
          rcases hpub l hl with ⟨hmem, hdisj⟩ | heq
          · have hsee_ov : (Loc.bInt .SEE).overlaps l = false := by
              have ha := List.all_eq_true.mp hdisj (.bInt .SEE) List.mem_cons_self
              simpa using ha
            have hfp_ov : ∀ w ∈ fp, w.overlaps l = false := by
              intro w hw
              have ha := List.all_eq_true.mp hdisj w (List.mem_cons_of_mem _ hw)
              simpa using ha
            have ha1 : Agree [l] s.regs (Register.SEE.set see s.regs) :=
              agree_of_frames (IsaWitness.Forms.Impl.BtiStep.see_frames see) s.regs
                (fun w hw => by cases hw with | head => exact hsee_ov | tail _ h => cases h)
            have ha2 : Agree [l] (Register.SEE.set see s.regs) (W (Register.SEE.set see s.regs)) :=
              agree_of_frames hfr _ hfp_ov
            have hb1 : Agree [l] s'.regs (Register.SEE.set see s'.regs) :=
              agree_of_frames (IsaWitness.Forms.Impl.BtiStep.see_frames see) s'.regs
                (fun w hw => by cases hw with | head => exact hsee_ov | tail _ h => cases h)
            have hb2 : Agree [l] (Register.SEE.set see s'.regs) (W (Register.SEE.set see s'.regs)) :=
              agree_of_frames hfr _ hfp_ov
            have h1 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts.agree_symm
              (IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans ha1 ha2)
            have h2 : Agree [l] s.regs s'.regs := fun l' hl' => by
              simp only [List.mem_singleton] at hl'; rw [hl']; exact hs.1.regs l hmem
            have h3 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans hb1 hb2
            have h12 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans h1 h2
            have h123 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans h12 h3
            exact h123 l (List.mem_singleton_self l)
          · exact heq s s' hs l (List.mem_singleton_self l)
        · rw [skipState_choiceState, skipState_choiceState, skipState_choiceState, skipState_choiceState]
          exact hs.1.choice
        · exact skipState_choiceOcc_congr sites (skipState_choiceOcc_congr ks hs.1.occ)
        · intro pa hpa
          rw [skipState_mem, skipState_mem, skipState_mem, skipState_mem]
          exact hs.1.mem pa (hpubMem pa hpa)
        · exact hinv s hs.2.1
        · exact hinv s' hs.2.2
    intro s s' hs
    have hr := h1 s s' ⟨hs.1, ⟨hs.2.1, trivial⟩, ⟨hs.2.2, trivial⟩⟩
    unfold SPairAt at hr ⊢
    cases h_1 : (__DecodeExecute (real := Rat) .__A64 (d.encode x) : SailM Unit) s <;>
      cases h_2 : (__DecodeExecute (real := Rat) .__A64 (d.encode x) : SailM Unit) s' <;>
      rw [h_1, h_2] at hr
    · exact hr
    · exact hr
    · exact hr
    · exact ⟨hr.1, hr.2.1, ⟨hr.2.2.1, hr.2.2.2.1.1, hr.2.2.2.2.1⟩⟩
  exact hsp


/-! ## 7. Generic `SelShape` -> exact post-state + `SPairM` on `__DecodeExecute` (`csel`/`csinc`/`csinv`/`csneg`) -/

/-- Exact post-state register update of a conditional select (`CSEL`/`CSINC`/`CSINV`/`CSNEG`),
including the optional SPE sample update. -/
def selExecRegs (incr invt : Bool) (o : IsaWitness.Forms.Impl.Forms.Conditional.Operands)
    (r : Regs) : Regs :=
  let taken := IsaWitness.Forms.Impl.Forms.Conditional.holds o.condition r.PSTATE
  let r1 := IsaWitness.Forms.Impl.Forms.Conditional.update (.select incr invt) taken o r
  if Register.SPESampleInFlight.get r1 then
    IsaWitness.Forms.Impl.Forms.Conditional.recordSample taken r1
  else r1

theorem selShape_run_exact {see : Int} {ks : List Nat} {incr invt : Bool}
    {o : IsaWitness.Forms.Impl.Forms.Conditional.Operands} {p : Prog}
    (hshape : CertiFFI.Card.Rules.Release.Export.KitL1.SelShape see ks incr invt o p)
    (s : State)
    (hbti : btiFault (skipState ks { s with regs := Register.SEE.set see s.regs }) = false) :
    p.run s = .ok ()
      { skipState [4095, 669] (skipState ks { s with regs := Register.SEE.set see s.regs }) with
        regs := selExecRegs incr invt o (Register.SEE.set see s.regs) } := by
  obtain ⟨bti, rfl⟩ := hshape
  have hdec : ∀ (q : Prog),
      (IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks q).run s =
        q.run (skipState ks { s with regs := Register.SEE.set see s.regs }) := fun q => by
    unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix
    change (Prog.setRegs _ _ (IsaWitness.Forms.Impl.BtiStep.bumps ks q)).run s = _
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      set, MonadStateOf.set, EStateM.set]
    exact bumps_run_exact ks q _
  have hsel : ∀ u : State,
      (IsaWitness.Forms.Impl.Forms.Conditional.execProg (.select incr invt) o).run u =
        .ok () { skipState [4095, 669] u with regs := selExecRegs incr invt o u.regs } := fun u => by
    unfold IsaWitness.Forms.Impl.Forms.Conditional.execProg
    refine (bumps_run_exact [4095, 669] _ u).trans ?_
    simp only [IsaWitness.Forms.Impl.Forms.Conditional.branchProg,
      IsaWitness.Forms.Impl.Forms.Conditional.sampleProg, selExecRegs, skipState_regs,
      CertiFFI.Card.Rules.Release.Export.SvebM1b.run_test, IsaWitness.Std.Prog.run_setRegs]
    cases IsaWitness.Forms.Impl.Forms.Conditional.holds o.condition u.regs.PSTATE <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;>
      split <;> rfl
  refine (hdec _).trans ?_
  cases bti with
  | false =>
    change (IsaWitness.Forms.Impl.Forms.Conditional.execProg (.select incr invt) o).run _ = _
    refine (hsel _).trans ?_
    rw [skipState_regs]
  | true =>
    change (Prog.test btiFault
      (.call (fun s => .exc (.branchTargetException (pcBits s))) fun _ =>
        IsaWitness.Forms.Impl.Forms.Conditional.execProg (.select incr invt) o)
      (IsaWitness.Forms.Impl.Forms.Conditional.execProg (.select incr invt) o)).run _ = _
    simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, hbti,
      Bool.false_eq_true, ↓reduceIte]
    refine (hsel _).trans ?_
    rw [skipState_regs]

private theorem frames_after_bumps (ks : List Nat) (q : Prog)
    (h : (IsaWitness.Forms.Impl.BtiStep.bumps ks q).FramesOK) : q.FramesOK := by
  induction ks with
  | nil => exact h
  | cons a ks ih => cases h with | bump h => exact ih h

open IsaWitness.Forms.Impl.Forms.Conditional in
theorem selExecRegs_frames [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    (incr invt : Bool) (o : IsaWitness.Forms.Impl.Forms.Conditional.Operands) (r : Regs)
    (s : State) (hf : (execProg (.select incr invt) o).FramesOK)
    {l : Loc}
    (hx : ∀ w ∈ IsaWitness.Forms.Impl.LdstKit.xFp o.Rd, w.overlaps l = false)
    (hspe : ∀ w ∈ IsaWitness.Forms.Impl.Forms.Conditional.sampleFootprint, w.overlaps l = false) :
    Agree [l] r (selExecRegs incr invt o r) := by
  unfold selExecRegs
  dsimp only
  unfold execProg at hf
  have ht := frames_after_bumps _ _ hf
  have hb : (branchProg (.select incr invt) (holds o.condition r.PSTATE) o).FramesOK := by
    cases ht with
    | test yes no => cases holds o.condition r.PSTATE <;> assumption
  cases hb with | setRegs hu hs =>
   cases hs with | test yes _ =>
    cases yes with | setRegs hr _ =>
      have h1 : Agree [l] r
          (IsaWitness.Forms.Impl.Forms.Conditional.update (.select incr invt)
            (IsaWitness.Forms.Impl.Forms.Conditional.holds o.condition r.PSTATE) o r) :=
        agree_of_frames (hu s) r hx
      split
      · have h2 := agree_of_frames
          (hr s)
          (IsaWitness.Forms.Impl.Forms.Conditional.update (.select incr invt)
            (IsaWitness.Forms.Impl.Forms.Conditional.holds o.condition r.PSTATE) o r) hspe
        exact IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans h1 h2
      · exact h1

/-- Universal `SelShape` -> `SPairM` on `__DecodeExecute .__A64 (d.encode x)`:
handles ALL conditional-select instructions (`CSEL`/`CSINC`/`CSINV`/`CSNEG`), including
secret-dependent `NZCV` conditions! -/
theorem selShape_decodeExecute_spair
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    {form : Form} {d : FormData form} {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid d Q V)
    {S₀ Lb : SLab}
    {see : Int} {ks : List Nat} {incr invt : Bool}
    {o : IsaWitness.Forms.Impl.Forms.Conditional.Operands}
    (x : d.Fields)
    (hshape : ∀ c ∈ d.cases,
      CertiFFI.Card.Rules.Release.Export.KitL1.SelShape see ks incr invt o (c.prog Rat x))
    (hpc : Loc.field ._PC ∈ S₀.lab.pub)
    (hready : ∀ s, S₀.sinv s → UserReady form s)
    (hhalt : ∀ s, S₀.sinv s → haltedAt s.regs = false)
    (hbti : ∀ s, S₀.sinv s →
      btiFault (skipState ks { s with regs := Register.SEE.set see s.regs }) = false)
    (hpubMem : ∀ pa, Lb.lab.pubMem pa → S₀.lab.pubMem pa)
    (hpub : ∀ l ∈ Lb.lab.pub,
      (l ∈ S₀.lab.pub ∧
        (Loc.bInt .SEE :: (IsaWitness.Forms.Impl.LdstKit.xFp o.Rd ++
          IsaWitness.Forms.Impl.Forms.Conditional.sampleFootprint)).all
          (fun w => !w.overlaps l) = true) ∨
      ∀ s s', SLow S₀ s s' →
        (IsaWitness.Forms.Impl.Forms.Conditional.execProg (.select incr invt) o).FramesOK →
        Agree [l] (selExecRegs incr invt o (Register.SEE.set see s.regs))
          (selExecRegs incr invt o (Register.SEE.set see s'.regs)))
    (hinv : ∀ s, S₀.sinv s → Lb.lab.inv (selExecRegs incr invt o (Register.SEE.set see s.regs)))
    (hsinv : ∀ s, S₀.sinv s →
      Lb.sinv { skipState [4095, 669] (skipState ks { s with regs := Register.SEE.set see s.regs }) with
        regs := selExecRegs incr invt o (Register.SEE.set see s.regs) }) :
    SPairM eraseValue S₀ S₀ Lb Eq
      (__DecodeExecute (real := Rat) .__A64 (d.encode x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (d.encode x)) := by
  have hdecA64 : ∀ (pc : Int) (s : State), S₀.sinv s →
      (__DecodeA64 (real := Rat) pc (d.encode x) : SailM Unit) s =
        .ok () { skipState [4095, 669] (skipState ks { s with regs := Register.SEE.set see s.regs }) with
          regs := selExecRegs incr invt o (Register.SEE.set see s.regs) } := by
    intro pc s hs
    have hu := hready s hs
    obtain ⟨c, hc, hctx⟩ := hv.covers s hu
    have hst := hv.step
    unfold FormData.Step at hst
    have hstep : (__DecodeA64 (real := Rat) pc (d.encode x) : SailM Unit) s = (c.prog Rat x).run s := by
      split at hst
      · exact hst c hc Rat x pc s hu hctx
      · exact hst c hc Rat x pc s hu hctx
    rw [hstep]
    exact selShape_run_exact (hshape c hc) s (hbti s hs)
  have h1 : SPairM eraseValue
      ⟨S₀.lab, fun s => S₀.sinv s ∧ True⟩
      ⟨S₀.lab, fun s => S₀.sinv s ∧ True⟩
      Lb Eq
      (__DecodeExecute (real := Rat) .__A64 (d.encode x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (d.encode x)) := by
    refine decodeExecute_spair_of_srule_R d.encode x hpc
      (fun s h _ => hready s h) hhalt
      (fun pc s e t h _ herr => by rw [hdecA64 pc s h] at herr; cases herr) ?_
    intro pc s s' _ _ hs
    unfold SPairAt
    rw [hdecA64 pc s hs.2.1, hdecA64 pc s' hs.2.2]
    refine ⟨trivial, sameObs_of_events_eq ?_ ?_, ?_, hsinv s hs.2.1, hsinv s' hs.2.2⟩
    · rw [skipState_events]; exact skipState_events ks _
    · rw [skipState_events]; exact skipState_events ks _
    · refine ⟨?_, ?_, ?_, ?_, hinv s hs.2.1, hinv s' hs.2.2⟩
      · intro l hl
        have hf : (IsaWitness.Forms.Impl.Forms.Conditional.execProg (.select incr invt) o).FramesOK := by
          obtain ⟨c, hc, _⟩ := hv.covers s (hready s hs.2.1)
          obtain ⟨b, he⟩ := hshape c hc
          have hf := hv.framesOk c hc Rat x
          rw [he] at hf
          unfold IsaWitness.Std.BtiStep.decodePrefix at hf
          cases hf with
          | setRegs _ h =>
            have hq := frames_after_bumps _ _ h
            cases b with
            | false => exact hq
            | true => cases hq with | test _ hn => exact hn
        rcases hpub l hl with ⟨hmem, hdisj⟩ | heq
        · have hsee_ov : (Loc.bInt .SEE).overlaps l = false := by
            have ha := List.all_eq_true.mp hdisj (.bInt .SEE) List.mem_cons_self
            simpa using ha
          have hx_ov : ∀ w ∈ IsaWitness.Forms.Impl.LdstKit.xFp o.Rd, w.overlaps l = false := by
            intro w hw
            have ha := List.all_eq_true.mp hdisj w (List.mem_cons_of_mem _ (List.mem_append_left _ hw))
            simpa using ha
          have hspe_ov : ∀ w ∈ IsaWitness.Forms.Impl.Forms.Conditional.sampleFootprint,
              w.overlaps l = false := by
            intro w hw
            have ha := List.all_eq_true.mp hdisj w (List.mem_cons_of_mem _ (List.mem_append_right _ hw))
            simpa using ha
          have ha1 : Agree [l] s.regs (Register.SEE.set see s.regs) :=
            agree_of_frames (IsaWitness.Forms.Impl.BtiStep.see_frames see) s.regs
              (fun w hw => by cases hw with | head => exact hsee_ov | tail _ h => cases h)
          have ha2 := selExecRegs_frames incr invt o (Register.SEE.set see s.regs) s hf hx_ov hspe_ov
          have hb1 : Agree [l] s'.regs (Register.SEE.set see s'.regs) :=
            agree_of_frames (IsaWitness.Forms.Impl.BtiStep.see_frames see) s'.regs
              (fun w hw => by cases hw with | head => exact hsee_ov | tail _ h => cases h)
          have hb2 := selExecRegs_frames incr invt o (Register.SEE.set see s'.regs) s hf hx_ov hspe_ov
          have h1 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts.agree_symm
            (IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans ha1 ha2)
          have h2 : Agree [l] s.regs s'.regs := fun l' hl' => by
            simp only [List.mem_singleton] at hl'; rw [hl']; exact hs.1.regs l hmem
          have h3 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans hb1 hb2
          have h12 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans h1 h2
          have h123 := IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans h12 h3
          exact h123 l (List.mem_singleton_self l)
        · exact heq s s' hs hf l (List.mem_singleton_self l)
      · rw [skipState_choiceState, skipState_choiceState, skipState_choiceState, skipState_choiceState]
        exact hs.1.choice
      · exact skipState_choiceOcc_congr [4095, 669] (skipState_choiceOcc_congr ks hs.1.occ)
      · intro pa hpa
        rw [skipState_mem, skipState_mem, skipState_mem, skipState_mem]
        exact hs.1.mem pa (hpubMem pa hpa)
  intro s s' hs
  have hr := h1 s s' ⟨hs.1, ⟨hs.2.1, trivial⟩, ⟨hs.2.2, trivial⟩⟩
  unfold SPairAt at hr ⊢
  cases h_1 : (__DecodeExecute (real := Rat) .__A64 (d.encode x) : SailM Unit) s <;>
    cases h_2 : (__DecodeExecute (real := Rat) .__A64 (d.encode x) : SailM Unit) s' <;>
    rw [h_1, h_2] at hr
  · exact hr
  · exact hr
  · exact hr
  · exact ⟨hr.1, hr.2.1, ⟨hr.2.2.1, hr.2.2.2.1.1, hr.2.2.2.2.1⟩⟩

end CertiFFI.Card.Rules.Release.Export.KitTwoRunStep
end
