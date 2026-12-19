/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Grades.Interface.CT0
public import CertiFFI.Grades.Interface.CT1
public import CertiFFI.Grades.Interface.CT2
public import CertiFFI.Grades.Interface.Fault
public import CertiFFI.Grades.Interface.ClaimCard

/-!
# Observer Coverage, TimingRec Mapping & Multi-Step CT0 Lifting Lemmas (D1634)

Proves:
1. `gradeSlot_eq_some_eraseValue` / `gradeCovered_all`: every `Event` is
   classified by `gradeSlot` (so `GradeCovered` is a tautology here, serving as
   a completeness guard if new `Event` constructors are added).
2. `GradeTimingRec.ofEvent_eraseValue`, `GradeTimingRec.ofEvent_eraseFull`, &
   `gradeTimingObs_of_gradeCycleObs`: relates `gradeCycleObs` to payload- and
   tag-free `GradeTimingRec` (`TimingRec` over `OrderedEventV2`).
3. Bounded-step lifts `traceEq_of_twoRunStepP_seq` and `ct0_of_twoRunStep`.
4. Full-run lifts (`runToHalt_eq_of_twoRunStepFullP_seq`,
   `runToHalt_exists_of_twoRunStepFullP_seq`,
   `runToHalt_exists_rev_of_twoRunStepFullP_seq`,
   `progress_of_twoRunStepFullP_seq`, `ct0Full_of_twoRunStepFull`).
-/
public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std
namespace CertiFFI.Grades
set_option autoImplicit false

theorem gradeSlot_eq_some_eraseValue (e : Event) :
    gradeSlot e = some (gradeEraseValue e) := by
  cases e <;> rfl

/-- `GradeCovered` is a tautology for `gradeSlot` because all 10 `Event`
    constructors are handled; retained as a completeness guard. -/
theorem gradeCovered_all (es : List Event) : GradeCovered es := by
  unfold GradeCovered
  intro hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨e, _, he⟩
  rw [gradeSlot_eq_some_eraseValue] at he
  simp at he

theorem gradeCut_of_append {s t : State} {es : List Event}
    (happ : t.events.toList = s.events.toList ++ es) : GradeCut s t es :=
  ⟨happ, gradeCovered_all es⟩

/-- `GradeTimingRec.ofEvent` ignores written payload and tag values. -/
theorem GradeTimingRec.ofEvent_eraseValue (e : Event) :
    GradeTimingRec.ofEvent (gradeEraseValue e) = GradeTimingRec.ofEvent e := by
  cases e with
  | memWrite pa n va k v tag => cases k <;> rfl
  | _ => rfl

/-- `GradeTimingRec.ofEvent` also ignores `gradeEraseFull`. -/
theorem GradeTimingRec.ofEvent_eraseFull (e : Event) :
    GradeTimingRec.ofEvent (gradeEraseFull e) = GradeTimingRec.ofEvent e := by
  cases e with
  | memWrite pa n va k v tag => cases k <;> rfl
  | _ => rfl

/-- Equal `gradeCycleObs` implies equal `gradeTimingObs` (`TimingRec` over
    `OrderedEventV2` in `security-grades-approved.md`). -/
theorem gradeTimingObs_of_gradeCycleObs {s₁ t₁ s₂ t₂ : State}
    (h : gradeCycleObs s₁ t₁ = gradeCycleObs s₂ t₂) :
    gradeTimingObs s₁ t₁ = gradeTimingObs s₂ t₂ := by
  have hpc := congrArg Prod.fst h
  have hes := congrArg (List.map GradeTimingRec.ofEvent ∘ Prod.snd) h
  simp only [gradeCycleObs, Function.comp, List.map_map] at hpc hes
  have he : (GradeTimingRec.ofEvent ∘ gradeEraseValue) = GradeTimingRec.ofEvent :=
    funext GradeTimingRec.ofEvent_eraseValue
  rw [he] at hes
  simp only [gradeTimingObs, hpc, hes]

/-- Inductive lift from a sequence of policy-updating `TwoRunStepP` steps
    `πs k → πs (k + 1)` to `n`-step trace equality. -/
theorem traceEq_of_twoRunStepP_seq {step : StepRel} {πs : Nat → SecPolicy}
    {inv : State → Prop}
    (hstep : ∀ k, TwoRunStepP step (πs k) (πs (k + 1)) inv) :
    ∀ (n k : Nat) (s₁ s₂ t₁ t₂ : State) (obs₁ obs₂ : TraceObs),
      inv s₁ → inv s₂ → LowEq (πs k) s₁ s₂ →
      RunN step n s₁ t₁ obs₁ → RunN step n s₂ t₂ obs₂ →
      obs₁ = obs₂ := by
  intro n
  induction n with
  | zero =>
    intro k s₁ s₂ t₁ t₂ obs₁ obs₂ _ _ _ hr₁ hr₂
    cases hr₁; cases hr₂; rfl
  | succ n ih =>
    intro k s₁ s₂ t₁ t₂ obs₁ obs₂ hi₁ hi₂ hlow hr₁ hr₂
    cases hr₁ with
    | succ hs₁ hr₁' =>
      cases hr₂ with
      | succ hs₂ hr₂' =>
        have ⟨hobs, hlow', him₁, him₂⟩ := hstep k _ _ _ _ hi₁ hi₂ hlow hs₁ hs₂
        have htail := ih (k + 1) _ _ _ _ _ _ him₁ him₂ hlow' hr₁' hr₂'
        rw [hobs, htail]

/-- Bounded-step CT0 lift: fixed-policy `TwoRunStep` implies `CT0`. -/
theorem ct0_of_twoRunStep {step : StepRel} {π : SecPolicy} {inv : State → Prop}
    (hstep : TwoRunStep step π inv) : CT0 step π inv := by
  intro n s₁ s₂ t₁ t₂ obs₁ obs₂ hi₁ hi₂ hlow hr₁ hr₂
  exact traceEq_of_twoRunStepP_seq (πs := fun _ => π) (fun _ => hstep)
    n 0 s₁ s₂ t₁ t₂ obs₁ obs₂ hi₁ hi₂ hlow hr₁ hr₂

/-- Policy-updating lift: full runs to `halt` from `LowEq (SecPolicy.ofLocs ...)`
    states have equal length, identical `TraceObs`, and equal final PC. -/
theorem runToHalt_eq_of_twoRunStepFullP_seq {step : StepRel}
    {pubs : Nat → List Loc} {pubMems : Nat → Nat → Prop}
    {inv halt : State → Prop}
    (hstep : ∀ k, TwoRunStepFullP step (pubs k) (pubMems k)
      (pubs (k + 1)) (pubMems (k + 1)) inv)
    (hhalt : ∀ k, HaltLowDet (SecPolicy.ofLocs (pubs k) (pubMems k)) inv halt) :
    ∀ {n₁ n₂ k : Nat} {s₁ s₂ t₁ t₂ : State} {obs₁ obs₂ : TraceObs},
      inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs (pubs k) (pubMems k)) s₁ s₂ →
      RunToHalt step halt n₁ s₁ t₁ obs₁ →
      RunToHalt step halt n₂ s₂ t₂ obs₂ →
      n₁ = n₂ ∧ obs₁ = obs₂ ∧ t₁.regs._PC = t₂.regs._PC := by
  intro n₁
  induction n₁ with
  | zero =>
    intro n₂ k s₁ s₂ t₁ t₂ obs₁ obs₂ hi₁ hi₂ hlow hr₁ hr₂
    cases hr₁ with
    | done hh₁ =>
      have hh₂ : halt s₂ := (hhalt k s₁ s₂ hi₁ hi₂ hlow).mp hh₁
      cases hr₂ with
      | done _ => exact ⟨rfl, rfl, hlow.1⟩
      | step hnh₂ _ _ => exact absurd hh₂ hnh₂
  | succ n₁ ih =>
    intro n₂ k s₁ s₂ t₁ t₂ obs₁ obs₂ hi₁ hi₂ hlow hr₁ hr₂
    cases hr₁ with
    | step hnh₁ hs₁ hr₁' =>
      have hnh₂ : ¬ halt s₂ := fun hh₂ => hnh₁ ((hhalt k s₁ s₂ hi₁ hi₂ hlow).mpr hh₂)
      cases hr₂ with
      | done hh₂ => exact absurd hh₂ hnh₂
      | step _ hs₂ hr₂' =>
        have ⟨hobs, hlow', him₁, him₂⟩ := (hstep k).1 _ _ _ _ hi₁ hi₂ hlow hs₁ hs₂
        have ⟨hn, htail, hpc⟩ := ih him₁ him₂ hlow' hr₁' hr₂'
        exact ⟨congrArg Nat.succ hn, by rw [hobs, htail], hpc⟩

/-- Policy-updating lift (forward): if `s₁` has a halting run, any low-equivalent
    `s₂` also has a halting run. -/
theorem runToHalt_exists_of_twoRunStepFullP_seq {step : StepRel}
    {pubs : Nat → List Loc} {pubMems : Nat → Nat → Prop}
    {inv halt : State → Prop}
    (hstep : ∀ k, TwoRunStepFullP step (pubs k) (pubMems k)
      (pubs (k + 1)) (pubMems (k + 1)) inv)
    (hhalt : ∀ k, HaltLowDet (SecPolicy.ofLocs (pubs k) (pubMems k)) inv halt) :
    ∀ {n₁ k : Nat} {s₁ s₂ t₁ : State} {obs₁ : TraceObs},
      inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs (pubs k) (pubMems k)) s₁ s₂ →
      RunToHalt step halt n₁ s₁ t₁ obs₁ →
      ∃ n₂ t₂ obs₂, RunToHalt step halt n₂ s₂ t₂ obs₂ := by
  intro n₁
  induction n₁ with
  | zero =>
    intro k s₁ s₂ t₁ obs₁ hi₁ hi₂ hlow hr₁
    cases hr₁ with
    | done hh₁ =>
      exact ⟨0, s₂, [], RunToHalt.done ((hhalt k s₁ s₂ hi₁ hi₂ hlow).mp hh₁)⟩
  | succ n₁ ih =>
    intro k s₁ s₂ t₁ obs₁ hi₁ hi₂ hlow hr₁
    cases hr₁ with
    | step hnh₁ hs₁ hr₁' =>
      have hnh₂ : ¬ halt s₂ := fun hh₂ => hnh₁ ((hhalt k s₁ s₂ hi₁ hi₂ hlow).mpr hh₂)
      obtain ⟨m₂, hs₂⟩ := ((hstep k).2 s₁ s₂ hi₁ hi₂ hlow).mp ⟨_, hs₁⟩
      have ⟨_, hlow', him₁, him₂⟩ := (hstep k).1 _ _ _ _ hi₁ hi₂ hlow hs₁ hs₂
      obtain ⟨n₂, t₂, obs₂, hr₂'⟩ := ih him₁ him₂ hlow' hr₁'
      exact ⟨n₂ + 1, t₂, gradeCycleObs s₂ m₂ :: obs₂, RunToHalt.step hnh₂ hs₂ hr₂'⟩

/-- Policy-updating lift (reverse): if `s₂` has a halting run, any low-equivalent
    `s₁` also has a halting run (no symmetry lemma on `Agree` required). -/
theorem runToHalt_exists_rev_of_twoRunStepFullP_seq {step : StepRel}
    {pubs : Nat → List Loc} {pubMems : Nat → Nat → Prop}
    {inv halt : State → Prop}
    (hstep : ∀ k, TwoRunStepFullP step (pubs k) (pubMems k)
      (pubs (k + 1)) (pubMems (k + 1)) inv)
    (hhalt : ∀ k, HaltLowDet (SecPolicy.ofLocs (pubs k) (pubMems k)) inv halt) :
    ∀ {n₂ k : Nat} {s₁ s₂ t₂ : State} {obs₂ : TraceObs},
      inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs (pubs k) (pubMems k)) s₁ s₂ →
      RunToHalt step halt n₂ s₂ t₂ obs₂ →
      ∃ n₁ t₁ obs₁, RunToHalt step halt n₁ s₁ t₁ obs₁ := by
  intro n₂
  induction n₂ with
  | zero =>
    intro k s₁ s₂ t₂ obs₂ hi₁ hi₂ hlow hr₂
    cases hr₂ with
    | done hh₂ =>
      exact ⟨0, s₁, [], RunToHalt.done ((hhalt k s₁ s₂ hi₁ hi₂ hlow).mpr hh₂)⟩
  | succ n₂ ih =>
    intro k s₁ s₂ t₂ obs₂ hi₁ hi₂ hlow hr₂
    cases hr₂ with
    | step hnh₂ hs₂ hr₂' =>
      have hnh₁ : ¬ halt s₁ := fun hh₁ => hnh₂ ((hhalt k s₁ s₂ hi₁ hi₂ hlow).mp hh₁)
      obtain ⟨m₁, hs₁⟩ := ((hstep k).2 s₁ s₂ hi₁ hi₂ hlow).mpr ⟨_, hs₂⟩
      have ⟨_, hlow', him₁, him₂⟩ := (hstep k).1 _ _ _ _ hi₁ hi₂ hlow hs₁ hs₂
      obtain ⟨n₁, t₁, obs₁, hr₁'⟩ := ih him₁ him₂ hlow' hr₂'
      exact ⟨n₁ + 1, t₁, gradeCycleObs s₁ m₁ :: obs₁, RunToHalt.step hnh₁ hs₁ hr₁'⟩

/-- Policy-updating lift: step-progress equivalence along `n`-step prefixes. -/
theorem progress_of_twoRunStepFullP_seq {step : StepRel}
    {pubs : Nat → List Loc} {pubMems : Nat → Nat → Prop}
    {inv : State → Prop}
    (hstep : ∀ k, TwoRunStepFullP step (pubs k) (pubMems k)
      (pubs (k + 1)) (pubMems (k + 1)) inv) :
    ∀ {n k : Nat} {s₁ s₂ t₁ t₂ : State} {obs₁ obs₂ : TraceObs},
      inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs (pubs k) (pubMems k)) s₁ s₂ →
      RunN step n s₁ t₁ obs₁ → RunN step n s₂ t₂ obs₂ →
      ((∃ u₁, step t₁ u₁) ↔ (∃ u₂, step t₂ u₂)) := by
  intro n
  induction n with
  | zero =>
    intro k s₁ s₂ t₁ t₂ obs₁ obs₂ hi₁ hi₂ hlow hr₁ hr₂
    cases hr₁; cases hr₂
    exact (hstep k).2 s₁ s₂ hi₁ hi₂ hlow
  | succ n ih =>
    intro k s₁ s₂ t₁ t₂ obs₁ obs₂ hi₁ hi₂ hlow hr₁ hr₂
    cases hr₁ with
    | succ hs₁ hr₁' =>
      cases hr₂ with
      | succ hs₂ hr₂' =>
        have ⟨_, hlow', him₁, him₂⟩ := (hstep k).1 _ _ _ _ hi₁ hi₂ hlow hs₁ hs₂
        exact ih him₁ him₂ hlow' hr₁' hr₂'

/-- **Canonical multi-step CT0Full lift**: fixed-policy `TwoRunStepFull` plus
    `HaltLowDet` implies full-run `CT0Full`. -/
theorem ct0Full_of_twoRunStepFull {step : StepRel}
    {pub : List Loc} {pubMem : Nat → Prop} {inv halt : State → Prop}
    (hstep : TwoRunStepFull step pub pubMem inv)
    (hhalt : HaltLowDet (SecPolicy.ofLocs pub pubMem) inv halt) :
    CT0Full step pub pubMem inv halt := by
  refine ⟨?_, ?_, ?_⟩
  · intro n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂ hi₁ hi₂ hlow hr₁ hr₂
    exact runToHalt_eq_of_twoRunStepFullP_seq
      (pubs := fun _ => pub) (pubMems := fun _ => pubMem)
      (fun _ => hstep) (fun _ => hhalt) (k := 0) hi₁ hi₂ hlow hr₁ hr₂
  · intro s₁ s₂ hi₁ hi₂ hlow
    constructor
    · rintro ⟨n₁, t₁, obs₁, hr₁⟩
      exact runToHalt_exists_of_twoRunStepFullP_seq
        (pubs := fun _ => pub) (pubMems := fun _ => pubMem)
        (fun _ => hstep) (fun _ => hhalt) (k := 0) hi₁ hi₂ hlow hr₁
    · rintro ⟨n₂, t₂, obs₂, hr₂⟩
      exact runToHalt_exists_rev_of_twoRunStepFullP_seq
        (pubs := fun _ => pub) (pubMems := fun _ => pubMem)
        (fun _ => hstep) (fun _ => hhalt) (k := 0) hi₁ hi₂ hlow hr₂
  · intro n s₁ s₂ t₁ t₂ obs₁ obs₂ hi₁ hi₂ hlow hr₁ hr₂
    exact progress_of_twoRunStepFullP_seq
      (pubs := fun _ => pub) (pubMems := fun _ => pubMem)
      (fun _ => hstep) (k := 0) hi₁ hi₂ hlow hr₁ hr₂


/-- Every `RunToHalt` ends in a state satisfying `halt`. -/
theorem runToHalt_halted {step : StepRel} {halt : State → Prop}
    {n : Nat} {s t : State} {obs : TraceObs}
    (h : RunToHalt step halt n s t obs) : halt t := by
  induction h with
  | done hh => exact hh
  | step _ _ _ ih => exact ih

/-- Every `RunToHalt` induces an underlying `RunN`. -/
theorem runToHalt_to_runN {step : StepRel} {halt : State → Prop}
    {n : Nat} {s t : State} {obs : TraceObs}
    (h : RunToHalt step halt n s t obs) : RunN step n s t obs := by
  induction h with
  | done _ => exact RunN.zero _
  | step _ hs _ ih => exact RunN.succ hs ih

/-- Hierarchy: `CT1` implies `CT0Full`. -/
theorem ct1_implies_ct0Full {cfg step pub pubMem inv halted inW ditA fet ditC noS noOut}
    (h : CT1 cfg step pub pubMem inv halted inW ditA fet ditC noS noOut) :
    CT0Full step pub pubMem inv halted := h.2.1

/-- Hierarchy: `CT2_R4` implies `CT2_R0`. -/
theorem ct2_r4_implies_r0 {step pub pubMem inv halted abi allG nzcv fp sve uFp noS}
    (h : CT2_R4 step pub pubMem inv halted abi allG nzcv fp sve uFp noS) :
    CT2_R0 step pub pubMem inv halted abi allG := h.1.1.1.1

/-- Hierarchy: `FR1` implies `FR0`. -/
theorem fr1_implies_fr0 {step inv halted acc ki rc sp}
    (h : FR1 step inv halted acc ki rc sp) :
    FR0 step inv halted acc sp := h.1


/-- Policy-updating lift (MED-4): `TwoRunStepFullP` sequence implies prefix
    trace equality, PC equality, and step-progress equivalence along `RunN`. -/
theorem runN_obs_pc_progress_of_twoRunStepFullP_seq {step : StepRel}
    {pubs : Nat → List Loc} {pubMems : Nat → Nat → Prop}
    {inv : State → Prop}
    (hstep : ∀ k, TwoRunStepFullP step (pubs k) (pubMems k)
      (pubs (k + 1)) (pubMems (k + 1)) inv) :
    ∀ {n k : Nat} {s₁ s₂ t₁ t₂ : State} {obs₁ obs₂ : TraceObs},
      inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs (pubs k) (pubMems k)) s₁ s₂ →
      RunN step n s₁ t₁ obs₁ → RunN step n s₂ t₂ obs₂ →
      obs₁ = obs₂ ∧ t₁.regs._PC = t₂.regs._PC ∧
      ((∃ u₁, step t₁ u₁) ↔ (∃ u₂, step t₂ u₂)) := by
  intro n
  induction n with
  | zero =>
    intro k s₁ s₂ t₁ t₂ obs₁ obs₂ hi₁ hi₂ hlow hr₁ hr₂
    cases hr₁; cases hr₂
    exact ⟨rfl, hlow.1, (hstep k).2 s₁ s₂ hi₁ hi₂ hlow⟩
  | succ n ih =>
    intro k s₁ s₂ t₁ t₂ obs₁ obs₂ hi₁ hi₂ hlow hr₁ hr₂
    cases hr₁ with
    | succ hs₁ hr₁' =>
      cases hr₂ with
      | succ hs₂ hr₂' =>
        have ⟨hobs, hlow', him₁, him₂⟩ := (hstep k).1 _ _ _ _ hi₁ hi₂ hlow hs₁ hs₂
        have ⟨htail, hpc, hprog⟩ := ih him₁ him₂ hlow' hr₁' hr₂'
        exact ⟨by rw [hobs, htail], hpc, hprog⟩

/-- Policy-updating lift (MED-4): `TwoRunStepFullP` sequence plus `HaltLowDet`
    implies `CT0Full` at step 0. -/
theorem ct0Full_of_twoRunStepFullP_seq {step : StepRel}
    {pubs : Nat → List Loc} {pubMems : Nat → Nat → Prop}
    {inv halt : State → Prop}
    (hstep : ∀ k, TwoRunStepFullP step (pubs k) (pubMems k)
      (pubs (k + 1)) (pubMems (k + 1)) inv)
    (hhalt : ∀ k, HaltLowDet (SecPolicy.ofLocs (pubs k) (pubMems k)) inv halt) :
    CT0Full step (pubs 0) (pubMems 0) inv halt := by
  refine ⟨?_, ?_, ?_⟩
  · intro n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂ hi₁ hi₂ hlow hr₁ hr₂
    exact runToHalt_eq_of_twoRunStepFullP_seq hstep hhalt (k := 0) hi₁ hi₂ hlow hr₁ hr₂
  · intro s₁ s₂ hi₁ hi₂ hlow
    constructor
    · rintro ⟨n₁, t₁, obs₁, hr₁⟩
      exact runToHalt_exists_of_twoRunStepFullP_seq hstep hhalt (k := 0) hi₁ hi₂ hlow hr₁
    · rintro ⟨n₂, t₂, obs₂, hr₂⟩
      exact runToHalt_exists_rev_of_twoRunStepFullP_seq hstep hhalt (k := 0) hi₁ hi₂ hlow hr₂
  · intro n s₁ s₂ t₁ t₂ obs₁ obs₂ hi₁ hi₂ hlow hr₁ hr₂
    exact progress_of_twoRunStepFullP_seq hstep (k := 0) hi₁ hi₂ hlow hr₁ hr₂

/-- `ReturnTo retPC` is automatically low-determined for every `SecPolicy`. -/
theorem haltLowDet_returnTo (π : SecPolicy) (inv : State → Prop) (retPC : BitVec 64) :
    HaltLowDet π inv (ReturnTo retPC) := by
  intro s₁ s₂ _ _ hlow
  simp [ReturnTo, hlow.1]

/-- **Canonical policy-updating lift (HIGH-3 + MED-4)**: a sequence of
    `TwoRunStepFullP` steps implies `CT0ToReturn` for ANY public `retPC`
    (no external `HaltLowDet` hypothesis required). -/
theorem ct0ToReturn_of_twoRunStepFullP_seq {step : StepRel}
    {pubs : Nat → List Loc} {pubMems : Nat → Nat → Prop}
    {inv : State → Prop} (retPC : BitVec 64)
    (hstep : ∀ k, TwoRunStepFullP step (pubs k) (pubMems k)
      (pubs (k + 1)) (pubMems (k + 1)) inv) :
    CT0ToReturn step (pubs 0) (pubMems 0) inv retPC := by
  have hhalt := fun k => haltLowDet_returnTo (SecPolicy.ofLocs (pubs k) (pubMems k)) inv retPC
  refine ⟨?_, ?_, ?_⟩
  · intro n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂ hi₁ hi₂ hlow hr₁ hr₂
    exact runToHalt_eq_of_twoRunStepFullP_seq hstep hhalt (k := 0) hi₁ hi₂ hlow hr₁ hr₂
  · intro s₁ s₂ hi₁ hi₂ hlow
    constructor
    · rintro ⟨n₁, t₁, obs₁, hr₁⟩
      exact runToHalt_exists_of_twoRunStepFullP_seq hstep hhalt (k := 0) hi₁ hi₂ hlow hr₁
    · rintro ⟨n₂, t₂, obs₂, hr₂⟩
      exact runToHalt_exists_rev_of_twoRunStepFullP_seq hstep hhalt (k := 0) hi₁ hi₂ hlow hr₂
  · intro n s₁ s₂ t₁ t₂ obs₁ obs₂ hi₁ hi₂ hlow hr₁ hr₂
    exact runN_obs_pc_progress_of_twoRunStepFullP_seq hstep (k := 0) hi₁ hi₂ hlow hr₁ hr₂

/-- Fixed-policy specialization: `TwoRunStepFull` implies `CT0ToReturn`. -/
theorem ct0ToReturn_of_twoRunStepFull {step : StepRel}
    {pub : List Loc} {pubMem : Nat → Prop} {inv : State → Prop}
    (retPC : BitVec 64) (hstep : TwoRunStepFull step pub pubMem inv) :
    CT0ToReturn step pub pubMem inv retPC :=
  ct0ToReturn_of_twoRunStepFullP_seq (pubs := fun _ => pub) (pubMems := fun _ => pubMem)
    retPC (fun _ => hstep)


/-- Policy-updating lift (MED-1): `TwoRunStepFullP` sequence implies prefix
    trace, PC, and step-progress equivalence on `RunNBeforeHalt` prefixes. -/
theorem runNBeforeHalt_obs_pc_progress_of_twoRunStepFullP_seq {step : StepRel}
    {pubs : Nat → List Loc} {pubMems : Nat → Nat → Prop}
    {inv halt : State → Prop}
    (hstep : ∀ k, TwoRunStepFullP step (pubs k) (pubMems k)
      (pubs (k + 1)) (pubMems (k + 1)) inv) :
    ∀ {n k : Nat} {s₁ s₂ t₁ t₂ : State} {obs₁ obs₂ : TraceObs},
      inv s₁ → inv s₂ → LowEq (SecPolicy.ofLocs (pubs k) (pubMems k)) s₁ s₂ →
      RunNBeforeHalt step halt n s₁ t₁ obs₁ →
      RunNBeforeHalt step halt n s₂ t₂ obs₂ →
      obs₁ = obs₂ ∧ t₁.regs._PC = t₂.regs._PC ∧
      ((∃ u₁, step t₁ u₁) ↔ (∃ u₂, step t₂ u₂)) := by
  intro n
  induction n with
  | zero =>
    intro k s₁ s₂ t₁ t₂ obs₁ obs₂ hi₁ hi₂ hlow hr₁ hr₂
    cases hr₁; cases hr₂
    exact ⟨rfl, hlow.1, (hstep k).2 s₁ s₂ hi₁ hi₂ hlow⟩
  | succ n ih =>
    intro k s₁ s₂ t₁ t₂ obs₁ obs₂ hi₁ hi₂ hlow hr₁ hr₂
    cases hr₁ with
    | succ _ hs₁ hr₁' =>
      cases hr₂ with
      | succ _ hs₂ hr₂' =>
        have ⟨hobs, hlow', him₁, him₂⟩ := (hstep k).1 _ _ _ _ hi₁ hi₂ hlow hs₁ hs₂
        have ⟨htail, hpc, hprog⟩ := ih him₁ him₂ hlow' hr₁' hr₂'
        exact ⟨by rw [hobs, htail], hpc, hprog⟩

/-- **Canonical policy-updating lift (MED-1 + HIGH-3 + MED-4)**:
    a `TwoRunStepFullP` sequence plus `∀ s, inv s → ¬ ReturnTo retPC s`
    implies `CT0Return` (stops at return; never quantifies past `retPC`). -/
theorem ct0Return_of_twoRunStepFullP_seq {step : StepRel}
    {pubs : Nat → List Loc} {pubMems : Nat → Nat → Prop}
    {inv : State → Prop} (retPC : BitVec 64)
    (hstart : ∀ s : State, inv s → ¬ ReturnTo retPC s)
    (hstep : ∀ k, TwoRunStepFullP step (pubs k) (pubMems k)
      (pubs (k + 1)) (pubMems (k + 1)) inv) :
    CT0Return step (pubs 0) (pubMems 0) inv retPC := by
  have hhalt := fun k => haltLowDet_returnTo (SecPolicy.ofLocs (pubs k) (pubMems k)) inv retPC
  refine ⟨hstart, ?_, ?_, ?_⟩
  · intro n₁ n₂ s₁ s₂ t₁ t₂ obs₁ obs₂ hi₁ hi₂ hlow hr₁ hr₂
    exact runToHalt_eq_of_twoRunStepFullP_seq hstep hhalt (k := 0) hi₁ hi₂ hlow hr₁ hr₂
  · intro s₁ s₂ hi₁ hi₂ hlow
    constructor
    · rintro ⟨n₁, t₁, obs₁, hr₁⟩
      exact runToHalt_exists_of_twoRunStepFullP_seq hstep hhalt (k := 0) hi₁ hi₂ hlow hr₁
    · rintro ⟨n₂, t₂, obs₂, hr₂⟩
      exact runToHalt_exists_rev_of_twoRunStepFullP_seq hstep hhalt (k := 0) hi₁ hi₂ hlow hr₂
  · intro n s₁ s₂ t₁ t₂ obs₁ obs₂ hi₁ hi₂ hlow hr₁ hr₂
    exact runNBeforeHalt_obs_pc_progress_of_twoRunStepFullP_seq hstep (k := 0)
      hi₁ hi₂ hlow hr₁ hr₂

/-- Fixed-policy specialization: `TwoRunStepFull` implies `CT0Return`. -/
theorem ct0Return_of_twoRunStepFull {step : StepRel}
    {pub : List Loc} {pubMem : Nat → Prop} {inv : State → Prop}
    (retPC : BitVec 64)
    (hstart : ∀ s : State, inv s → ¬ ReturnTo retPC s)
    (hstep : TwoRunStepFull step pub pubMem inv) :
    CT0Return step pub pubMem inv retPC :=
  ct0Return_of_twoRunStepFullP_seq (pubs := fun _ => pub) (pubMems := fun _ => pubMem)
    retPC hstart (fun _ => hstep)

/-- Hierarchy: canonical `CT1Spec` implies `CT0Return`. -/
theorem ct1Spec_implies_ct0Return {cfg img win step pub pubMem inv retPC}
    (h : CT1Spec cfg img win step pub pubMem inv retPC) :
    CT0Return step pub pubMem inv retPC := h.2.2.1

/-- Hierarchy: canonical `CT2_R4_Spec` implies `CT2_R0_Spec`. -/
theorem ct2_r4_spec_implies_r0 {img step pub pubMem inv retPC pol}
    (h : CT2_R4_Spec img step pub pubMem inv retPC pol) :
    CT2_R0_Spec step pub pubMem inv retPC pol := h.1.1.1.1

/-- Hierarchy: canonical `FR1_Spec` implies `FR0_Spec`. -/
theorem fr1_spec_implies_fr0 {step inv retPC abortPC ran acc ki rc sp}
    (h : FR1_Spec step inv retPC abortPC ran acc ki rc sp) :
    FR0_Spec step inv retPC abortPC ran acc sp := h.1


/-- **Canonical policy-updating lift (HIGH-E + MED-1 + MED-4 + MED-6)**:
    `InvAdmissible` + `∀ s, inv s → ¬ ReturnTo retPC s` + `TwoRunStepFullP`
    sequence implies `CT0G`. -/
theorem ct0G_of_twoRunStepFullP_seq {step : StepRel}
    {pubs : Nat → List Loc} {pubMems : Nat → Nat → Prop}
    {inv : State → Prop} (retPC : BitVec 64)
    (hinv : InvAdmissible (SecPolicy.ofLocs (pubs 0) (pubMems 0)) inv)
    (hstart : ∀ s : State, inv s → ¬ ReturnTo retPC s)
    (hstep : ∀ k, TwoRunStepFullP step (pubs k) (pubMems k)
      (pubs (k + 1)) (pubMems (k + 1)) inv) :
    CT0G step (pubs 0) (pubMems 0) inv retPC :=
  ⟨hinv, ct0Return_of_twoRunStepFullP_seq retPC hstart hstep⟩

theorem ct1G_implies_ct0G {cfg img win step pub pubMem inv retPC}
    (h : CT1G cfg img win step pub pubMem inv retPC) :
    CT0G step pub pubMem inv retPC := h.2.2.1

theorem ct2_r4_g_implies_r0 {img step pub pubMem inv retPC pol regs}
    (h : CT2_R4_G img step pub pubMem inv retPC pol regs) :
    CT2_R0_G img step pub pubMem inv retPC pol regs := h.1.1.1.1

theorem fr1_g_implies_fr0 {step inv c1 c2 retPC abortPC sp}
    (h : FR1_G step inv c1 c2 retPC abortPC sp) :
    FR0_G step inv c1 retPC abortPC sp := h.1


/-- **MED-V1**: the canonical Sail cycle relation `modelCycleStep real` is
    deterministic. -/
theorem modelCycleStep_det (real : Type) [SailReal real] :
    StepDet (modelCycleStep real) := by
  intro s t u h₁ h₂
  unfold modelCycleStep at h₁ h₂
  rw [h₁] at h₂
  cases h₂
  rfl

end CertiFFI.Grades
