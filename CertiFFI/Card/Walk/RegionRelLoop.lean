/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.RegionLoop
public import CertiFFI.Card.Walk.CT1Lift

/-!
# `CertiFFI.Card.Walk.RegionRelLoop`: generic relational CT0 chain/loop/DAG combinators (D2934)

Relational twins of `CertiFFI.Card.Walk.RegionLoop` over `Region.RelContract` plus composable
`LockstepCert` schedules directly yielding `CertiFFI.Card.Rules.Release.TwoRun.CT0ClaimV`:
1. `relContract_weaken` / `relContract_of_step`: adapt and lift single-step relational proofs.
2. `relContract_chain`: composes `n` consecutive `RelContract` steps (straight-line CT fns).
3. `relContract_loop` / `relContract_dowhile` / `relContract_guarded_loop`: fixed-public-trip-count
   and public-guarded relational loops without path explosion.
4. `relContract_call` / `ct1RelCert_seq` / `ct1RelCert_of_relContract`: bottom-up acyclic
   call-DAG composition pairing CT0 (`RelContract`) with CT1 (`CT1KernelCert` + `DIT = 1`).
5. `PairTrace` / `PairObs`: concrete reflexive & transitive `SameObs`-preserving trace relation
   for `Region.RelContract`'s `Obs` parameter.
6. `LockstepCert`: composable `(steps, sched)` certificate (`refl`, `single`, `seq`, `chain`,
   `loop`, `dowhile`, `call`) extracting canonical `CT0ClaimV` and `CT1KernelCert ∧ CT0ClaimV`.
-/

@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.RegionRelLoop
open Sail Sail.ConcurrencyInterfaceV1
open CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.CT1Lift
open CertiFFI.Card.Walk.TwoRunTable
open CertiFFI.Card.Walk.Listing
open CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false

/-! ## 1. Weakening and single-step lifters for `Region.RelContract` -/

/-- Strengthen pre/Rel and weaken post/Rel'/Obs on a `Region.RelContract`. -/
theorem relContract_weaken {E : Env} {entryPC exitPC : BitVec 64}
    {P₁ P₂ Q₁ Q₂ : State → Prop}
    {Rel₁ Rel₂ Rel₁' Rel₂' : State → State → Prop}
    {Obs₁ Obs₂ : State → State → State → State → Prop}
    (c : RelContract E entryPC exitPC P₁ Q₁ Rel₁ Rel₁' Obs₁)
    (hP : ∀ s, P₂ s → P₁ s)
    (hQ : ∀ s, Q₁ s → Q₂ s)
    (hRel : ∀ s₁ s₂, P₂ s₁ → P₂ s₂ → Rel₂ s₁ s₂ → Rel₁ s₁ s₂)
    (hRel' : ∀ t₁ t₂, Q₁ t₁ → Q₁ t₂ → Rel₁' t₁ t₂ → Rel₂' t₁ t₂)
    (hObs : ∀ s₁ t₁ s₂ t₂, Obs₁ s₁ t₁ s₂ t₂ → Obs₂ s₁ t₁ s₂ t₂) :
    RelContract E entryPC exitPC P₂ Q₂ Rel₂ Rel₂' Obs₂ := by
  intro s₁ s₂ hAt₁ hAt₂ hP₁ hP₂ hR
  obtain ⟨n, t₁, t₂, r₁, r₂, hT₁, hT₂, hQ₁, hQ₂, hR', hO⟩ :=
    c s₁ s₂ hAt₁ hAt₂ (hP s₁ hP₁) (hP s₂ hP₂) (hRel s₁ s₂ hP₁ hP₂ hR)
  exact ⟨n, t₁, t₂, r₁, r₂, hT₁, hT₂, hQ t₁ hQ₁, hQ t₂ hQ₂,
    hRel' t₁ t₂ hQ₁ hQ₂ hR', hObs s₁ t₁ s₂ t₂ hO⟩

/-- Lift a single lockstep 1-cycle proof into a `Region.RelContract`. -/
theorem relContract_of_step {E : Env} {pc nextPC : BitVec 64}
    {P Q : State → Prop} {Rel Rel' : State → State → Prop}
    {Obs : State → State → State → State → Prop}
    (h : ∀ s₁ s₂, At E pc s₁ → At E pc s₂ → P s₁ → P s₂ → Rel s₁ s₂ →
      ∃ t₁ t₂, Run E 1 s₁ t₁ ∧ Run E 1 s₂ t₂ ∧
        At E nextPC t₁ ∧ At E nextPC t₂ ∧
        Q t₁ ∧ Q t₂ ∧ Rel' t₁ t₂ ∧ Obs s₁ t₁ s₂ t₂) :
    RelContract E pc nextPC P Q Rel Rel' Obs := by
  intro s₁ s₂ hAt₁ hAt₂ hP₁ hP₂ hR
  obtain ⟨t₁, t₂, r₁, r₂, hT₁, hT₂, hQ₁, hQ₂, hR', hO⟩ :=
    h s₁ s₂ hAt₁ hAt₂ hP₁ hP₂ hR
  exact ⟨1, t₁, t₂, r₁, r₂, hT₁, hT₂, hQ₁, hQ₂, hR', hO⟩

/-! ## 2. Sequential chain and public-trip-count loop combinators -/

/-- Compose `n` consecutive `Region.RelContract` steps along a PC schedule `pc`,
state-indexed invariant `Inv`, and step-indexed relation `Rel`. -/
theorem relContract_chain (E : Env) (pc : Nat → BitVec 64)
    (Inv : Nat → State → Prop) (Rel : Nat → State → State → Prop)
    (Obs : State → State → State → State → Prop)
    (obsRefl : ∀ s₁ s₂, Rel 0 s₁ s₂ → Obs s₁ s₁ s₂ s₂)
    (obsTrans : ∀ s₁ m₁ t₁ s₂ m₂ t₂,
      Obs s₁ m₁ s₂ m₂ → Obs m₁ t₁ m₂ t₂ → Obs s₁ t₁ s₂ t₂) :
    ∀ n : Nat,
      (∀ i : Nat, i < n →
        RelContract E (pc i) (pc (i + 1)) (Inv i) (Inv (i + 1))
          (Rel i) (Rel (i + 1)) Obs) →
      RelContract E (pc 0) (pc n) (Inv 0) (Inv n) (Rel 0) (Rel n) Obs
  | 0, _ => RelContract.refl E (pc 0) (Inv 0) (Rel 0) Obs obsRefl
  | n + 1, h =>
    RelContract.seq obsTrans
      (relContract_chain E pc Inv Rel Obs obsRefl obsTrans n
        fun i hi => h i (Nat.lt_succ_of_lt hi))
      (h n (Nat.lt_succ_self n))

/-- Countdown induction for a public-trip-count loop returning to `headPC`:
given a body `RelContract` stepping `(Inv (k + 1), Rel (k + 1)) → (Inv k, Rel k)` for every
`k < N`, produces `RelContract E headPC headPC (Inv N) (Inv 0) (Rel N) (Rel 0) Obs`. -/
theorem relContract_loop (E : Env) (headPC : BitVec 64)
    (Inv : Nat → State → Prop) (Rel : Nat → State → State → Prop)
    (Obs : State → State → State → State → Prop)
    (obsRefl : ∀ s₁ s₂, Rel 0 s₁ s₂ → Obs s₁ s₁ s₂ s₂)
    (obsTrans : ∀ s₁ m₁ t₁ s₂ m₂ t₂,
      Obs s₁ m₁ s₂ m₂ → Obs m₁ t₁ m₂ t₂ → Obs s₁ t₁ s₂ t₂) :
    ∀ N : Nat,
      (∀ k : Nat, k < N →
        RelContract E headPC headPC (Inv (k + 1)) (Inv k)
          (Rel (k + 1)) (Rel k) Obs) →
      RelContract E headPC headPC (Inv N) (Inv 0) (Rel N) (Rel 0) Obs
  | 0, _ => RelContract.refl E headPC (Inv 0) (Rel 0) Obs obsRefl
  | N + 1, h =>
    RelContract.seq obsTrans
      (h N (Nat.lt_succ_self N))
      (relContract_loop E headPC Inv Rel Obs obsRefl obsTrans N
        fun k hk => h k (Nat.lt_succ_of_lt hk))

/-- Do-while relational loop with split latch exit (`N + 1` total iterations):
runs `N` lockstep back-edge iterations (`headPC → headPC`) followed by the final lockstep
latch-exit iteration (`headPC → exitPC`). -/
theorem relContract_dowhile (E : Env) (headPC exitPC : BitVec 64)
    (Inv : Nat → State → Prop) (Rel : Nat → State → State → Prop)
    (ExitPost : State → Prop) (ExitRel : State → State → Prop)
    (Obs : State → State → State → State → Prop)
    (obsRefl : ∀ s₁ s₂, Rel 0 s₁ s₂ → Obs s₁ s₁ s₂ s₂)
    (obsTrans : ∀ s₁ m₁ t₁ s₂ m₂ t₂,
      Obs s₁ m₁ s₂ m₂ → Obs m₁ t₁ m₂ t₂ → Obs s₁ t₁ s₂ t₂)
    (N : Nat)
    (hBack : ∀ k : Nat, k < N →
      RelContract E headPC headPC (Inv (k + 1)) (Inv k)
        (Rel (k + 1)) (Rel k) Obs)
    (hExit : RelContract E headPC exitPC (Inv 0) ExitPost (Rel 0) ExitRel Obs) :
    RelContract E headPC exitPC (Inv N) ExitPost (Rel N) ExitRel Obs :=
  RelContract.seq obsTrans
    (relContract_loop E headPC Inv Rel Obs obsRefl obsTrans N hBack)
    hExit

/-- Guarded skip-or-do-while relational loop under a **public-determined** skip condition:
both runs either take the zero-iteration skip `guardPC → exitPC` together, or enter `headPC`
together and execute `N + 1` lockstep do-while iterations to `exitPC`. -/
theorem relContract_guarded_loop (E : Env) (guardPC headPC exitPC : BitVec 64)
    (Pre ExitPost : State → Prop) (PreRel ExitRel : State → State → Prop)
    (skipCond : State → Prop)
    (pubSkip : ∀ s₁ s₂, Pre s₁ → Pre s₂ → PreRel s₁ s₂ →
      (skipCond s₁ ↔ skipCond s₂))
    (Inv : Nat → State → Prop) (Rel : Nat → State → State → Prop)
    (Obs : State → State → State → State → Prop)
    (obsRefl : ∀ s₁ s₂, Rel 0 s₁ s₂ → Obs s₁ s₁ s₂ s₂)
    (obsTrans : ∀ s₁ m₁ t₁ s₂ m₂ t₂,
      Obs s₁ m₁ s₂ m₂ → Obs m₁ t₁ m₂ t₂ → Obs s₁ t₁ s₂ t₂)
    (N : Nat)
    (hSkip : RelContract E guardPC exitPC
      (fun s => Pre s ∧ skipCond s) ExitPost PreRel ExitRel Obs)
    (hEnter : RelContract E guardPC headPC
      (fun s => Pre s ∧ ¬ skipCond s) (Inv N) PreRel (Rel N) Obs)
    (hBack : ∀ k : Nat, k < N →
      RelContract E headPC headPC (Inv (k + 1)) (Inv k)
        (Rel (k + 1)) (Rel k) Obs)
    (hExit : RelContract E headPC exitPC (Inv 0) ExitPost (Rel 0) ExitRel Obs) :
    RelContract E guardPC exitPC Pre ExitPost PreRel ExitRel Obs :=
  RelContract.branch skipCond pubSkip hSkip
    (RelContract.seq obsTrans hEnter
      (relContract_dowhile E headPC exitPC Inv Rel ExitPost ExitRel Obs
        obsRefl obsTrans N hBack hExit))

/-! ## 3. Acyclic call-DAG composition and `CT1RelCert` lifters -/

/-- Compose a caller around a callee `RelContract` (`callerPrefix` -> `callee` -> `callerSuffix`),
enabling bottom-up acyclic call-DAG CT0 assembly across all internal functions. -/
theorem relContract_call {E : Env} {entryPC callPC retPC exitPC : BitVec 64}
    {P M₁ M₂ Q : State → Prop}
    {Rel₀ Rel₁ Rel₂ Rel₃ : State → State → Prop}
    {Obs : State → State → State → State → Prop}
    (obsTrans : ∀ s₁ m₁ t₁ s₂ m₂ t₂,
      Obs s₁ m₁ s₂ m₂ → Obs m₁ t₁ m₂ t₂ → Obs s₁ t₁ s₂ t₂)
    (hPre : RelContract E entryPC callPC P M₁ Rel₀ Rel₁ Obs)
    (hCallee : RelContract E callPC retPC M₁ M₂ Rel₁ Rel₂ Obs)
    (hPost : RelContract E retPC exitPC M₂ Q Rel₂ Rel₃ Obs) :
    RelContract E entryPC exitPC P Q Rel₀ Rel₃ Obs :=
  RelContract.seq obsTrans (RelContract.seq obsTrans hPre hCallee) hPost

/-- Sequential composition of two joint `CT1RelCert`s sharing a `CT1KernelCert`. -/
theorem ct1RelCert_seq {E : Env} {fns : List Listing.Text}
    {pc₀ pc₁ pc₂ : BitVec 64} {P M Q : State → Prop}
    {Rel₀ Rel₁ Rel₂ : State → State → Prop}
    {Obs : State → State → State → State → Prop}
    (obsTrans : ∀ s₁ m₁ t₁ s₂ m₂ t₂,
      Obs s₁ m₁ s₂ m₂ → Obs m₁ t₁ m₂ t₂ → Obs s₁ t₁ s₂ t₂)
    (c₁ : CT1RelCert E fns pc₀ pc₁ P M Rel₀ Rel₁ Obs)
    (c₂ : CT1RelCert E fns pc₁ pc₂ M Q Rel₁ Rel₂ Obs) :
    CT1RelCert E fns pc₀ pc₂ P Q Rel₀ Rel₂ Obs where
  relContract := RelContract.seq obsTrans c₁.relContract c₂.relContract
  kernelCert := c₁.kernelCert
  codeInKernel := c₁.codeInKernel
  ditEntry := c₁.ditEntry
  ditExit := c₂.ditExit

/-- Lift a `RelContract` directly into a joint `CT1RelCert` (CT0 + CT1 + `DIT = 1`). -/
theorem ct1RelCert_of_relContract {E : Env} {fns : List Listing.Text}
    {entryPC exitPC : BitVec 64} {P Q : State → Prop}
    {Rel Rel' : State → State → Prop}
    {Obs : State → State → State → State → Prop}
    (hc : RelContract E entryPC exitPC P Q Rel Rel' Obs)
    (hcert : CT1KernelCert fns)
    (hcode : ∀ p w, E.code p w → (p, w) ∈ kernelImagePairs fns)
    (hditP : ∀ s, P s → s.regs.PSTATE.DIT = 1#1)
    (hditQ : ∀ s, Q s → s.regs.PSTATE.DIT = 1#1) :
    CT1RelCert E fns entryPC exitPC P Q Rel Rel' Obs :=
  ⟨hc, hcert, hcode, hditP, hditQ⟩

/-! ## 4. Concrete `SameObs`-preserving two-run trace (`PairTrace` / `PairObs`) -/

/-- Step-indexed lockstep `UserCycle` trace witnessing `SameObs er` at every single cycle. -/
inductive PairTrace (real : Type) [SailReal real] (inv : InventoryWitnesses)
    (er : Event → Event) : Nat → State → State → State → State → Prop
  | zero (s₁ s₂ : State) : PairTrace real inv er 0 s₁ s₁ s₂ s₂
  | step {n : Nat} {s₁ m₁ t₁ s₂ m₂ t₂ : State} :
      UserCycle real inv s₁ m₁ →
      UserCycle real inv s₂ m₂ →
      SameObs er s₁ m₁ s₂ m₂ →
      PairTrace real inv er n m₁ t₁ m₂ t₂ →
      PairTrace real inv er (n + 1) s₁ t₁ s₂ t₂

theorem pairTrace_append {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} :
    ∀ {n₁ n₂ : Nat} {s₁ m₁ t₁ s₂ m₂ t₂ : State},
      PairTrace real inv er n₁ s₁ m₁ s₂ m₂ →
      PairTrace real inv er n₂ m₁ t₁ m₂ t₂ →
      PairTrace real inv er (n₁ + n₂) s₁ t₁ s₂ t₂
  | 0, _, _, _, _, _, _, _, .zero _ _, h2 => by simpa using h2
  | n₁ + 1, n₂, _, _, _, _, _, _, .step c₁ c₂ hobs hrest, h2 => by
    rw [Nat.add_right_comm]
    exact .step c₁ c₂ hobs (pairTrace_append hrest h2)

/-- Existential lockstep `SameObs` observation relation for `Region.RelContract.Obs`. -/
def PairObs (real : Type) [SailReal real] (inv : InventoryWitnesses)
    (er : Event → Event) (s₁ t₁ s₂ t₂ : State) : Prop :=
  ∃ n, PairTrace real inv er n s₁ t₁ s₂ t₂

theorem pairObs_refl {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} (s₁ s₂ : State) : PairObs real inv er s₁ s₁ s₂ s₂ :=
  ⟨0, .zero s₁ s₂⟩

theorem pairObs_single {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} {s₁ t₁ s₂ t₂ : State}
    (c₁ : UserCycle real inv s₁ t₁) (c₂ : UserCycle real inv s₂ t₂)
    (hobs : SameObs er s₁ t₁ s₂ t₂) :
    PairObs real inv er s₁ t₁ s₂ t₂ :=
  ⟨1, .step c₁ c₂ hobs (.zero t₁ t₂)⟩

theorem pairObs_trans {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} {s₁ m₁ t₁ s₂ m₂ t₂ : State}
    (h1 : PairObs real inv er s₁ m₁ s₂ m₂)
    (h2 : PairObs real inv er m₁ t₁ m₂ t₂) :
    PairObs real inv er s₁ t₁ s₂ t₂ := by
  obtain ⟨n₁, p1⟩ := h1
  obtain ⟨n₂, p2⟩ := h2
  exact ⟨n₁ + n₂, pairTrace_append p1 p2⟩

/-! ## 5. Composable `LockstepCert` -> canonical `TwoRun.CT0ClaimV` -/

/-- Composable lockstep two-run schedule (`steps` cycles from `S₀` to `S₁`) carrying `LockstepV`
and per-step `StepPair`, directly discharging canonical `TwoRun.CT0ClaimV`. -/
structure LockstepCert (real : Type) [SailReal real] (inv : InventoryWitnesses)
    (er : Event → Event) (S₀ S₁ : SLab) : Type where
  steps : Nat
  sched : Nat → SLab
  headEq : sched 0 = S₀
  tailEq : sched steps = S₁
  lockstep : LockstepV real inv sched steps
  stepPairs : ∀ i, i < steps →
    StepPair er (UserCycle real inv) (sched i) (sched (i + 1))

/-- 0-step identity `LockstepCert`. -/
def LockstepCert.refl {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} (S : SLab) : LockstepCert real inv er S S where
  steps := 0
  sched := fun _ => S
  headEq := rfl
  tailEq := rfl
  lockstep := fun _ hi => by omega
  stepPairs := fun _ hi => by omega

/-- Single-cycle `LockstepCert` from one `StepPair` + lockstep progress hypothesis. -/
def LockstepCert.single {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} {S₀ S₁ : SLab}
    (hlock : ∀ s s' t, SLow S₀ s s' → UserCycle real inv s t →
      ∃ t', UserCycle real inv s' t')
    (hst : StepPair er (UserCycle real inv) S₀ S₁) :
    LockstepCert real inv er S₀ S₁ where
  steps := 1
  sched := fun i => if i = 0 then S₀ else S₁
  headEq := rfl
  tailEq := rfl
  lockstep := fun i hi => by
    have h0 : i = 0 := by omega
    subst h0
    exact hlock
  stepPairs := fun i hi => by
    have h0 : i = 0 := by omega
    subst h0
    exact hst

/-- Sequential composition of two `LockstepCert`s with matching intermediate `SLab`. -/
def LockstepCert.seq {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} {S₀ S₁ S₂ : SLab}
    (c₁ : LockstepCert real inv er S₀ S₁)
    (c₂ : LockstepCert real inv er S₁ S₂) :
    LockstepCert real inv er S₀ S₂ where
  steps := c₁.steps + c₂.steps
  sched := fun i => if i ≤ c₁.steps then c₁.sched i else c₂.sched (i - c₁.steps)
  headEq := by simp [c₁.headEq]
  tailEq := by
    by_cases h0 : c₂.steps = 0
    · simp only [h0, Nat.add_zero, Nat.le_refl, ↓reduceIte]
      have hs : S₁ = S₂ := c₂.headEq.symm.trans (h0 ▸ c₂.tailEq)
      exact c₁.tailEq.trans hs
    · have hgt : ¬ (c₁.steps + c₂.steps ≤ c₁.steps) := by omega
      simp only [hgt, ↓reduceIte, Nat.add_sub_cancel_left]
      exact c₂.tailEq
  lockstep := fun i hi => by
    by_cases hlt : i < c₁.steps
    · have hle : i ≤ c₁.steps := by omega
      simp only [hle, ↓reduceIte]
      exact c₁.lockstep i hlt
    · by_cases heq : i = c₁.steps
      · subst heq
        simp only [Nat.le_refl, ↓reduceIte]
        have h0lt : 0 < c₂.steps := by omega
        have hEq0 : c₁.sched c₁.steps = c₂.sched 0 := c₁.tailEq.trans c₂.headEq.symm
        rw [hEq0]
        exact c₂.lockstep 0 h0lt
      · have hnot : ¬ (i ≤ c₁.steps) := by omega
        simp only [hnot, ↓reduceIte]
        exact c₂.lockstep (i - c₁.steps) (by omega)
  stepPairs := fun i hi => by
    by_cases hlt : i < c₁.steps
    · have hle1 : i ≤ c₁.steps := by omega
      have hle2 : i + 1 ≤ c₁.steps := by omega
      simp only [hle1, hle2, ↓reduceIte]
      exact c₁.stepPairs i hlt
    · by_cases heq : i = c₁.steps
      · subst heq
        have hnot : ¬ (c₁.steps + 1 ≤ c₁.steps) := by omega
        simp only [Nat.le_refl, hnot, ↓reduceIte, Nat.add_sub_cancel_left]
        have hEq0 : c₁.sched c₁.steps = c₂.sched 0 := c₁.tailEq.trans c₂.headEq.symm
        rw [hEq0]
        exact c₂.stepPairs 0 (by omega)
      · have hnot1 : ¬ (i ≤ c₁.steps) := by omega
        have hnot2 : ¬ (i + 1 ≤ c₁.steps) := by omega
        simp only [hnot1, hnot2, ↓reduceIte]
        have hsub : i + 1 - c₁.steps = (i - c₁.steps) + 1 := by omega
        rw [hsub]
        exact c₂.stepPairs (i - c₁.steps) (by omega)

/-- Compose `n` consecutive `LockstepCert` steps along a schedule `S : Nat → SLab`
(covers straight-line CT functions). -/
def LockstepCert.chain {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} (S : Nat → SLab) :
    ∀ n : Nat,
      (∀ i : Nat, i < n → LockstepCert real inv er (S i) (S (i + 1))) →
      LockstepCert real inv er (S 0) (S n)
  | 0, _ => LockstepCert.refl (S 0)
  | n + 1, h =>
    (LockstepCert.chain S n fun i hi => h i (Nat.lt_succ_of_lt hi)).seq
      (h n (Nat.lt_succ_self n))

/-- Countdown induction for a fixed-public-trip-count `LockstepCert` loop (`N` iterations). -/
def LockstepCert.loop {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} (S : Nat → SLab) :
    ∀ N : Nat,
      (∀ k : Nat, k < N → LockstepCert real inv er (S (k + 1)) (S k)) →
      LockstepCert real inv er (S N) (S 0)
  | 0, _ => LockstepCert.refl (S 0)
  | N + 1, h =>
    (h N (Nat.lt_succ_self N)).seq
      (LockstepCert.loop S N fun k hk => h k (Nat.lt_succ_of_lt hk))

/-- Do-while `LockstepCert` loop (`N` back-edge iterations + 1 latch-exit iteration). -/
def LockstepCert.dowhile {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} (S : Nat → SLab) (SExit : SLab) (N : Nat)
    (hBack : ∀ k : Nat, k < N → LockstepCert real inv er (S (k + 1)) (S k))
    (hExit : LockstepCert real inv er (S 0) SExit) :
    LockstepCert real inv er (S N) SExit :=
  (LockstepCert.loop S N hBack).seq hExit

/-- Caller-around-callee DAG composition for `LockstepCert`. -/
def LockstepCert.call {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} {S₀ S₁ S₂ S₃ : SLab}
    (hPre : LockstepCert real inv er S₀ S₁)
    (hCallee : LockstepCert real inv er S₁ S₂)
    (hPost : LockstepCert real inv er S₂ S₃) :
    LockstepCert real inv er S₀ S₃ :=
  (hPre.seq hCallee).seq hPost

/-- Extract canonical `CT0ClaimV` directly from any `LockstepCert`. -/
theorem LockstepCert.toCT0ClaimV {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {er : Event → Event} {S₀ S₁ : SLab}
    (c : LockstepCert real inv er S₀ S₁) :
    CT0ClaimV real inv er c.sched c.steps :=
  ct0V_of_stepPairs c.lockstep c.stepPairs

/-- Pair any `LockstepCert` with a single-function `CT1ListingSpec`. -/
theorem LockstepCert.toCT1AndCT0ClaimV {real : Type} [SailReal real]
    {inv : InventoryWitnesses} {er : Event → Event} {S₀ S₁ : SLab}
    {t : Listing.Text} (hct1 : CT1ListingSpec t)
    (c : LockstepCert real inv er S₀ S₁) :
    CT1ListingSpec t ∧ CT0ClaimV real inv er c.sched c.steps :=
  ct1_and_ct0V_of_stepPairs hct1 c.lockstep c.stepPairs

/-- Pair any `LockstepCert` with a multi-function call-graph `CT1KernelCert`. -/
theorem LockstepCert.toCT1KernelAndCT0ClaimV {real : Type} [SailReal real]
    {inv : InventoryWitnesses} {er : Event → Event} {S₀ S₁ : SLab}
    {fns : List Listing.Text} (hcert : CT1KernelCert fns)
    (c : LockstepCert real inv er S₀ S₁) :
    CT1KernelCert fns ∧ CT0ClaimV real inv er c.sched c.steps :=
  ct1Kernel_and_ct0V hcert c.toCT0ClaimV

/-! ## 6. Non-vacuity witness -/

/-- Non-vacuity witness: both `relContract_loop` (over concrete `PairObs`) and
`LockstepCert.loop -> CT0ClaimV` are constructively inhabited. -/
theorem regionRelLoop_nonvacuous {real : Type} [SailReal real]
    (inv : InventoryWitnesses) (er : Event → Event)
    (E : Env) (pc : BitVec 64) (S : SLab) :
    RelContract E pc pc (fun _ => True) (fun _ => True)
      (fun _ _ => True) (fun _ _ => True) (PairObs real inv er) ∧
    ∃ (N : Nat) (L : Nat → SLab), L 0 = S ∧ L N = S ∧ CT0ClaimV real inv er L N := by
  refine ⟨?_, ?_⟩
  · exact relContract_loop E pc (fun _ _ => True) (fun _ _ _ => True)
      (PairObs real inv er) (fun s₁ s₂ _ => pairObs_refl s₁ s₂)
      (fun _ _ _ _ _ _ => pairObs_trans) 0 (fun _ h => by omega)
  · let c : LockstepCert real inv er S S :=
      LockstepCert.loop (fun _ => S) 0 (fun _ h => by omega)
    exact ⟨c.steps, c.sched, c.headEq, c.tailEq, c.toCT0ClaimV⟩

end CertiFFI.Card.Walk.RegionRelLoop
end
