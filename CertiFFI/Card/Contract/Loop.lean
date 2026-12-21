/- SPDX-License-Identifier: Apache-2.0 -/
module

/-!
# Generic Loop-Contract Combinators with D2874 CT/Secrecy Hooks

Program-independent loop-invariant and composition combinators for functional
contracts over callee contracts (D2883), carrying relational observation/secrecy
hooks (D2874) so constant-time and secrecy claims attach without changing
functional statements:

- `FrameRel`: reflexive, transitive state-preservation relation (memory/register frame).
- `ObsHook`: D2874 relational observation-equality hook over public views.
- `IndexLoop`: counted `0 .. n-1` loops (SHA-256 block/padding loops, HMAC pad loop,
  constant-time byte-masking loops).
- `FuelLoop`: fuel-bounded loops with early exit (`PublicInverse.loop`,
  `PublicVerification.loop`).
- `RetryLoop`: attempt-indexed retry loops over callee contracts (`ecdsa_sign_inner`
  retry loop, `RFC6979.nonceLoop`), with relational observation equality over
  public attempt indices.
-/

@[expose] public section
namespace CertiFFI.Card.Contract
set_option autoImplicit false

/-- Reflexive and transitive frame relation preserved across loop iterations and callee calls. -/
structure FrameRel (σ : Type) where
  rel : σ → σ → Prop
  refl : ∀ s, rel s s
  trans : ∀ {a b c}, rel a b → rel b c → rel a c

/-- D2874 relational observation hook for a single step or callee:
two runs with equal public views produce equal observations and stay publicly related. -/
structure ObsHook (σ Pub Obs : Type) where
  pubView : σ → Pub
  step : σ → σ → Obs → Prop
  publicStep : ∀ {s₁ s₂ t₁ t₂ o₁ o₂},
    pubView s₁ = pubView s₂ →
    step s₁ t₁ o₁ →
    step s₂ t₂ o₂ →
    o₁ = o₂ ∧ pubView t₁ = pubView t₂

namespace IndexLoop

/-- Counted loop `for i in [0, n)` parameterized by an invariant, step relation, and frame. -/
structure Spec (σ Obs : Type) where
  inv : Nat → σ → Prop
  step : Nat → σ → σ → Obs → Prop
  frame : FrameRel σ
  stepPreserves : ∀ i s t o, inv i s → step i s t o → inv (i + 1) t ∧ frame.rel s t

/-- Multi-step execution trace of `k` iterations starting from index `i₀`. -/
inductive Run {σ Obs : Type} (spec : Spec σ Obs) :
    Nat → Nat → σ → σ → List Obs → Prop where
  | nil (i s) : Run spec i 0 s s []
  | cons {i k s mid t o os} :
      spec.step i s mid o →
      Run spec (i + 1) k mid t os →
      Run spec i (k + 1) s t (o :: os)

/-- Soundness of `IndexLoop`: any `k`-step run from `inv i₀ s` ends in `inv (i₀ + k) t`
and preserves `spec.frame`. -/
theorem sound {σ Obs : Type} {spec : Spec σ Obs} {i₀ k : Nat} {s t : σ} {os : List Obs}
    (hinv : spec.inv i₀ s) (hrun : Run spec i₀ k s t os) :
    spec.inv (i₀ + k) t ∧ spec.frame.rel s t := by
  induction hrun with
  | nil i s =>
    exact ⟨by simpa using hinv, spec.frame.refl s⟩
  | @cons i k s mid t o os hstep _ ih =>
    have ⟨hmid, hfr1⟩ := spec.stepPreserves i s mid o hinv hstep
    have ⟨ht, hfr2⟩ := ih hmid
    refine ⟨?_, spec.frame.trans hfr1 hfr2⟩
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

/-- D2874 relational composition for `IndexLoop`: if each step satisfies a public-view
observation hook, any two `k`-step runs from equal public views emit identical observation lists. -/
theorem obs_eq {σ Pub Obs : Type} {spec : Spec σ Obs}
    (pubView : σ → Pub)
    (hpub : ∀ i {s₁ s₂ t₁ t₂ o₁ o₂},
      pubView s₁ = pubView s₂ →
      spec.step i s₁ t₁ o₁ →
      spec.step i s₂ t₂ o₂ →
      o₁ = o₂ ∧ pubView t₁ = pubView t₂)
    {i₀ k : Nat} {s₁ s₂ t₁ t₂ : σ} {os₁ os₂ : List Obs}
    (heq : pubView s₁ = pubView s₂)
    (hrun₁ : Run spec i₀ k s₁ t₁ os₁)
    (hrun₂ : Run spec i₀ k s₂ t₂ os₂) :
    os₁ = os₂ ∧ pubView t₁ = pubView t₂ := by
  induction hrun₁ generalizing s₂ os₂ with
  | nil i s =>
    cases hrun₂
    exact ⟨rfl, heq⟩
  | @cons i k s₁ mid₁ t₁ o₁ os₁ hstep₁ _ ih =>
    cases hrun₂ with
    | @cons _ _ _ mid₂ _ o₂ os₂ hstep₂ hrest₂ =>
      have ⟨ho, hmid⟩ := hpub i heq hstep₁ hstep₂
      have ⟨hos, ht⟩ := ih hmid hrest₂
      exact ⟨by rw [ho, hos], ht⟩

end IndexLoop

namespace FuelLoop

/-- Fuel-bounded loop with early exit (`none` = continue, `some r` = exit with result `r`). -/
structure Spec (σ ρ Obs : Type) where
  inv : Nat → σ → Prop
  step : Nat → σ → σ → Option ρ → Obs → Prop
  frame : FrameRel σ
  post : σ → ρ → Prop
  stepCont : ∀ fuel s t o, fuel > 0 → inv fuel s → step fuel s t none o →
    inv (fuel - 1) t ∧ frame.rel s t
  stepExit : ∀ fuel s t r o, inv fuel s → step fuel s t (some r) o →
    post t r ∧ frame.rel s t

/-- Execution of a fuel-bounded loop until it exits with `r`. -/
inductive Run {σ ρ Obs : Type} (spec : Spec σ ρ Obs) :
    Nat → σ → σ → ρ → List Obs → Prop where
  | exit {fuel s t r o} :
      spec.step fuel s t (some r) o →
      Run spec fuel s t r [o]
  | cont {fuel s mid t r o os} :
      fuel > 0 →
      spec.step fuel s mid none o →
      Run spec (fuel - 1) mid t r os →
      Run spec fuel s t r (o :: os)

/-- Soundness of `FuelLoop`: every terminating run from `inv fuel s` satisfies `post t r`
and preserves `spec.frame`. -/
theorem sound {σ ρ Obs : Type} {spec : Spec σ ρ Obs} {fuel : Nat} {s t : σ} {r : ρ}
    {os : List Obs} (hinv : spec.inv fuel s) (hrun : Run spec fuel s t r os) :
    spec.post t r ∧ spec.frame.rel s t := by
  induction hrun with
  | @exit fuel s t r o hexit =>
    exact spec.stepExit fuel s t r o hinv hexit
  | @cont fuel s mid t r o os hpos hstep _ ih =>
    have ⟨hmid, hfr1⟩ := spec.stepCont fuel s mid o hpos hinv hstep
    have ⟨hpost, hfr2⟩ := ih hmid
    exact ⟨hpost, spec.frame.trans hfr1 hfr2⟩

end FuelLoop

namespace RetryLoop

/-- Attempt-indexed retry loop (`for (;; ++counter)` or `nonceLoop`).
Each attempt takes the current public attempt counter `c : UInt32` and either
continues (`none`, advancing to `c + 1`) or breaks with outcome `some r`. -/
structure Spec (σ ρ Obs : Type) where
  inv : UInt32 → σ → Prop
  attempt : UInt32 → σ → σ → Option ρ → Obs → Prop
  frame : FrameRel σ
  post : UInt32 → σ → ρ → Prop
  retryPreserves : ∀ c s t o, inv c s → attempt c s t none o →
    inv (c + 1) t ∧ frame.rel s t
  exitPost : ∀ c s t r o, inv c s → attempt c s t (some r) o →
    post c t r ∧ frame.rel s t

/-- Execution of `k` failed/retried attempts followed by an exiting attempt at `c + k`. -/
inductive Run {σ ρ Obs : Type} (spec : Spec σ ρ Obs) :
    UInt32 → Nat → σ → σ → ρ → List Obs → Prop where
  | exit {c s t r o} :
      spec.attempt c s t (some r) o →
      Run spec c 0 s t r [o]
  | retry {c k s mid t r o os} :
      spec.attempt c s mid none o →
      Run spec (c + 1) k mid t r os →
      Run spec c (k + 1) s t r (o :: os)

/-- Soundness of `RetryLoop`: if a run starts in `inv c s` and exits after `k` retries,
it ends in `post (c + UInt32.ofNat k) t r` and preserves `spec.frame`. -/
theorem sound {σ ρ Obs : Type} {spec : Spec σ ρ Obs} {c : UInt32} {k : Nat}
    {s t : σ} {r : ρ} {os : List Obs}
    (hinv : spec.inv c s) (hrun : Run spec c k s t r os) :
    spec.post (c + UInt32.ofNat k) t r ∧ spec.frame.rel s t := by
  induction hrun with
  | @exit c s t r o hexit =>
    have ⟨hp, hfr⟩ := spec.exitPost c s t r o hinv hexit
    exact ⟨by simpa using hp, hfr⟩
  | @retry c k s mid t r o os hstep _ ih =>
    have ⟨hmid, hfr1⟩ := spec.retryPreserves c s mid o hinv hstep
    have ⟨hp, hfr2⟩ := ih hmid
    refine ⟨?_, spec.frame.trans hfr1 hfr2⟩
    have hadd : (c + 1) + UInt32.ofNat k = c + UInt32.ofNat (k + 1) := by
      apply UInt32.toBitVec_inj.mp
      simp [UInt32.toBitVec_add, UInt32.toBitVec_ofNat]
      ac_rfl
    simpa [hadd] using hp

/-- D2874 relational observation-equality hook for `RetryLoop`:
if each attempt observation depends only on the public attempt counter `c` and
public view, then two runs taking the same public retry count `k` emit identical
observation lists. -/
theorem obs_eq {σ ρ Pub Obs : Type} {spec : Spec σ ρ Obs}
    (pubView : σ → Pub)
    (hpub : ∀ c {s₁ s₂ t₁ t₂ r₁ r₂ o₁ o₂},
      pubView s₁ = pubView s₂ →
      spec.attempt c s₁ t₁ r₁ o₁ →
      spec.attempt c s₂ t₂ r₂ o₂ →
      o₁ = o₂ ∧ pubView t₁ = pubView t₂)
    {c : UInt32} {k : Nat} {s₁ s₂ t₁ t₂ : σ} {r₁ r₂ : ρ} {os₁ os₂ : List Obs}
    (heq : pubView s₁ = pubView s₂)
    (hrun₁ : Run spec c k s₁ t₁ r₁ os₁)
    (hrun₂ : Run spec c k s₂ t₂ r₂ os₂) :
    os₁ = os₂ ∧ pubView t₁ = pubView t₂ := by
  induction hrun₁ generalizing s₂ r₂ os₂ with
  | @exit c s₁ t₁ r₁ o₁ hexit₁ =>
    cases hrun₂ with
    | @exit _ _ t₂ _ o₂ hexit₂ =>
      have ⟨ho, ht⟩ := hpub c heq hexit₁ hexit₂
      exact ⟨by rw [ho], ht⟩
  | @retry c k s₁ mid₁ t₁ r₁ o₁ os₁ hstep₁ _ ih =>
    cases hrun₂ with
    | @retry _ _ _ mid₂ _ _ o₂ os₂ hstep₂ hrest₂ =>
      have ⟨ho, hmid⟩ := hpub c heq hstep₁ hstep₂
      have ⟨hos, ht⟩ := ih hmid hrest₂
      exact ⟨by rw [ho, hos], ht⟩

end RetryLoop

end CertiFFI.Card.Contract
end
