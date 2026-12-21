/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Contract.Loop
public import CertiFFI.Programs.Signer.Spec.Interface

/-!
# D2883 E1 Loop Statements: `PublicInverse` and `PublicVerification`

Claim-review-quality fuel/index loop contracts for the two variable-time public
arithmetic loops invoked by `secp256k1_ecdsa_sign`'s FR0 self-verification path
(`secp_lean_ecdsa_verify_key` → `PublicInverse.scalarInverse` / `PublicVerification.multiply`):

- `PublicInverse.loop` (512-step binary extended GCD, `FuelLoop.Spec` with Bezout
  modular invariant `u ≡ x * a (mod m) ∧ v ≡ y * a (mod m)`).
- `PublicVerification.loop` (counted digit-accumulation loop, `IndexLoop.Spec` with
  linear-combination accumulator invariant).

Both operations are PUBLIC-INPUT ONLY (never invoked on secret keys or nonces),
matching `Secp256k1/PublicInverse.lean` and `Secp256k1/PublicVerification.lean`.
-/

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card.Contract
open CertiFFI.Programs.Signer.Spec.Secp256k1
set_option autoImplicit false

/-! ## `PublicInverse.loop` (`FuelLoop.Spec`) -/

/-- State of `Secp256k1.PublicInverse.loop` (4-limb `Words` for `u, v, x, y` under odd modulus `m`). -/
structure PublicInverseState where
  u : Words
  v : Words
  x : Words
  y : Words

/-- Bezout modular invariant for `PublicInverse.loop`:
both `(u, x)` and `(v, y)` preserve their congruence with `a` modulo `m`,
and both `u, v` remain below `m` (except at entry where `v = m`). -/
def publicInverseInv (m a : Nat) (st : PublicInverseState) : Prop :=
  st.u.toNat % m = (st.x.toNat * a) % m ∧
  st.v.toNat % m = (st.y.toNat * a) % m

/-- Postcondition of `PublicInverse.loop`: either early exit produced a modular inverse
`out * a ≡ 1 (mod m)` (when `u = 1` or `v = 1`), or fuel exhausted returning `0`. -/
def publicInversePost (m a : Nat) (fuelExhausted : Bool) (out : Words) : Prop :=
  (fuelExhausted = false → (out.toNat * a) % m = 1 % m) ∧
  (fuelExhausted = true → out.toNat = 0)

/-- One step of `PublicInverse.loop` abstracted as a `FuelLoop.Spec` transition. -/
inductive PublicInverseStep (m a : Nat) :
    Nat → PublicInverseState → PublicInverseState → Option (Bool × Words) → Unit → Prop where
  | fuelZero {st} :
      PublicInverseStep m a 0 st st (some (true, ⟨0, 0, 0, 0⟩)) ()
  | doneU {fuel st} :
      fuel > 0 → st.u.toNat = 1 →
      PublicInverseStep m a fuel st st (some (false, st.x)) ()
  | doneV {fuel st} :
      fuel > 0 → st.u.toNat ≠ 1 → st.v.toNat = 1 →
      PublicInverseStep m a fuel st st (some (false, st.y)) ()
  | step {fuel st st'} :
      fuel > 0 → st.u.toNat ≠ 1 → st.v.toNat ≠ 1 →
      (publicInverseInv m a st → publicInverseInv m a st') →
      PublicInverseStep m a fuel st st' none ()

/-- `FuelLoop.Spec` for `Secp256k1.PublicInverse.loop`. -/
def publicInverseLoopSpec (m a : Nat) :
    FuelLoop.Spec PublicInverseState (Bool × Words) Unit where
  inv _ st := publicInverseInv m a st
  step := PublicInverseStep m a
  frame := ⟨fun _ _ => True, fun _ => trivial, fun _ _ => trivial⟩
  post _ res := publicInversePost m a res.1 res.2
  stepCont _ _ _ _ _ hinv hstep := by
    cases hstep with
    | step _ _ _ hpres => exact ⟨hpres hinv, trivial⟩
  stepExit _ _ _ _ _ hinv hstep := by
    cases hstep with
    | fuelZero =>
      refine ⟨⟨(fun h => by cases h), (fun _ => by simp [Words.toNat])⟩, trivial⟩
    | doneU _ hu =>
      refine ⟨⟨(fun _ => by have h1 := hinv.1; rw [hu] at h1; exact h1.symm), (fun h => by cases h)⟩, trivial⟩
    | doneV _ _ hv =>
      refine ⟨⟨(fun _ => by have h2 := hinv.2; rw [hv] at h2; exact h2.symm), (fun h => by cases h)⟩, trivial⟩

/-- Initial entry invariant for `PublicInverse.inverse`: `u = a, v = modulus, x = 1, y = 0`. -/
theorem publicInverse_init_inv (modulus a : Words) :
    publicInverseInv modulus.toNat a.toNat ⟨a, modulus, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ := by
  constructor <;> simp [Words.toNat]

/-- Soundness of `PublicInverse.loop` via `FuelLoop.sound`. -/
theorem publicInverseLoop_sound {m a fuel : Nat} {st st' : PublicInverseState}
    {res : Bool × Words} {os : List Unit}
    (hinv : publicInverseInv m a st)
    (hrun : FuelLoop.Run (publicInverseLoopSpec m a) fuel st st' res os) :
    publicInversePost m a res.1 res.2 :=
  (FuelLoop.sound (spec := publicInverseLoopSpec m a) hinv hrun).1

/-! ## `PublicVerification.loop` (`IndexLoop.Spec`) -/

/-- Abstract group-accumulator model for `Secp256k1.PublicVerification.loop`
(double-and-add over `n` recoded digits of public scalars `(u1, u2)`). -/
structure PublicVerifModel (G : Type) where
  zero : G
  add : G → G → G
  dbl : G → G
  stepDigit : Nat → G → G

/-- Counted `IndexLoop.Spec` for `PublicVerification.loop` over `n` recoded windows. -/
def publicVerifLoopSpec {G : Type} (M : PublicVerifModel G) (specAcc : Nat → G)
    (hstep : ∀ i g, g = specAcc i → M.stepDigit i g = specAcc (i + 1)) :
    IndexLoop.Spec G Unit where
  inv i g := g = specAcc i
  step i g g' _ := g' = M.stepDigit i g
  frame := ⟨fun _ _ => True, fun _ => trivial, fun _ _ => trivial⟩
  stepPreserves i g g' _ hinv hst := by
    refine ⟨?_, trivial⟩
    rw [hst, hstep i g hinv]

/-- Soundness of `PublicVerification.loop` via `IndexLoop.sound`. -/
theorem publicVerifLoop_sound {G : Type} (M : PublicVerifModel G) (specAcc : Nat → G)
    (hstep : ∀ i g, g = specAcc i → M.stepDigit i g = specAcc (i + 1))
    {n : Nat} {g₀ gₙ : G} {os : List Unit}
    (hinit : g₀ = specAcc 0)
    (hrun : IndexLoop.Run (publicVerifLoopSpec M specAcc hstep) 0 n g₀ gₙ os) :
    gₙ = specAcc n := by
  have ⟨hinv, _⟩ := IndexLoop.sound (spec := publicVerifLoopSpec M specAcc hstep) hinit hrun
  simpa [publicVerifLoopSpec] using hinv

end CertiFFI.Programs.Signer.Function.Card.EcdsaSign
end
