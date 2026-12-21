/- SPDX-License-Identifier: Apache-2.0 -/
module

/-! Generic straight-line addition-chain evaluator and exponent-tracking soundness theorem
(D2883 Layer B: pure algebra, separated from machine state per LESSONS 2026-11-08).

Any straight-line squaring/multiplication chain over a finite register/slot file (such as
Fermat inversion $a^{p-2} \bmod p$ or $k^{n-2} \bmod n$) is verified in two steps:
1. `evalVal_eq_pow` (proved once here): if every live slot initially holds `pow a (envE r)`,
   then after running `ops`, every slot holds `pow a (evalExp envE ops r)`.
2. For a concrete chain `ops`, `evalExp initExp ops outReg = targetExp` is discharged by
   kernel reduction (`by decide +kernel`) in milliseconds. -/

@[expose] public section
namespace CertiFFI.Card.Walk.AddChain
set_option autoImplicit false

/-- One abstract step of a register/slot addition chain:
- `mov dst src`: register/slot copy (e.g. `mov x20, x0`, spill `str/ldr [sp]`)
- `sq dst src`: squaring (`dst := sq src`)
- `mul dst lhs rhs`: multiplication (`dst := mul lhs rhs`) -/
inductive Op where
  | mov (dst src : Nat)
  | sq (dst src : Nat)
  | mul (dst lhs rhs : Nat)
  deriving Repr, DecidableEq

/-- Symbolic exponent semantics of a single `Op`. -/
def stepExp (env : Nat → Nat) : Op → Nat → Nat
  | .mov d s, r => if r = d then env s else env r
  | .sq d s, r => if r = d then 2 * env s else env r
  | .mul d l r', r => if r = d then env l + env r' else env r

/-- Symbolic exponent semantics of a list of `Op`s. -/
def evalExp (env : Nat → Nat) : List Op → Nat → Nat
  | [] => env
  | op :: rest => evalExp (stepExp env op) rest

/-- Concrete value semantics of a single `Op`. -/
def stepVal {α : Type} (mul : α → α → α) (sq : α → α) (env : Nat → α) : Op → Nat → α
  | .mov d s, r => if r = d then env s else env r
  | .sq d s, r => if r = d then sq (env s) else env r
  | .mul d l r', r => if r = d then mul (env l) (env r') else env r

/-- Concrete value semantics of a list of `Op`s. -/
def evalVal {α : Type} (mul : α → α → α) (sq : α → α) (env : Nat → α) : List Op → Nat → α
  | [] => env
  | op :: rest => evalVal mul sq (stepVal mul sq env op) rest

theorem stepVal_eq_pow {α : Type} (mul : α → α → α) (sq : α → α) (pow : α → Nat → α)
    (hSq : ∀ a n, sq (pow a n) = pow a (2 * n))
    (hMul : ∀ a m n, mul (pow a m) (pow a n) = pow a (m + n))
    (a : α) (op : Op) (envE : Nat → Nat) (envV : Nat → α)
    (hInit : ∀ r, envV r = pow a (envE r)) :
    ∀ r, stepVal mul sq envV op r = pow a (stepExp envE op r) := by
  intro r
  cases op with
  | mov d s =>
    simp only [stepVal, stepExp]
    split <;> exact hInit _
  | sq d s =>
    simp only [stepVal, stepExp]
    split
    · rw [hInit s, hSq]
    · exact hInit r
  | mul d l r' =>
    simp only [stepVal, stepExp]
    split
    · rw [hInit l, hInit r', hMul]
    · exact hInit r

/-- Soundness of addition-chain exponent tracking: holds for any `(mul, sq, pow)` satisfying
`sq (pow a n) = pow a (2 * n)` and `mul (pow a m) (pow a n) = pow a (m + n)`. -/
theorem evalVal_eq_pow {α : Type} (mul : α → α → α) (sq : α → α) (pow : α → Nat → α)
    (hSq : ∀ a n, sq (pow a n) = pow a (2 * n))
    (hMul : ∀ a m n, mul (pow a m) (pow a n) = pow a (m + n))
    (a : α) (ops : List Op) (envE : Nat → Nat) (envV : Nat → α)
    (hInit : ∀ r, envV r = pow a (envE r)) :
    ∀ r, evalVal mul sq envV ops r = pow a (evalExp envE ops r) := by
  induction ops generalizing envE envV with
  | nil => exact hInit
  | cons op rest ih =>
    exact ih (stepExp envE op) (stepVal mul sq envV op)
      (stepVal_eq_pow mul sq pow hSq hMul a op envE envV hInit)

/-- Modular-exponentiation specialization in `Nat` (`a ^ n % m`): zero external dependencies. -/
theorem evalVal_mod {m : Nat} (a : Nat) (ops : List Op) (envE : Nat → Nat) (envV : Nat → Nat)
    (hInit : ∀ r, envV r = a ^ (envE r) % m) :
    ∀ r, evalVal (fun x y => (x * y) % m) (fun x => (x * x) % m) envV ops r =
      a ^ (evalExp envE ops r) % m := by
  refine evalVal_eq_pow (fun x y => (x * y) % m) (fun x => (x * x) % m) (fun x n => x ^ n % m)
    ?_ ?_ a ops envE envV hInit
  · intro x n
    rw [Nat.mul_mod_mod, Nat.mod_mul_mod, ← Nat.pow_add, Nat.two_mul]
  · intro x k n
    rw [Nat.mul_mod_mod, Nat.mod_mul_mod, ← Nat.pow_add]

end CertiFFI.Card.Walk.AddChain
end
