/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0LabelPlan

/-! Discharge public-mask recovery with one invariant over single executions.
Only registers exposed immediately after a visit need a common value.
This leaves each owner free to choose a stronger single-run invariant. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0LabelPlan
open CertiFFI.Card.Walk.Listing CT0Route CT0Plan IsaWitness.Std
set_option autoImplicit false

variable {L : Labels} {c : Context} {t : Text} {i j : Nat} {path : Path c t i j}

def links (base : Text → BitVec 64) (t : Text) (L : Labels) : Bool :=
  (List.range t.count).all fun k => ordinary (t.flow k) ||
    (decide (0 < (L.callee k).count) &&
    base (L.callee k) + (L.callee k).entry ==
      base t + t.entry + BitVec.ofInt 64 (4 * target (t.flow k)))

theorem linkedOfCheck {base : Text → BitVec 64} (h : links base t L = true)
    (hc : c.base = base) : Linked c t L := by
  intro k lt call
  have ok := List.all_eq_true.mp h k (List.mem_range.mpr lt)
  simp only [call,Bool.false_or,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  rw [Context.pc,ite_eq_right (Nat.ne_of_lt ok.1),hc]
  simpa using ok.2

/-- The payload supplies public values, e.g. a saved LR or a loop counter.
It is independent of which execution is under consideration. -/
structure Payload where
  inv : Nat → State → Prop
  value : Nat → Fin 31 → BitVec 64

def Payload.holds (p : Payload) (L : Labels) (path : Path c t i j) (age : Nat) (s : State) :=
  p.inv age s ∧ ∀ a k y n, path.visit a k y n → age = a+1 →
    ∀ r : Fin 31, (L.restore k).testBit r.val = true → s.regs.gpr[r] = p.value age r

theorem afterHolds {H : Nat → State → Prop} {s : State} {a k y : Nat}
    (h : (L.after t H a k y).holds s) : H (a+1) s := by
  unfold Labels.after at h
  split at h <;> exact h

/-- Single-run inputs remaining after the static route and link checks. -/
structure Visits (L : Labels) (path : Path c t i j) (p : Payload) where
  events : CT0Decode.Events
  dest : At (L.point (p.holds L path) path.cycles j) (c.pc t j)
  visit : ∀ a k y n, path.visit a k y n →
    CT0Decode.Visit c t k (L.point (p.holds L path) a k) (L.after t (p.holds L path) a k y)

structure Data (L : Labels) (path : Path c t i j) (p : Payload) extends Visits L path p where
  child : ∀ a k y n, path.visit a k y n → ordinary (t.flow k) = false →
    Child c t k (L.callee k) (L.after t (p.holds L path) a k y)
      (L.point (p.holds L path) (a+(1+n)) y) n

def Visits.leaf {p : Payload} (d : Visits L path p)
    (h : (List.range t.count).all (fun k => ordinary (t.flow k)) = true) : Data L path p where
  toVisits := d
  child a k y n v call := by
    have eq := List.all_eq_true.mp h k (List.mem_range.mpr (path.edge a k y n v).1)
    rw [call] at eq
    contradiction

def Data.inputs {p : Payload} (d : Data L path p) (linked : Linked c t L) :
    Inputs L path (p.holds L path) where
  events := d.events
  linked := linked
  dest := d.dest
  child := d.child
  facts a k y n v :=
    ⟨d.visit a k y n v,fun r hr _ _ hs hu =>
      ((afterHolds hs).2 a k y n v rfl r hr).trans ((afterHolds hu).2 a k y n v rfl r hr).symm⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0LabelPlan
end
