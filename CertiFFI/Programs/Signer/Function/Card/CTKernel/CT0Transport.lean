/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Route

/-! Transport a nonempty schedule to a caller's actual reached states. Every
interior label retains the original invariant and a prefix from the caller. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Route
open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Leak
open CertiFFI.Card.Walk.CT0Step CertiFFI.Card.Walk.Listing
open CertiFFI.Card.Walk.RegionRelLoop
open CT0KernelEnv
set_option autoImplicit false

variable {c : Context} {p q : Point} {A B : SLab} {ts : List Text}

structure Transport (c : Context) (p q : Point) (K : Schedule A B) : Prop where
  positive : 0 < K.steps
  enter : (p.lab c).Le A
  exit : ∀ s t, reached p.holds K.steps s → reached p.holds K.steps t →
    SLow B s t → SLow (q.lab c) s t

namespace Transport

def label (c : Context) (p q : Point) (K : Schedule A B) (i : Nat) : SLab :=
  if i = 0 then p.lab c else if i = K.steps then q.lab c else
    { K.sched i with sinv := fun s => (K.sched i).sinv s ∧ reached p.holds i s }

variable {K : Schedule A B}

theorem before (h : Transport c p q K) {i : Nat} (hi : i < K.steps) {s t : State}
    (a : SLow (label c p q K i) s t) :
    SLow (K.sched i) s t ∧ reached p.holds i s ∧ reached p.holds i t := by
  by_cases z : i = 0
  · subst i
    rw [K.headEq,reached_zero]
    simp only [label,ite_true] at a
    exact ⟨h.enter _ _ a,a.2⟩
  simp only [label,ite_eq_right z,ite_eq_right (Nat.ne_of_lt hi)] at a
  exact ⟨⟨a.1,a.2.1.1,a.2.2.1⟩,a.2.1.2,a.2.2.2⟩

def schedule (h : Transport c p q K) : Schedule (p.lab c) (q.lab c) where
  steps := K.steps
  sched := label c p q K
  headEq := by simp [label]
  tailEq := by simp [label,Nat.ne_of_gt h.positive]
  lockstep := fun i hi s t u a => K.lockstep i hi s t u (h.before hi a).1
  stepPairs := by
    intro i hi s t u v a b d
    obtain ⟨low,rs,rt⟩ := h.before hi a
    obtain ⟨obs,post⟩ := K.stepPairs i hi s t u v low b d
    have ru := reached_up rs b
    have rv := reached_up rt d
    refine ⟨obs,?_⟩
    simp only [label,Nat.succ_ne_zero,ite_false]
    split
    · rename_i last
      rw [last,K.tailEq] at post
      rw [last] at ru rv
      exact h.exit _ _ ru rv post
    · exact ⟨post.1,⟨post.2.1,ru⟩,post.2.2,rv⟩

theorem visible (h : Transport c p q K) (vis : Visible K) : Visible h.schedule := by
  intro i hi
  change Loc.field ._PC ∈ (label c p q K i).lab.pub
  unfold label
  split
  · exact kernelPub_pc _
  split
  · exact kernelPub_pc _
  · exact vis i hi

def cert (a : CT0FnCert ts A B) (h : Transport c p q a.lock) :
    CT0FnCert ts (p.lab c) (q.lab c) := ⟨a.ct1,h.schedule⟩

end Transport
end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Route
end
