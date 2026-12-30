/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.JointClaimFacts
import OSWitness.Standard.V1CallLinuxDefs
/-! # A call has only one return
In the model the processor goes from one state to exactly one other. So "each return that can come" is "the return that comes", and for `quiet` the words of the joint claim about a called function say the same as those of the claims before it.
NOT SAID HERE: that a return comes. That stays an assumption about the called function. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

private theorem samePost {main : Nat} {a b : LinuxK} {p q : _root_.OSWitness.Machine.RunStep} {o r} {i j : LinuxK}
    (x : cycleEdge main a p o i) (y : cycleEdge main b q r j) (eq : p.pre = q.pre) : p.post = q.post := by
  have first := x.2.2.2.2.2.1
  have second := y.2.2.2.2.2.1
  rw [eq] at first
  unfold SailCycleV42 at first second
  injection first.symm.trans second

/-- Two ways from one state to a state of `avoid`, neither with such a state before its end, end in the same state. -/
theorem paths_meet {avoid : State → Prop} {main : Nat} {a b c d : LinuxK} {s t u : State} {xs ys : List _root_.OSWitness.Machine.RunStep} {ks ls : List LinuxK}
    {os ps : List OSWitness.Standard.V1ProcessFrame.Source} (x : PathOf (cycleEdge main) a s xs ks os b t) (y : PathOf (cycleEdge main) c s ys ls ps d u)
    (hx : ∀ st ∈ xs, ¬ avoid st.pre) (hy : ∀ st ∈ ys, ¬ avoid st.pre) (ht : avoid t) (hu : avoid u) : t = u := by
  induction x generalizing c ys ls ps with
  | nil =>
    cases y with
    | nil => rfl
    | cons pre _ _ => exact absurd (by rw [pre]; exact ht) (hy _ List.mem_cons_self)
  | cons pre edge _ ih =>
    cases y with
    | nil => exact absurd (by rw [pre]; exact hu) (hx _ List.mem_cons_self)
    | cons eq next tail =>
      rw [← samePost edge next (pre.trans eq.symm)] at tail
      exact ih tail (fun z h => hx z (List.mem_cons_of_mem _ h)) (fun z h => hy z (List.mem_cons_of_mem _ h)) ht

theorem returns_once {own : Own} {h : History} {E : Env} {v t u : State} {r z : Dealt} (one : Returns .quiet E v t r own h) (two : Returns .quiet E v u z own h) : t = u := by
  obtain ⟨at1, n, way1⟩ := one.1
  obtain ⟨at2, m, way2⟩ := two.1
  obtain ⟨xs, ks, os, px, _, ax⟩ := way1 0 (v1QuietK 1 0#64)
  obtain ⟨ys, ls, ps, py, _, ay⟩ := way2 0 (v1QuietK 1 0#64)
  exact paths_meet px py ax ay (.inl at1) (.inl at2)

/-- So today's words about a called function and the new ones say the same. -/
theorem behaves_iff {own : Own} {h : History} {c : Library.Contract} {E : Env} {room : Nat} {v : State} : Behaves .quiet false .call c E room v own h ↔ Library.Behaves c E room v :=
  ⟨behaves_old, behaves_new fun _ _ _ _ => returns_once⟩
/-- The same for a jump at the end. -/
theorem behaves_jump_iff {own : Own} {h : History} {signs : Bool} {c : Library.Contract} {E : Env} {room : Nat} {v : State} : Behaves .quiet signs .last c E room v own h ↔ Through.BehavesLast c E room v :=
  ⟨fun ⟨⟨t, r, ⟨back, n, way⟩, eq⟩, each⟩ => ⟨n, t, back, way, each t r ⟨⟨back, n, way⟩, eq⟩⟩,
   fun ⟨n, t, back, way, holds⟩ => ⟨⟨t, .none, ⟨back, n, way⟩, rfl⟩, fun _ _ other => returns_once (own := own) (h := h) (r := .none) ⟨⟨back, n, way⟩, rfl⟩ other ▸ holds⟩⟩
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
