/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Cycle.Export.SimdStructL5BP2
public import IsaWitness.ModelIface.Arch.Export.UserProfileReturn
public import CertiFFI.Card.Execution.Release.Export.Retry

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
namespace CertiFFI.Card.Execution.Release.Export.Profile
set_option autoImplicit false

namespace ProfileOrder

theorem speReturns [IsaWitness.ModelIface.ModelFacts.ForArch]
    (ar ex at' : BitVec 1) (load : Bool) :
    Prog.Returns (speExtendedTail ar ex at' load) := by
  intro s
  unfold speExtendedTail
  rw [run_test_l2]
  split
  · obtain ⟨t, hr⟩ := IsaWitness.ModelIface.Arch.UserProfileReturn.loadStore s ar ex at' load
    refine ⟨t, ?_⟩
    change EStateM.bind (Call.profile (.speSampleExtendedLoadStore ar ex at' load)).run
      (fun _ => Prog.done.run) s = _
    rw [EStateM.bind, hr]
    rfl
  · exact ⟨_, rfl⟩

theorem done : ProfileOrder .done := trivial
theorem fail {e : State → exception} : ProfileOrder (.raise e) := trivial
theorem bump {site : Nat} {p : Prog} (h : ProfileOrder p) : ProfileOrder (.bump site p) := h
theorem skip {sites : Regs → List Nat} {p : Prog} (h : ProfileOrder p) : ProfileOrder (.skip sites
    p) := h
theorem peek {α : Type} {f : Regs → α} {k : α → Prog} (h : ∀ a, ProfileOrder (k a)) :
    ProfileOrder (.peek f k) := fun a => h a
theorem choice {α : Type} {site : Nat} {u : Undef α} {k : α → Prog} (h : ∀ a, ProfileOrder (k a)) :
    ProfileOrder (.choose site u k) := fun a => h a
theorem test {c : State → Bool} {a b : Prog} (ha : ProfileOrder a) (hb : ProfileOrder b) :
    ProfileOrder (.test c a b) := And.intro ha hb
theorem call {α : Type} {c : State → Call α} {k : α → Prog}
    (nt : ∀ s, ¬ PartTakenTerm (c s)) (h : ∀ a, ProfileOrder (k a)) :
    ProfileOrder (.call c k) := Or.inl ⟨nt, h⟩
theorem write {g fp} {k : Prog} (h : Prog.Returns k) :
    ProfileOrder (.setRegs g fp k) := Or.inr h

theorem base (rn : BitVec 5) {k : BitVec 64 → Prog} (h : ∀ a, ProfileOrder (k a)) :
    ProfileOrder (baseProg rn k) := by
  unfold baseProg
  split
  · exact bump (skip (test (call (fun _ h => h) (fun _ => peek h)) (peek h)))
  · exact peek h

theorem decode {p : Prog} (see : Int) (ks : List Nat) (h : ProfileOrder p) :
    ProfileOrder (Impl.BtiStep.decodePrefix see ks p) := by
  have hks : ProfileOrder (Impl.BtiStep.bumps ks p) := by
    induction ks with
    | nil => exact h
    | cons _ _ ih => exact bump ih
  exact Or.inl ⟨see_disjoint_projection, hks⟩

theorem eod (b : Bool) {p : Prog} (h : ProfileOrder p) : ProfileOrder (Impl.EodCases.eodW b p) := by
  cases b
  · exact h
  · exact test (call (fun _ h => h) fun _ => h) h

theorem eodCases {F : Type} (D : Bool → F → Prog) (see : Int) (ks : List Nat)
    (h : ∀ b v, ProfileOrder (D b v)) : ∀ cs ∈ Impl.EodCases.cases D see ks,
      ∀ (real : Type) [SailReal real] v, ProfileOrder (cs.prog real v) := by
  intro cs hc R _ v
  simp only [Impl.EodCases.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact decode see ks (h false v)
  · exact decode see ks (h true v)


theorem cases {F : Type} (E : Impl.BtiStep.ExecSpec F) (see : Int) (ks : List Nat)
    (h : ∀ v, ProfileOrder (E.prog v)) : ∀ cs ∈ Impl.BtiStep.cases E see ks,
      ∀ (real : Type) [SailReal real] v, ProfileOrder (cs.prog real v) := by
  intro cs hc R _ v
  simp only [Impl.BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact decode see ks (h v)
  · exact decode see ks (test (call (fun _ h => h) fun _ => h v) (h v))

end ProfileOrder

end CertiFFI.Card.Execution.Release.Export.Profile
