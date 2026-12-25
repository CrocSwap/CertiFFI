/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EntryCT0Actual
public import CertiFFI.Programs.Signer.Function.Card.EntryCT0Witness
import CertiFFI.Card.WitnessType

/-! D2775 exercise for CT0: the witness type of `ct0Contract` is inhabited by the X pair with
differing secrets (`ct0Witness`), so the contract is not vacuous on its guard. -/

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
set_option autoImplicit false
set_option maxRecDepth 40000

theorem ct0EntryExercise : phasec_witness_type% ct0Contract [] [] := by
  obtain ⟨r, k₁, k₂, s₁, s₂, e₁, e₂, X, -⟩ := ct0Witness
  exact ⟨r, k₁, k₂, s₁, s₂, e₁, e₂, True.intro, X, ct0Contract X⟩

/-- Claim-review exercise on the model run (review LOW-1): on the witness pair, the nested (a)
guard and conclusion are inhabited. Entry 1 has a first-return run, and entry 2 has a partner of
the same length with the same erased observations and low-equal results. -/
theorem ct0ModelExercise : ∃ r k₁ k₂ s₁ s₂ e₁ e₂, CT0X r k₁ k₂ s₁ s₂ e₁ e₂ ∧ e₁.a ≠ e₂.a ∧
    ∃ xs₁ t₁ xs₂ t₂, UserFirst r.main k₁ s₁ e₁.ret xs₁ t₁ ∧ xs₁.length ≤ 35 ∧
      UserFirst r.main k₂ s₂ e₂.ret xs₂ t₂ ∧ xs₂.length = xs₁.length ∧
      IsaWitness.Std.TwoRun.SameObs IsaWitness.Std.Leak.eraseValue s₁ t₁ s₂ t₂ ∧
      IsaWitness.Std.TwoRun.Low (ct0Lab (limbSec e₁.pa e₁.pb s₁) 35) t₁ t₂ := by
  obtain ⟨r, k₁, k₂, s₁, s₂, e₁, e₂, X, differ⟩ := ct0Witness
  have res := ct0Contract X
  obtain ⟨xs₁, t₁, first₁, len₁⟩ := res.uninterrupted.1
  obtain ⟨xs₂, t₂, first₂, len₂, obs, low⟩ := res.uninterrupted.2 xs₁ t₁ first₁
  exact ⟨r, k₁, k₂, s₁, s₂, e₁, e₂, X, differ, xs₁, t₁, xs₂, t₂, first₁, len₁, first₂, len₂,
    obs, low⟩

section Busy
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Walk
open CertiFFI.Card.Interrupt.Entry (CardReturned)
open OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Standard.SealStep
open IsaWitness.Std (State)

/-- Some address lies above everything that the events touch. -/
private theorem above (es : List Sail.ConcurrencyInterfaceV1.Event) :
    ∃ b, ∀ e ∈ es, ∀ a, Touches e a → a < b := by
  induction es with
  | nil => exact ⟨0, by simp⟩
  | cons e es ih =>
    obtain ⟨b, rest⟩ := ih
    have one : ∃ c, ∀ a, Touches e a → a < c := by
      cases e with
      | memRead pa n _ _ _ => exact ⟨pa + n, by rintro a ⟨i, _, rfl⟩; omega⟩
      | memWrite pa n _ _ _ _ => exact ⟨pa + n, by rintro a ⟨i, _, rfl⟩; omega⟩
      | _ => exact ⟨0, fun _ h => h.elim⟩
    obtain ⟨c, this⟩ := one
    refine ⟨b + c, fun x hx a ha => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · have := this a ha; omega
    · have := rest x hx a ha; omega

private theorem mono {used : Nat → Prop} {main : Nat} {k l : LinuxK} {s t : State} {xs : List RunStep}
    {ks : List LinuxK} {os : List V1ProcessFrame.Source} (p : PathOf (cycleEdge main) k s xs ks os l t) :
    PathOf (Shared used main) k s xs ks os l t := by
  induction p with
  | nil => exact .nil _ _
  | cons pre edge _ ih => exact .cons pre (.inl edge) ih

/-- Every run without interruption has one next to it that starts with another byte in memory, and in which somebody
else gives this byte a third value before the first instruction. All instructions run on this changed memory. -/
private theorem busy {main n : Nat} {k : LinuxK} {s t : State} {ret : VA} {xs : List RunStep}
    (c : UserFirst main k s ret xs t) (len : xs.length = n) (el : s.regs.PSTATE.EL = 0#2)
    (away : ¬ CardReturned ret s) :
    ∃ q ys v, Agrees (UsedBy n s) s q ∧ q.mem ≠ s.mem ∧ SharedFirst (UsedBy n s) main k q ret ys v ∧
      ∃ y ∈ ys, y.env = true ∧ y.post.mem ≠ y.pre.mem ∧ y.post.mem ≠ s.mem := by
  obtain ⟨ks, os, path, back, first⟩ := c
  have path : PathOf (cycleEdge main) k s xs ks os k t := path
  obtain ⟨b, high⟩ := above (xs.flatMap logged)
  have free : ¬ UsedBy n s b := fun h => by
    obtain ⟨e, he, ha⟩ := (used_iff path len b).mp h
    exact Nat.lt_irrefl _ (high e he b ha)
  obtain ⟨x, is⟩ : ∃ x, x = s.mem.getD b 0 := ⟨_, rfl⟩
  have kept : ∀ c a, UsedBy n s a → (s.mem.insert b c).get? a = s.mem.get? a := by
    intro c a ha
    have ne : b ≠ a := fun h => free (h ▸ ha)
    simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, ne]
  have new : ∀ c, c ≠ x → s.mem.insert b c ≠ s.mem := by
    intro c ne h
    have eq := congrArg (fun m => m.getD b 0) h
    simp only [Std.ExtHashMap.getD_insert_self] at eq
    exact ne (eq.trans is.symm)
  have third : s.mem.insert b (x + 2) ≠ s.mem.insert b (x + 1) := by
    intro h
    have eq := congrArg (fun m => m.getD b 0) h
    simp only [Std.ExtHashMap.getD_insert_self] at eq
    bv_omega
  have low := level (used := UsedBy n s) (mono path) el
  obtain ⟨ys, ls, ps, w, run, -, stay, fin⟩ := follow (used := UsedBy n s) (ret := ret) path
    (fun x hx e he a ha => (used_iff path len a).mpr ⟨e, List.mem_flatMap.mpr ⟨x, hx, he⟩, ha⟩)
    (fun x hx h => first x hx ⟨low x hx, h⟩) (q := { s with mem := s.mem.insert b (x + 2) }) ⟨_, rfl, kept _⟩
  let q : State := { s with mem := s.mem.insert b (x + 1) }
  let st : RunStep := ⟨main, true, .cycle, q, { s with mem := s.mem.insert b (x + 2) }⟩
  have out : Shared (UsedBy n s) main k st .environment k :=
    .inr ⟨rfl, rfl, rfl, _, rfl, fun a ha => (kept _ a ha).trans (kept _ a ha).symm⟩
  refine ⟨q, st :: ys, w, ⟨_, rfl, kept _⟩, new _ (by bv_omega), ⟨_, _, _, .cons rfl out (mono run), ?_, ?_⟩,
    st, List.mem_cons_self, rfl, third, new _ (by bv_omega)⟩
  · unfold CardReturned at back ⊢
    rw [fin.regs]
    exact back
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact away
    · exact fun h => stay y hy h.2

/-- Exercise for part (c) of `ct0Contract`: on the witness pair, whose secrets differ, both entries have a run that
starts with another byte in memory and in which somebody else changes it to a third value before the first instruction.
The two runs have the same erased events. -/
theorem ct0SharedExercise : ∃ r k₁ k₂ s₁ s₂ e₁ e₂, CT0X r k₁ k₂ s₁ s₂ e₁ e₂ ∧ e₁.a ≠ e₂.a ∧
    ∃ q₁ q₂ xs₁ t₁ xs₂ t₂, q₁.mem ≠ s₁.mem ∧ q₂.mem ≠ s₂.mem ∧
      SharedFirst (UsedBy 35 s₁) r.main k₁ q₁ e₁.ret xs₁ t₁ ∧
      SharedFirst (UsedBy 35 s₁) r.main k₂ q₂ e₂.ret xs₂ t₂ ∧
      (∃ x ∈ xs₁, x.env = true ∧ x.post.mem ≠ x.pre.mem ∧ x.post.mem ≠ s₁.mem) ∧
      (∃ x ∈ xs₂, x.env = true ∧ x.post.mem ≠ x.pre.mem ∧ x.post.mem ≠ s₂.mem) ∧
      IsaWitness.Std.TwoRun.SameObs IsaWitness.Std.Leak.eraseValue q₁ t₁ q₂ t₂ := by
  obtain ⟨r, k₁, k₂, s₁, s₂, e₁, e₂, X, differ⟩ := ct0Witness
  have res := ct0Contract X
  obtain ⟨xs₁, t₁, first₁, -⟩ := res.uninterrupted.1
  obtain ⟨xs₂, t₂, first₂, len, -, -⟩ := res.uninterrupted.2 xs₁ t₁ first₁
  have start {k : LinuxK} {s t : State} {e : LArgs} {xs : List RunStep} (x : XL r e k s)
      (h : UserFirst r.main k s e.ret xs t) : xs.length = 35 ∧ ¬ CardReturned e.ret s := by
    obtain ⟨_, _, p, ret, first⟩ := h
    have n := (refIndexed x p ret first).1
    refine ⟨n, ?_⟩
    cases p with
    | nil => simp at n
    | cons pre _ _ => exact pre ▸ first _ List.mem_cons_self
  obtain ⟨n₁, a₁⟩ := start X.left.1 first₁
  obtain ⟨n₂, a₂⟩ := start X.right.1 first₂
  obtain ⟨q₁, ys₁, v₁, at₁, m₁, o₁, w₁⟩ := busy first₁ n₁ X.left.1.env.level a₁
  obtain ⟨q₂, ys₂, v₂, at₂, m₂, o₂, w₂⟩ := busy first₂ n₂ X.right.1.env.level a₂
  rw [show UsedBy 35 s₂ = UsedBy 35 s₁ from funext fun a => propext (res.shared.1 a)] at at₂ o₂
  exact ⟨r, k₁, k₂, s₁, s₂, e₁, e₂, X, differ, q₁, q₂, ys₁, v₁, ys₂, v₂, m₁, m₂, o₁, o₂, w₁, w₂,
    ((res.shared.2 q₁ q₂ at₁ at₂).2.2 _ _ _ _ o₁ o₂).2.2.1⟩
end Busy

end CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
end
