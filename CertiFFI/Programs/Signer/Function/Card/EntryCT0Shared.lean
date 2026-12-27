/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EntryCT0Run

/-! # CT0 entry card, part (c): others write to memory at the same time

`along` in StepLimit.lean shows that a run with writes from outside, which change no byte that the function uses, goes
along the run without them. It ends in the same state except for other memory. The events are part of that state, so
part (a) carries over to any two such runs. -/

@[expose] public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Walk
open CertiFFI.Card.Entry.CallSafety.Claim
open OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.TwoRun
open IsaWitness.Std.MemModel.Bridge
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
set_option autoImplicit false

section Log
variable {main main' n : Nat} {k k' l l' : LinuxK} {s t v : State} {xs ys : List _root_.OSWitness.Machine.RunStep} {ks ls : List LinuxK}
  {os ps : List V1ProcessFrame.Source} {o : V1ProcessFrame.Source} {st : _root_.OSWitness.Machine.RunStep}

/-- An instruction only adds to the events. -/
private theorem stepLog (h : cycleEdge main k st o l) :
    st.post.events.toList = st.pre.events.toList ++ logged st := by
  have run := h.2.2.2.2.2.1
  unfold SailCycleV42 at run
  obtain ⟨d, eq, -⟩ := (topLevel_readLogged (real := Rat) ()).1 (resetSeeV42 st.pre)
  change (finSt (IsaWitness.Std.Cycle.machineTop Rat (resetSeeV42 st.pre))).events.toList =
    st.pre.events.toList ++ d at eq
  rw [run] at eq
  change st.post.events.toList = _ at eq
  unfold CertiFFI.Card.Entry.CallSafety.Claim.logged
  rw [eq, ← Array.length_toList, List.drop_left]

private theorem pathLog (p : PathOf (cycleEdge main) k s xs ks os l t) :
    t.events.toList = s.events.toList ++ xs.flatMap logged := by
  induction p with
  | nil => simp
  | cons pre edge _ ih =>
    subst pre
    rw [ih, _root_.CertiFFI.Programs.Signer.Runtime.EntryCard.CT0.stepLog edge]
    simp

/-- Two runs from one state make the same instructions, as far as the shorter one goes. -/
private theorem sameSteps (y : PathOf (cycleEdge main') k' s ys ls ps l' v)
    (x : PathOf (cycleEdge main) k s xs ks os l t) (le : ys.length ≤ xs.length) :
    ∀ b ∈ ys, ∃ a ∈ xs, logged a = logged b := by
  induction y generalizing k xs ks os with
  | nil => simp
  | cons pre edge _ ih =>
    subst pre
    cases x with
    | nil => simp at le
    | cons pre' edge' tail =>
      have f := edge.2.2.2.2.2.1
      have g := edge'.2.2.2.2.2.1
      unfold SailCycleV42 at f g
      rw [pre'] at g
      injection g.symm.trans f with _ post
      rw [post] at tail
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨_, List.mem_cons_self, by unfold CertiFFI.Card.Entry.CallSafety.Claim.logged; rw [pre', post]⟩
      · obtain ⟨a, ha, eq⟩ := ih tail (Nat.le_of_succ_le_succ le) b hb
        exact ⟨a, List.mem_cons_of_mem _ ha, eq⟩

/-- The bytes that a call of `n` instructions uses are those in the events of its run. -/
theorem used_iff (x : PathOf (cycleEdge main) k s xs ks os l t) (len : xs.length = n) (a : Nat) :
    UsedBy n s a ↔ ∃ e ∈ xs.flatMap logged, Touches e a := by
  constructor
  · rintro ⟨_, _, _, ys, _, _, _, p, le, y, hy, e, he, ha⟩
    obtain ⟨z, hz, eq⟩ := sameSteps p x (by omega) y hy
    exact ⟨e, List.mem_flatMap.mpr ⟨z, hz, eq ▸ he⟩, ha⟩
  · rintro ⟨e, he, ha⟩
    obtain ⟨z, hz, he⟩ := List.mem_flatMap.mp he
    exact ⟨main, k, l, xs, ks, os, t, x, by omega, z, hz, e, he, ha⟩

private theorem touches_erase (e : Sail.ConcurrencyInterfaceV1.Event) (a : Nat) :
    Touches (eraseValue e) a ↔ Touches e a := by
  cases e <;> exact Iff.rfl

private theorem touches_map (es : List Sail.ConcurrencyInterfaceV1.Event) (a : Nat) :
    (∃ e ∈ es.map eraseValue, Touches e a) ↔ ∃ e ∈ es, Touches e a := by
  constructor
  · rintro ⟨_, mem, ha⟩
    obtain ⟨e, old, rfl⟩ := List.mem_map.mp mem
    exact ⟨e, old, (touches_erase e a).mp ha⟩
  · rintro ⟨e, he, ha⟩
    exact ⟨_, List.mem_map_of_mem he, (touches_erase e a).mpr ha⟩

theorem level {used : Nat → Prop} (p : PathOf (Shared used main) k s xs ks os l t)
    (el : s.regs.PSTATE.EL = 0#2) : ∀ x ∈ xs, x.pre.regs.PSTATE.EL = 0#2 := by
  induction p with
  | nil => simp
  | cons pre edge _ ih =>
    subst pre
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact el
    · refine ih ?_ x hx
      rcases edge with h | ⟨_, _, _, m, post, _⟩
      · exact h.2.2.2.2.2.2.2
      · rw [post]; exact el

private theorem quiet (p : PathOf (cycleEdge main) k s xs ks os l t) : ∀ x ∈ xs, x.pre.regs.PSTATE.EL = 0#2 := by
  induction p with
  | nil => simp
  | cons _ edge _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact edge.2.2.2.2.2.2.1
    · exact ih x hx

/-- A run with writes from outside, from a start that differs only in unused bytes, goes on like the run without them. -/
private theorem finishes {used : Nat → Prop} {ret : VA} {q : State} (c : UserFirst main k s ret xs t)
    (len : xs.length = n) (sub : ∀ a, UsedBy n s a → used a) (el : s.regs.PSTATE.EL = 0#2) (at_q : Agrees used s q)
    {ys : List _root_.OSWitness.Machine.RunStep} {ls : List LinuxK} {ps : List V1ProcessFrame.Source}
    (other : PathOf (Shared used main) k q ys ls ps l v) (away : ∀ st ∈ ys, ¬ CardReturned ret st.pre) :
    ∃ zs w, UserFirst main l v ret zs w ∧ own ys + zs.length = n ∧ Agrees used t w := by
  obtain ⟨ks, os, path, back, first⟩ := c
  have path : PathOf (cycleEdge main) k s xs ks os k t := path
  have low : q.regs.PSTATE.EL = 0#2 := by rw [at_q.regs]; exact el
  have ok : ∀ x ∈ xs, ∀ e ∈ logged x, ∀ a, Touches e a → used a :=
    fun x hx e he a ha => sub a ((used_iff path len a).mpr ⟨e, List.mem_flatMap.mpr ⟨x, hx, he⟩, ha⟩)
  obtain ⟨rfl, zs, ms, qs, p, tail, sum, mem, now⟩ := along (ret := ret) other path ok back.2
    (fun y hy h => away y hy ⟨level other low y hy, h⟩) at_q
  obtain ⟨us, _, _, w, run, same, stay, fin⟩ := follow (ret := ret) tail (fun z hz => ok z (mem z hz))
    (fun z hz h => first z (mem z hz) ⟨quiet tail z hz, h⟩) now
  refine ⟨us, w, ⟨_, _, run, ?_, fun st hst h => stay st hst h.2⟩, by omega, fin⟩
  unfold CardReturned at back ⊢
  rw [fin.regs]
  exact back

/-- A run with writes from outside ends like the run without them. -/
private theorem ends {used : Nat → Prop} {ret : VA} {q : State} (c : UserFirst main k s ret xs t) (len : xs.length = n)
    (sub : ∀ a, UsedBy n s a → used a) (el : s.regs.PSTATE.EL = 0#2) (at_q : Agrees used s q)
    (o : SharedFirst used main k q ret ys v) : own ys = n ∧ Agrees used t v := by
  obtain ⟨_, _, _, other, there, away⟩ := o
  obtain ⟨zs, w, ⟨_, _, rest, _, none⟩, sum, now⟩ := finishes c len sub el at_q other away
  cases rest with
  | nil => exact ⟨by simpa using sum, now⟩
  | cons pre _ _ => exact (none _ List.mem_cons_self (by rw [pre]; exact there)).elim
end Log

variable {r : LaunchRecord} {k₁ k₂ : LinuxK} {s₁ s₂ : State} {e₁ e₂ : LArgs}

/-- **CT0 (c)**: part (a) for any two runs, each with its own writes from outside. -/
theorem ct0Shared (X : CT0X r k₁ k₂ s₁ s₂ e₁ e₂) :
    (∀ a, UsedBy 35 s₂ a ↔ UsedBy 35 s₁ a) ∧
    ∀ q₁ q₂, Agrees (UsedBy 35 s₁) s₁ q₁ → Agrees (UsedBy 35 s₁) s₂ q₂ →
      Finishes (UsedBy 35 s₁) r.main k₁ q₁ e₁.ret 35 ∧ Finishes (UsedBy 35 s₁) r.main k₂ q₂ e₂.ret 35 ∧
      ∀ xs₁ t₁ xs₂ t₂, SharedFirst (UsedBy 35 s₁) r.main k₁ q₁ e₁.ret xs₁ t₁ →
        SharedFirst (UsedBy 35 s₁) r.main k₂ q₂ e₂.ret xs₂ t₂ →
        own xs₁ = 35 ∧ own xs₂ = 35 ∧ SameObs eraseValue q₁ t₁ q₂ t₂ ∧
          Low { pub := ltbPub 35, pubMem := fun p => UsedBy 35 s₁ p ∧ ¬ limbSec e₁.pa e₁.pb s₁ p } t₁ t₂ := by
  obtain ⟨⟨c₁, d₁, h₁, -⟩, pair⟩ := ct0Uninterrupted X
  obtain ⟨c₂, d₂, h₂, len, obs, low⟩ := pair c₁ d₁ h₁
  have n₁ : c₁.length = 35 := by
    obtain ⟨_, _, p, ret, first⟩ := h₁
    exact (refIndexed X.left.1 p ret first).1
  have n₂ := len.trans n₁
  have same : ∀ a, UsedBy 35 s₂ a ↔ UsedBy 35 s₁ a := by
    intro a
    obtain ⟨_, _, p, _, _⟩ := h₁
    obtain ⟨_, _, q, _, _⟩ := h₂
    have p : PathOf (cycleEdge r.main) _ _ _ _ _ _ _ := p
    have q : PathOf (cycleEdge r.main) _ _ _ _ _ _ _ := q
    obtain ⟨es, es', eq, eq', eqs⟩ := obs
    rw [pathLog p] at eq
    rw [pathLog q] at eq'
    rw [used_iff p n₁, used_iff q n₂, List.append_cancel_left eq, List.append_cancel_left eq',
      ← touches_map es, ← touches_map es', eqs]
  have to₂ := fun a h => (same a).mp h
  refine ⟨same, fun q₁ q₂ at₁ at₂ => ⟨fun xs ks os l v p away => ?_, fun xs ks os l v p away => ?_, ?_⟩⟩
  · obtain ⟨ys, t, first, sum, -⟩ := finishes h₁ n₁ (fun _ h => h) X.left.1.env.level at₁ p away
    exact ⟨ys, t, first, sum⟩
  · obtain ⟨ys, t, first, sum, -⟩ := finishes h₂ n₂ to₂ X.right.1.env.level at₂ p away
    exact ⟨ys, t, first, sum⟩
  · intro xs₁ t₁ xs₂ t₂ o₁ o₂
    obtain ⟨l₁, m₁, rfl, a₁⟩ := ends h₁ n₁ (fun _ h => h) X.left.1.env.level at₁ o₁
    obtain ⟨l₂, m₂, rfl, a₂⟩ := ends h₂ n₂ to₂ X.right.1.env.level at₂ o₂
    obtain ⟨_, rfl, -⟩ := at₁
    obtain ⟨_, rfl, -⟩ := at₂
    refine ⟨l₁, l₂, obs, low.regs, low.choice, low.occ, ?_, low.inv, low.inv'⟩
    rintro p ⟨used, sec⟩
    exact (a₁ p used).trans ((low.mem p sec).trans (a₂ p used).symm)

end CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
end
