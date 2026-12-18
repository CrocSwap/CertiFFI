/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.UserView.Interface.Abi
public import CertiFFI.Card.Rules.Release.Export.CallRule

/-!
# [X] Lift: a contract proved over an inner step keeps holding over an outer one
(runtime-premise plan §3, reviewer-3 N3; S2.4-S2.5; v2 interface, stutters allowed)

A card proved over `UserCycle` (inner states `A`, e.g. `State`) must keep its contract when the
Join runs it under OSWitness's own-step relation (outer states `B`), where environment steps
interleave. Generic form: an abstraction `α : B → A` that forgets what the card does not read
(for a svc-free card whose reads avoid `KW`: the kernel state, residency and the `KW` bytes, which
`α` may normalise), such that, from a contract entry and before its first stop:
* `hstep` (S2.4 + S2.5): every outer step is one inner step of the abstractions, or a STUTTER
  (`α u' = α u`: an interrupt that resumes the same state, reviewer-3 R1), or ends terminal.
  The environment steps folded into an OSWitness own step change only bytes the card does not read
  (KW, residency), so `α` maps the step to the card's own cycle: that is the instance's
  non-interference argument (S2.5), discharged once per card;
* `hproj`: the call view agrees with the abstraction's, except for `.mem`;
* `hcont`: content agrees outside `KW`;
* `hterm`: an inner terminal state is an outer terminal state;
* `hentry`: an outer contract entry abstracts to an inner one;
* `hwrites`, `hpost`: the inner footprint is in the outer one, and the inner post gives the outer
  post.
Then `SatisfiesSafeW` lifts (`satisfiesSafe_lift`; an outer run of `n` steps gives an inner run of
at most `n`). Contracts are partial correctness (no liveness to lift; reviewer-3 R5 (iv)).

Instance obligation (reviewer-3 V1): at OSWitness's own step, a resume can also MOVE the pc: an rseq
abort (rseq_cs nonzero and pc in its range) or a signal delivered to a handler. Neither is a
`UserCycle` step nor a stutter, so a card's lift instance must exclude both before the call's first
stop: rseq_cs = 0 (only the kernel writes it, and only 0: `RseqCsOnlyZero`) and no handler runs
(delivery is terminal).
-/

open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Std.Cycle.Call
open CertiFFI.Card.Rules.Std.Cycle.Call.CallContractW
open CertiFFI.Card.Rules.Std.Cycle.Call.CallView
open CertiFFI.Card.Rules.Std.Cycle.Call.CallViewW
open CertiFFI.Card.Rules.Std.Cycle.Call.RunUntil
open CertiFFI.Card.Rules.Std.UserView
open CertiFFI.Card.Rules.Std.UserView.Abi
set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.CallLift
open CertiFFI.Card.Rules.Std.Cycle.Call IsaWitness.Std.UserView.Abi
open CertiFFI.Card.Rules.Release.Export.CallDecompose

@[expose] public section

/-- `w` is `v` with its EL0 byte read replaced: every other call-view field agrees. -/
def SameButMem (v w : CallViewW) : Prop := w = { v with mem := w.mem }

section
variable {A B σ : Type} (stepA : A → A → Prop) (stepB : B → B → Prop)
  (projA : A → CallViewW) (projB : B → CallViewW)
  (contA : A → VA → Option (BitVec 8)) (contB : B → VA → Option (BitVec 8))
  (KW : VA → Prop) (Resv : CallViewW → Nat → Prop) (TA : A → Prop) (TB : B → Prop)
  (entry : VA) (C : CallContractW σ) (α : B → A)

/-- The lift's hypotheses on the abstraction (safety part). -/
structure LiftSafe : Prop where
  hproj : ∀ b, SameButMem (projA (α b)) (projB b)
  hcont : ∀ b va, ¬ KW va → contB b va = contA (α b) va
  hterm : ∀ b, TA (α b) → TB b
  hentry : ∀ s ret g, CallEntryW projB Resv entry C s ret g →
    CallEntryW projA Resv entry C (α s) ret g
  hwrites : ∀ s g va, C.writes (projA (α s)) g va → C.writes (projB s) g va
  hpost : ∀ s t g g', C.post (projA (α s)) g (projA (α t)) g' → C.post (projB s) g (projB t) g'
  hstep : ∀ s ret g, CallEntryW projB Resv entry C s ret g → ∀ u,
    ReachedBeforeW stepB projB TB s ret u ∨ u = s → ∀ u', stepB u u' →
      stepA (α u) (α u') ∨ α u' = α u ∨ TB u'

end

variable {A B σ : Type} {stepA : A → A → Prop} {stepB : B → B → Prop}
  {projA : A → CallViewW} {projB : B → CallViewW}
  {contA : A → VA → Option (BitVec 8)} {contB : B → VA → Option (BitVec 8)}
  {KW : VA → Prop} {Resv : CallViewW → Nat → Prop} {TA : A → Prop} {TB : B → Prop}
  {entry : VA} {C : CallContractW σ} {α : B → A}

theorem sameButMem_pc {v w : CallViewW} (h : SameButMem v w) : w.pc = v.pc := by rw [h]
theorem sameButMem_sp {v w : CallViewW} (h : SameButMem v w) : w.sp = v.sp := by rw [h]
theorem sameButMem_tpidr {v w : CallViewW} (h : SameButMem v w) : w.tpidr = v.tpidr := by rw [h]
theorem sameButMem_readable {v w : CallViewW} (h : SameButMem v w) : w.readable = v.readable := by
  rw [h]
theorem sameButMem_exec {v w : CallViewW} (h : SameButMem v w) : w.exec = v.exec := by rw [h]
theorem sameButMem_writable {v w : CallViewW} (h : SameButMem v w) : w.writable = v.writable := by
  rw [h]

/-- `Preserved` reads no memory. -/
theorem preserved_sameButMem {v v' w w' : CallViewW} (hv : SameButMem v w) (hv' : SameButMem v' w')
    (h : Preserved v.toView v'.toView) : Preserved w.toView w'.toView := by
  rw [hv, hv']; exact h

/-- Returns correspond through `α` (PC and SP agree). -/
theorem returned_iff (hp : ∀ b, SameButMem (projA (α b)) (projB b)) (s b : B) (ret : VA) :
    ReturnedW projB s b ret ↔ ReturnedW projA (α s) (α b) ret := by
  unfold ReturnedW
  rw [sameButMem_pc (hp b), sameButMem_sp (hp b), sameButMem_sp (hp s)]

/-- An inner stop at `α b` is an outer stop at `b`. -/
theorem callStop_of_inner (hp : ∀ b, SameButMem (projA (α b)) (projB b))
    (ht : ∀ b, TA (α b) → TB b) {s b : B} {ret : VA}
    (h : CallStopW projA TA (α s) ret (α b)) : CallStopW projB TB s ret b :=
  h.elim (fun hR => Or.inl ((returned_iff hp s b ret).mpr hR)) (fun hT => Or.inr (ht b hT))

/-- Split the last step off a `RunUntil`. -/
theorem runUntil_unsnoc {St : Type} {step : St → St → Prop} {stop : St → Prop} :
    ∀ {n : Nat} {s t : St}, RunUntil step stop (n + 1) s t →
      ∃ u, RunUntil step stop n s u ∧ (n ≠ 0 → ¬ stop u) ∧ step u t := by
  intro n
  induction n with
  | zero =>
    intro s t h
    cases h with
    | succ hs _ hr => cases hr; exact ⟨s, .zero s, fun h => absurd rfl h, hs⟩
  | succ n ih =>
    intro s t h
    cases h with
    | @succ _ _ v _ hs hv hr =>
      obtain ⟨u, hru, hnu, hut⟩ := ih hr
      refine ⟨u, .succ hs (fun _ => hv (Nat.succ_ne_zero _)) hru, fun _ => ?_, hut⟩
      cases n with
      | zero => cases hru; exact hv (Nat.succ_ne_zero _)
      | succ n => exact hnu (Nat.succ_ne_zero _)

/-- **Run simulation** (with stutters): an outer run of `n` steps from a contract entry, meeting no
stop before its end, ends terminal or is an inner run of AT MOST `n` steps of the abstractions
meeting no inner stop before its end (reviewer-3 R1, plant P3). -/
theorem run_lift (H : LiftSafe stepA stepB projA projB contA contB KW Resv TA TB entry C α)
    {s : B} {ret : VA} {g : σ} (hE : CallEntryW projB Resv entry C s ret g) :
    ∀ n t, RunUntil stepB (CallStopW projB TB s ret) n s t →
      TB t ∨ ∃ m, m ≤ n ∧ RunUntil stepA (CallStopW projA TA (α s) ret) m (α s) (α t) := by
  intro n
  induction n with
  | zero => intro t h; cases h; exact Or.inr ⟨0, Nat.le_refl 0, .zero _⟩
  | succ n ih =>
    intro t h
    obtain ⟨u, hru, hnu, hut⟩ := runUntil_unsnoc h
    have hreach : ReachedBeforeW stepB projB TB s ret u ∨ u = s := by
      by_cases hn : n = 0
      · subst hn; cases hru; exact Or.inr rfl
      · exact Or.inl ⟨n, hru, hnu hn⟩
    -- the inner run up to `α u`, of length at most `n`
    have hu : ∃ m, m ≤ n ∧ RunUntil stepA (CallStopW projA TA (α s) ret) m (α s) (α u) ∧
        (m ≠ 0 → ¬ CallStopW projA TA (α s) ret (α u)) := by
      by_cases hn : n = 0
      · subst hn; cases hru
        exact ⟨0, Nat.le_refl 0, .zero _, fun h => absurd rfl h⟩
      · rcases ih u hru with hTu | ⟨m, hm, hrA⟩
        · exact absurd (Or.inr hTu) (hnu hn)
        · exact ⟨m, hm, hrA, fun _ hst => hnu hn (callStop_of_inner H.hproj H.hterm hst)⟩
    obtain ⟨m, hm, hrA, hnA⟩ := hu
    rcases H.hstep s ret g hE u hreach t hut with hA | heq | hT
    · exact Or.inr ⟨m + 1, Nat.succ_le_succ hm, runUntil_snoc hrA hnA hA⟩
    · exact Or.inr ⟨m, Nat.le_succ_of_le hm, heq ▸ hrA⟩
    · exact Or.inl hT

/-- The inner footprint at the abstraction is inside the outer one. -/
theorem footprint_lift (H : LiftSafe stepA stepB projA projB contA contB KW Resv TA TB entry C α)
    (s : B) (g : σ) (va : VA) (h : FootprintW C KW (projA (α s)) g va) :
    FootprintW C KW (projB s) g va := by
  rcases h with hw | hst | hk
  · exact Or.inl (H.hwrites s g va hw)
  · refine Or.inr (Or.inl ?_)
    unfold InStackBelow at hst ⊢
    rw [sameButMem_sp (H.hproj s)]; exact hst
  · exact Or.inr (Or.inr hk)

/-- `ReturnFactsW` lifts. -/
theorem returnFacts_lift (H : LiftSafe stepA stepB projA projB contA contB KW Resv TA TB entry C α)
    (s t : B) (g : σ) (h : ReturnFactsW projA contA KW C (α s) g (α t)) :
    ReturnFactsW projB contB KW C s g t := by
  obtain ⟨g', hpost, hpres, htp, hfr, hpc⟩ := h
  refine ⟨g', H.hpost s t g g' hpost, preserved_sameButMem (H.hproj s) (H.hproj t) hpres,
    ?_, ?_, ?_⟩
  · rw [sameButMem_tpidr (H.hproj t), sameButMem_tpidr (H.hproj s)]; exact htp
  · intro va hva
    have hA : ¬ FootprintW C KW (projA (α s)) g va := fun h => hva (footprint_lift H s g va h)
    have hk : ¬ KW va := fun h => hva (Or.inr (Or.inr h))
    rw [H.hcont t va hk, H.hcont s va hk]; exact hfr va hA
  · intro va hva
    have hA : ¬ FootprintW C KW (projA (α s)) g va := fun h => hva (footprint_lift H s g va h)
    rw [sameButMem_readable (H.hproj t), sameButMem_readable (H.hproj s),
      sameButMem_exec (H.hproj t), sameButMem_exec (H.hproj s),
      sameButMem_writable (H.hproj t), sameButMem_writable (H.hproj s)]
    exact hpc va hA

/-- **Lift, safety** (N3; S2.4 + S2.5). -/
theorem satisfiesSafe_lift
    (H : LiftSafe stepA stepB projA projB contA contB KW Resv TA TB entry C α)
    (hS : SatisfiesSafeW stepA projA contA KW Resv TA entry C) :
    SatisfiesSafeW stepB projB contB KW Resv TB entry C := by
  intro s ret g hE n t hr
  rcases run_lift H hE n t hr with hT | ⟨m, _, hrA⟩
  · exact Or.inl hT
  · rcases hS (α s) ret g (H.hentry s ret g hE) m (α t) hrA with hT | hnR | hRF
    · exact Or.inl (H.hterm t hT)
    · exact Or.inr (Or.inl fun hR => hnR ((returned_iff H.hproj s t ret).mp hR))
    · exact Or.inr (Or.inr (returnFacts_lift H s t g hRF))

end

end CertiFFI.Card.Rules.Release.Export.CallLift
