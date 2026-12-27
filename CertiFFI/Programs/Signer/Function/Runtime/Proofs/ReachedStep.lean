/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1Join
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.T3Never

/-! D2504. A single successful user instruction at launch. -/
open OSWitness.Standard.V1Join (NoBlockAt NoStopAt)
public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.Reached
open CertiFFI.Card.Interrupt.Entry (CardReturned)
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std (State)
open OSWitness.Standard.V1Join
open T3 (runN)
variable {O : OSContract} {D : DeploymentConstraints O} {main : Nat}
    {tidOf : Nat → O.Tid} {k : O.K} {s t : State}

theorem prev_zero (s t : State) (out : List (BitVec 8) × List (BitVec 8)) (main : Nat) :
    prevState (runN main s [t] out) main [t] 0 = some s := by
  simp [prevState, runN]

theorem stepIndex {i : Nat} {p q : State} {a b : O.K} {out : List (BitVec 8) × List (BitVec 8)}
    (hs : prevState (runN main s [t] out) main [t] i = some p)
    (ht : [t][i]? = some q) (ha : [k,k][i]? = some a) (hb : [k,k][i+1]? = some b) :
    i = 0 ∧ p = s ∧ q = t ∧ a = k ∧ b = k := by
  cases i with
  | succ i => simp at ht
  | zero =>
    rw [prev_zero] at hs
    exact ⟨rfl, (Option.some.inj hs).symm, (Option.some.inj ht).symm,
      (Option.some.inj ha).symm, (Option.some.inj hb).symm⟩

theorem cycleW {P : O.K → State → O.K → State → Prop}
    (h : SailCycleV42 Rat s t) (hs : s.regs.PSTATE.EL = 0#2)
    (ht : t.regs.PSTATE.EL = 0#2) (hp : P k s k s) :
    OwnStepW O P Rat D (tidOf main) k s k t :=
  ⟨k, s, .done ⟨rfl, rfl⟩, hp, .inl ⟨h, hs, ht, rfl⟩⟩

theorem seq1 (h0 : O.launch.init s k (tidOf main))
    (h : SailCycleV42 Rat s t) (hs : s.regs.PSTATE.EL = 0#2) (ht : t.regs.PSTATE.EL = 0#2) :
    CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data O Rat D tidOf main
      (runN main s [t] (O.Output k)) k [t] [k,k] := by
  refine ⟨⟨s, by simp [runN], h0⟩, by simp [runN], rfl, rfl, ?_, ?_⟩
  · intro i p q a b hp hq ha hb
    obtain ⟨rfl, h₁, h₂, h₃, h₄⟩ := stepIndex (O := O) hp hq ha hb
    subst p q a b
    exact ⟨k, s, .done ⟨rfl, rfl⟩, .inl ⟨h, hs, ht, rfl⟩⟩
  · exact ⟨k, t, k, t, rfl, rfl, .done ⟨rfl, rfl⟩, rfl⟩

theorem noBlock {out : List (BitVec 8) × List (BitVec 8)} (ht : t.regs.PSTATE.EL = 0#2) :
    NoBlockAt O Rat D (tidOf main) (runN main s [t] out) main [t] [k,k] 0 := by
  rintro _ q _ _ _ hq _ _ ⟨_, _, u, _, hEntry, _, heq⟩
  have e : t = q := Option.some.inj hq
  exact hEntry.2.2 (by rw [← heq, ← e]; exact ht)

variable {out : List (BitVec 8) × List (BitVec 8)} {ret : BitVec 64}

theorem boundary {i : Nat} {p : State}
    (hp : prevState (runN main s [t] out) main [t] i = some p) :
    (i = 0 ∧ p = s) ∨ (i = 1 ∧ p = t) := by
  match i with
  | 0 =>
    rw [prev_zero] at hp
    exact .inl ⟨rfl, (Option.some.inj hp).symm⟩
  | 1 => exact .inr ⟨rfl, (Option.some.inj hp).symm⟩
  | n + 2 => simp [prevState] at hp

theorem window (hne : s.regs._PC ≠ ret) :
    InWindow (runN main s [t] out) main [t] 0 ret 1 := by
  refine ⟨Nat.zero_le _, ?_⟩
  intro j p _ hj hp hret
  have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
  subst j
  rw [prev_zero] at hp
  exact hne ((Option.some.inj hp) ▸ hret.2)

theorem noStop (hne : s.regs._PC ≠ ret) :
    NoStopAt (O := O) (fun _ p => CardReturned ret p)
      (runN main s [t] out) main [t] [k,k] 0 := by
  intro p _ hp _ hret
  rw [prev_zero] at hp
  exact hne ((Option.some.inj hp) ▸ hret.2)

end CertiFFI.Programs.Signer.Runtime.Reached
