/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.MemLink.Interface
/-!
# The seal position of a recorded run (D2311 phase 1, B4)

`sealPos P r x` is the FIRST recorded EL0 cycle index of run `x` (in the deployment's cycle
projection `P`) whose start PC is `r`, the `v1_seal` return address (`CardImage.sealRet`). It is
a FUNCTION of the run and the projection, never chosen by a view (reviewer-2): the suffix body
(`TrustBodyRun`), `SealedAfterSeal` and the pre-seal view all cite this one index. `none` means
the run never reaches the seal return.

`sealPos_spec` and `sealPos_unique` are the phase-1 exit statements. `sealPos_eq_some_iff` and
`sealPos_eq_none_iff` characterise it exactly. `sealPos_witness` is the D2049 non-vacuity witness:
a two-cycle projection with the seal return at cycle 1 (and NOT at cycle 0) has `sealPos = some 1`.
-/
@[expose] public noncomputable section
namespace CertiFFI.Generic.Card.LessThanBit
open OSWitness.Deploy.MemLink OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

/-- Recorded cycle `n` of run `x` starts at PC `r`. -/
def SealHit (P : CycleProj) (r : BitVec 64) (x : RealRun) (n : Nat) : Prop :=
  ∃ c, P.obs x n = some c ∧ c.pre.regs._PC = r

/-- A satisfiable predicate on `Nat` has a least witness. -/
theorem exists_least {p : Nat → Prop} (h : ∃ n, p n) : ∃ n, p n ∧ ∀ m < n, ¬ p m := by
  classical
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hex : ∃ m, m < n ∧ p m
    · obtain ⟨m, hm, hpm⟩ := hex
      exact ih m hm hpm
    · exact ⟨n, hn, fun m hm hpm => hex ⟨m, hm, hpm⟩⟩

/-- Least witnesses are unique. -/
theorem least_unique {p : Nat → Prop} {a b : Nat} (ha : p a ∧ ∀ m < a, ¬ p m)
    (hb : p b ∧ ∀ m < b, ¬ p m) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact absurd ha.1 (hb.2 a h)
  · exact h
  · exact absurd hb.1 (ha.2 b h)

open Classical in
/-- **The seal position**: the least recorded cycle index whose start PC is `r`, if any. -/
def sealPos (P : CycleProj) (r : BitVec 64) (x : RealRun) : Option Nat :=
  if h : ∃ n, SealHit P r x n then some (Classical.choose (exists_least h)) else none

theorem sealPos_eq_some_iff {P : CycleProj} {r : BitVec 64} {x : RealRun} {n : Nat} :
    sealPos P r x = some n ↔ SealHit P r x n ∧ ∀ m < n, ¬ SealHit P r x m := by
  classical
  unfold sealPos
  constructor
  · intro h
    split at h
    · rename_i hx
      obtain rfl := Option.some.inj h
      exact Classical.choose_spec (exists_least hx)
    · cases h
  · rintro ⟨hn, hmin⟩
    split
    · rename_i hx
      exact congrArg some (least_unique (Classical.choose_spec (exists_least hx)) ⟨hn, hmin⟩)
    · rename_i hx
      exact absurd ⟨n, hn⟩ hx

theorem sealPos_eq_none_iff {P : CycleProj} {r : BitVec 64} {x : RealRun} :
    sealPos P r x = none ↔ ∀ n, ¬ SealHit P r x n := by
  classical
  unfold sealPos
  constructor
  · intro h n hn
    split at h
    · cases h
    · rename_i hx
      exact hx ⟨n, hn⟩
  · intro h
    split
    · rename_i hx
      obtain ⟨n, hn⟩ := hx
      exact absurd hn (h n)
    · rfl

/-- **Phase-1 exit (B4)**: the seal position's cycle starts at `r`, and no earlier one does. -/
theorem sealPos_spec {P : CycleProj} {r : BitVec 64} {x : RealRun} {n : Nat}
    (h : sealPos P r x = some n) :
    (∃ c, P.obs x n = some c ∧ c.pre.regs._PC = r) ∧
    ∀ m < n, ∀ c, P.obs x m = some c → c.pre.regs._PC ≠ r := by
  obtain ⟨hn, hmin⟩ := sealPos_eq_some_iff.1 h
  exact ⟨hn, fun m hm c hc hpc => hmin m hm ⟨c, hc, hpc⟩⟩

/-- **Phase-1 exit (B4)**: the seal position is unique. -/
theorem sealPos_unique {P : CycleProj} {r : BitVec 64} {x : RealRun} {n m : Nat}
    (h1 : sealPos P r x = some n) (h2 : sealPos P r x = some m) : n = m :=
  Option.some.inj (h1.symm.trans h2)

/-- Any recorded cycle at `r` bounds the seal position from above. -/
theorem sealPos_le {P : CycleProj} {r : BitVec 64} {x : RealRun} {m : Nat}
    (hm : SealHit P r x m) : ∃ n, sealPos P r x = some n ∧ n ≤ m := by
  obtain ⟨n, hn, hmin⟩ := exists_least ⟨m, hm⟩
  refine ⟨n, sealPos_eq_some_iff.2 ⟨hn, hmin⟩, ?_⟩
  exact Nat.le_of_not_lt (fun hlt => hmin m hlt hm)

namespace SealPosWitness
open IsaWitness.Std.MemModel.Bridge

/-- An empty bridge trace (no events). -/
def emptyTrace : HwTrace :=
  { log := [], mem := ∅, obs := fun _ => 0, singleThreaded := True }

/-- A state whose PC is `pc`. -/
def stPC (pc : BitVec 64) : State :=
  { (default : State) with regs := { (default : State).regs with _PC := pc } }

/-- A cycle record starting at PC `pc`. -/
def obsAt (pc : BitVec 64) : CycleObs := ⟨emptyTrace, stPC pc, stPC pc⟩

/-- Two recorded cycles: cycle 0 at PC 0, cycle 1 at PC 4, nothing after. -/
def P2 : CycleProj :=
  { obs := fun _ n => if n = 0 then some (obsAt 0#64) else if n = 1 then some (obsAt 4#64) else none }

/-- **D2049 non-vacuity witness** for `sealPos_spec`/`sealPos_unique`: with the seal return at
PC 4, the seal position of every run under `P2` is exactly cycle 1 (cycle 0 starts elsewhere). -/
theorem sealPos_witness (x : RealRun) : sealPos P2 4#64 x = some 1 := by
  refine sealPos_eq_some_iff.2 ⟨⟨obsAt 4#64, rfl, rfl⟩, ?_⟩
  intro m hm ⟨c, hc, hpc⟩
  have hm0 : m = 0 := by omega
  subst hm0
  simp only [P2] at hc
  split at hc
  · obtain rfl := Option.some.inj hc
    change (0#64 : BitVec 64) = 4#64 at hpc
    exact absurd hpc (by decide)
  · rename_i h0; exact absurd trivial h0

/-- A projection that never reaches the seal return has `sealPos = none`. -/
theorem sealPos_witness_none (x : RealRun) : sealPos P2 8#64 x = none := by
  refine sealPos_eq_none_iff.2 ?_
  intro n ⟨c, hc, hpc⟩
  simp only [P2] at hc
  split at hc
  · obtain rfl := Option.some.inj hc
    change (0#64 : BitVec 64) = 8#64 at hpc
    exact absurd hpc (by decide)
  · split at hc
    · obtain rfl := Option.some.inj hc
      change (4#64 : BitVec 64) = 8#64 at hpc
      exact absurd hpc (by decide)
    · cases hc

end SealPosWitness
end CertiFFI.Generic.Card.LessThanBit
