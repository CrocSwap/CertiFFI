/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.MemLink.Proof
/-!
# The seal position: what the spine lacks (D2311 phase 1, B4)

The seal position is the SPINE's `OSWitness.Deploy.MemLink.sealPos` (Interface.lean, Doug D2334
edit 1), with `FirstAt` over `CycleObs.pc` (the cycle's START PC); its exit statements are the
spine's `sealPos_spec : SealPosSpec` and `sealPos_unique : SealPosUnique` (MemLink/Proof.lean).
This file adds only what the spine does not state, all over the spine constant (burn-3 MED-1):
`sealPos_eq_some_iff`, `sealPos_eq_none_iff` and `sealPos_le`; and the D2049/D2023 non-vacuity
witness `SealPosWitness.sealPos_witness`, which also witnesses the spine's `SealPosSpec`/
`SealPosUnique` (OSW has none).
-/
@[expose] public noncomputable section
namespace CertiFFI.Generic.Card.LessThanBit
open OSWitness.Deploy.MemLink OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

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

/-- `FirstAt` has at most one index. -/
theorem firstAt_unique {P : CycleProj} {r : VA} {x : RealRun} {a b : Nat}
    (ha : FirstAt P r x a) (hb : FirstAt P r x b) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · obtain ⟨c, hc, hpc⟩ := ha.1
    exact absurd hpc (hb.2 a h c hc)
  · exact h
  · obtain ⟨c, hc, hpc⟩ := hb.1
    exact absurd hpc (ha.2 b h c hc)

/-- Some recorded cycle starts at `r` iff a first one does. -/
theorem exists_firstAt {P : CycleProj} {r : VA} {x : RealRun} {m : Nat}
    (hm : ∃ c, P.obs x m = some c ∧ c.pc = r) : ∃ n, FirstAt P r x n ∧ n ≤ m := by
  obtain ⟨n, hn, hmin⟩ := exists_least (p := fun n => ∃ c, P.obs x n = some c ∧ c.pc = r) ⟨m, hm⟩
  refine ⟨n, ⟨hn, fun k hk c hc hpc => hmin k hk ⟨c, hc, hpc⟩⟩, ?_⟩
  exact Nat.le_of_not_lt (fun hlt => hmin m hlt hm)

/-- The spine's `sealPos` is exactly the `FirstAt` index. -/
theorem sealPos_eq_some_iff {P : CycleProj} {r : VA} {x : RealRun} {n : Nat} :
    sealPos P r x = some n ↔ FirstAt P r x n := by
  constructor
  · exact sealPos_spec P r x n
  · intro hn
    unfold sealPos
    split
    · rename_i hx
      exact congrArg some (firstAt_unique (Classical.choose_spec hx) hn)
    · rename_i hx
      exact absurd ⟨n, hn⟩ hx

/-- The spine's `sealPos` is `none` iff no recorded cycle starts at `r`. -/
theorem sealPos_eq_none_iff {P : CycleProj} {r : VA} {x : RealRun} :
    sealPos P r x = none ↔ ∀ n c, P.obs x n = some c → c.pc ≠ r := by
  constructor
  · intro h n c hc hpc
    obtain ⟨k, hk, -⟩ := exists_firstAt ⟨c, hc, hpc⟩
    rw [sealPos_eq_some_iff.2 hk] at h
    cases h
  · intro h
    unfold sealPos
    split
    · rename_i hx
      obtain ⟨n, ⟨c, hc, hpc⟩, -⟩ := hx
      exact absurd hpc (h n c hc)
    · rfl

/-- Any recorded cycle at `r` bounds the seal position from above. -/
theorem sealPos_le {P : CycleProj} {r : VA} {x : RealRun} {m : Nat}
    (hm : ∃ c, P.obs x m = some c ∧ c.pc = r) : ∃ n, sealPos P r x = some n ∧ n ≤ m := by
  obtain ⟨n, hn, hle⟩ := exists_firstAt hm
  exact ⟨n, sealPos_eq_some_iff.2 hn, hle⟩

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

/-- **D2049/D2023 non-vacuity witness** for the spine's `SealPosSpec`/`SealPosUnique` and for this
file's lemmas: with the seal return at PC 4, the (spine) seal position of every run under `P2` is
exactly cycle 1; cycle 0 exists and starts elsewhere, so the "first" part is exercised. -/
theorem sealPos_witness (x : RealRun) : sealPos P2 4#64 x = some 1 := by
  refine sealPos_eq_some_iff.2 ⟨⟨obsAt 4#64, rfl, rfl⟩, ?_⟩
  intro m hm c hc hpc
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
  intro n c hc hpc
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
