/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleClosure
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleRun
public import OSWitness.Standard.Statements

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
open CertiFFI.Card.OS.MemLink
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy.MemLink
open IsaWitness.Std (State)
set_option autoImplicit false

variable {P : CycleProj} {x : RealRun} {r lb : VA} {main off : Nat}
  {seq : List RunStep} {ys : List State}

/-- A complete list of own posts can contain duplicates. The user-side
map suffices to transport the frame check in either direction. -/
theorem guard_iff (x : RealRun) (view : (threadStates seq main).map userSide = ys.map userSide) :
    (∀ i s, prevState x main ys i = some s → ¬ Sealed lb off (userSide s)) ↔
    (∀ s, x.start main = some s → FrameSafe lb off (userSide {s with mem := x.init})) ∧
    (∀ (j : Nat) (u : RunStep), seq[j]? = some u → u.n = main → u.env = false →
      FrameSafe lb off (userSide u.post)) := by
  constructor
  · intro guard
    constructor
    · intro s hs
      exact frameSafe_iff.mpr (guard 0 _ (by simp only [prevState,hs,Option.map_some]))
    · intro j u hj hn he
      have post : u.post ∈ threadStates seq main :=
        List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨List.mem_of_getElem? hj,by simp [hn,he]⟩,rfl⟩
      have seen := List.mem_map_of_mem (f := userSide) post
      rw [view] at seen
      obtain ⟨t,ht,eq⟩ := List.mem_map.mp seen
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ht
      rw [← eq]
      exact frameSafe_iff.mpr (guard (i+1) t hi)
  · rintro ⟨init,posts⟩ i s hs
    cases i with
    | zero =>
      simp only [prevState,Option.map_eq_some_iff] at hs
      obtain ⟨t,ht,rfl⟩ := hs
      exact (init _ ht).excludes
    | succ i =>
      change ys[i]? = some s at hs
      have seen := List.mem_map_of_mem (f := userSide) (List.mem_of_getElem? hs)
      rw [← view] at seen
      obtain ⟨t,ht,eq⟩ := List.mem_map.mp seen
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      obtain ⟨mem,own⟩ := List.mem_filter.mp hu
      simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at own
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
      rw [← eq]
      exact (posts _ _ hj own.1 own.2).excludes

/-- Check the launch frame in the initial memory and each own post
through the first marker-free interval. Atomics also need a check.
The interval condition concerns raw cycle positions, not user indices. -/
theorem guardThrough (stop : Nat)
    (init : ∀ s, x.start main = some s →
      FrameSafe lb off (userSide {s with mem := x.init}))
    (frames : ∀ (j : Nat) (u : RunStep), seq[j]? = some u → u.n = main → u.env = false →
      (∀ (m : Nat) (t : RunStep), m ≤ j → seq[m]? = some t → t.kind = .cycle →
        t.pre.regs._PC ≠ r) → FrameSafe lb off (userSide u.post))
    (prior : ∀ (j : Nat) (u : RunStep), j < stop → seq[j]? = some u →
      u.kind = .cycle → u.pre.regs._PC ≠ r)
    (view : ys.map userSide = (threadStates (seq.take stop) main).map userSide) :
    ∀ i s, prevState x main ys i = some s → ¬ Sealed lb off (userSide s) := by
  refine (guard_iff x view.symm).mpr ⟨init,?_⟩
  intro j u hj hn he
  rw [List.getElem?_take] at hj
  split at hj
  · rename_i lt
    exact frames j u hj hn he (fun m t le => prior m t (Nat.lt_of_le_of_lt le lt))
  · cases hj

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
end
