/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStep

/-! Recover the exact instruction prefix at each visit of a counted OS path. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Region
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Std.Cycle (RunG)
set_option autoImplicit false

theorem pathPrefix {main n : Nat} {k l : LinuxK} {s u t : State}
    {xs : List RunStep} {ks : List LinuxK} {os : List OSWitness.Standard.V1ProcessFrame.Source}
    (path : PathOf (cycleEdge main) k s xs ks os l u)
    (run : RunG (UserCycle Rat fullInventory) n s t) (bound : xs.length ≤ n) :
    RunG (UserCycle Rat fullInventory) xs.length s u ∧
    RunG (UserCycle Rat fullInventory) (n - xs.length) u t := by
  induction path generalizing n with
  | nil => exact ⟨.zero _, run⟩
  | @cons _ _ _ _ _ p _ _ _ _ pre edge tail ih =>
    cases run with
    | zero => simp at bound
    | @succ m s' v t' first rest =>
      have cy := edge.2.2.2.2.2.1
      rw [pre] at cy
      have post : v = p.post := by injection first.1.symm.trans cy
      subst v
      obtain ⟨front, back⟩ := ih rest (Nat.le_of_succ_le_succ bound)
      exact ⟨.succ first front, by simpa using back⟩

/-- Expose the actual step as well as the prefix, with no additional reachability premise. -/
theorem pathVisit {main n i : Nat} {k : LinuxK} {s t : State} {p : RunStep}
    (run : RunG (UserCycle Rat fullInventory) n s t) (hi : i < n)
    (prior : ∃ ys ls ps, PathOf (cycleEdge main) k s ys ls ps k p.pre ∧ ys.length = i)
    (edge : cycleEdge main k p .user k) :
    RunG (UserCycle Rat fullInventory) i s p.pre ∧ UserCycle Rat fullInventory p.pre p.post ∧
    RunG (UserCycle Rat fullInventory) (n - (i + 1)) p.post t := by
  obtain ⟨ys, _, _, path, len⟩ := prior
  obtain ⟨front, back⟩ := pathPrefix path run (by omega)
  rw [len] at front back
  rw [show n - i = (n - (i + 1)) + 1 by omega] at back
  cases back with
  | succ first rest =>
    have eq := first.1.symm.trans edge.2.2.2.2.2.1
    rename_i u
    have post : u = p.post := by injection eq
    rw [← post]
    exact ⟨front, first, rest⟩

end CertiFFI.Card.Walk.Region
end
