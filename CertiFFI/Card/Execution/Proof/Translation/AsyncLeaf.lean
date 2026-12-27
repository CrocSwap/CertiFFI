/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Proof.Translation.AsyncVisible
public import IsaWitness.Release.Export.Proof.Entry.ResetRunFacts
public import IsaWitness.ModelIface.Step.Interface.S3Undef

open IsaWitness.Release.Export.Proof.Translation (walkFrom_congr)
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Leak
open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Translation
namespace CertiFFI.Card.Execution.Proof.Translation
set_option autoImplicit false


theorem async_leaf {s t : State} {x : BitVec 64} (h : ReadableLeaf s x)
    (cfg : cfgAt t x = cfgAt s x)
    (kept : ∀ c, cfgAt s x = some c →
      ∀ d ∈ (c.walkFrom (memOf s) x 4 c.startLevel c.tableBase0 {}).1,
        ∀ i < 8, t.mem.get? (d + i) = s.mem.get? (d + i)) : ReadableLeaf t x := by
  intro c hc
  rw [cfg] at hc
  have same := walkFrom_congr c x 4 c.startLevel c.tableBase0 {} (memOf s) (memOf t) (by
    intro d hd i hi
    have e := kept c hc d hd i hi
    simp only [Std.ExtHashMap.get?_eq_getElem?] at e
    simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, e])
  rw [same]
  exact h c hc

open IsaWitness.Cycle.Proof.User.Entry
variable [u : IsaWitness.ModelIface.Step.S3Undef.Facts]

theorem reset_code_leaves {s : State} (align : s.regs._PC.toNat % 4 = 0)
    (leaf : ∀ i : Fin 4, ReadableLeaf s (s.regs._PC + BitVec.ofNat 64 i.val)) :
    (resetSeeState s).regs._PC.toNat % 4 = 0 ∧
    ∀ i : Fin 4, ReadableLeaf (resetSeeState s)
      ((resetSeeState s).regs._PC + BitVec.ofNat 64 i.val) := by
  rw [resetSeeState_pc]
  exact ⟨align, fun i => async_leaf (leaf i) (u.see_cfgAt s seeResetValue _)
    (fun _ _ _ _ _ _ => rfl)⟩

theorem reset_address (s : State) :
    (DescDisjoint s → DescDisjoint (resetSeeState s)) ∧
    ∀ P, El0PAInjOn s P → El0PAInjOn (resetSeeState s) P := by
  have cfg : ∀ q, cfgAt (resetSeeState s) q = cfgAt s q := u.see_cfgAt s seeResetValue
  exact ⟨descDisjoint_of_cfg cfg rfl, fun _ => el0PAInjOn_of_cfg cfg rfl⟩

end CertiFFI.Card.Execution.Proof.Translation
