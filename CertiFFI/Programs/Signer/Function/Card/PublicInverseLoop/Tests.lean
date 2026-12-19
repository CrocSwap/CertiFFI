/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Labels
public import CertiFFI.Card.Rules.Release.Export.KitBranchStep

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.LoopBranch
open IsaWitness.Forms.Impl.Forms IsaWitness.Forms.Impl.Forms.Branch
set_option autoImplicit false
variable {L : PublicBits} {r s : ArmFull.Regs}

/-- EQ and NE read Z, LT reads N and V. Other conditions are outside this policy. -/
def Flags (L : PublicBits) (cond : BitVec 4) : Prop :=
  ((cond = 0 ∨ cond = 1) ∧ L.z) ∨ (cond = 11 ∧ L.n ∧ L.v)

theorem condition (h : L.Agree r s) {cond : BitVec 4} (pub : Flags L cond) :
    Conditional.holds cond r.PSTATE = Conditional.holds cond s.PSTATE := by
  rcases pub with ⟨(rfl | rfl), z⟩ | ⟨rfl, n, v⟩
  · change (r.PSTATE.Z == 1#1) = (s.PSTATE.Z == 1#1)
    rw [h.z z]
  · change (!(r.PSTATE.Z == 1#1)) = (!(s.PSTATE.Z == 1#1))
    rw [h.z z]
  · change (!(r.PSTATE.N == r.PSTATE.V)) = (!(s.PSTATE.N == s.PSTATE.V))
    rw [h.n n, h.v v]

/-- Register 31 denotes zero in both branch families. -/
def PublicAt (L : PublicBits) (rt : BitVec 5) (j : Nat) : Prop :=
  ∀ hn : rt.toNat < 31, L.gpr ⟨rt.toNat, hn⟩ j

theorem operand_bit (h : L.Agree r s) {sf : BitVec 1} {rt : BitVec 5} {j : Nat}
    (hj : j < Compare.size sf) (pub : PublicAt L rt j) :
    (Compare.operand sf rt.toNat r).getLsbD j = (Compare.operand sf rt.toNat s).getLsbD j := by
  have hw : ∀ f, Compare.size f ≤ 64 := by decide
  have hj' := Nat.lt_of_lt_of_le hj (hw sf)
  simp only [Compare.operand, BitVec.getLsbD_setWidth, Compare.gprValue]
  split
  · rename_i hn
    have a := h.gpr _ j hj' (pub hn)
    simp only [Fin.getElem_fin] at a
    rw [a]
  · rfl

theorem operand (h : L.Agree r s) {sf : BitVec 1} {rt : BitVec 5}
    (pub : ∀ j < Compare.size sf, PublicAt L rt j) :
    Compare.operand sf rt.toNat r = Compare.operand sf rt.toNat s :=
  BitVec.eq_of_getLsbD_eq fun j hj => operand_bit h hj (pub j hj)

theorem test (h : L.Agree r s) (value b5 : BitVec 1) (b40 rt : BitVec 5)
    (pub : PublicAt L rt (BitTest.position b5 b40)) :
    BitTest.bitMatches value b5 b40 (Compare.operand b5 rt.toNat r) =
    BitTest.bitMatches value b5 b40 (Compare.operand b5 rt.toNat s) := by
  have bound : ∀ a b, BitTest.position a b < Compare.size a := by decide
  have a := operand_bit h (bound b5 b40) pub
  have read (x : BitVec (Compare.size b5)) : Sail.BitVec.access x (BitTest.position b5 b40) =
      BitVec.ofBool (x.getLsbD (BitTest.position b5 b40)) := by
    unfold Sail.BitVec.access
    rw [getElem!_pos x _ (bound b5 b40)]
    rfl
  unfold BitTest.bitMatches
  rw [read, read, a]

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.LoopBranch
