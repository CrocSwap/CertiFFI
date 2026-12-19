/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.ModelIface.Core.Interface.Model

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
set_option autoImplicit false

/-- The register component of a caller policy at one instruction.
Only bits 0 through 63 are queried. Memory, control state and observations
are separate obligations. -/
structure PublicBits where
  gpr : Fin 31 → Nat → Prop
  sp : Nat → Prop
  n : Prop
  z : Prop
  c : Prop
  v : Prop

/-- Equality on the specified bits at a common program counter. -/
structure PublicBits.Agree (L : PublicBits) (r r' : ArmFull.Regs) : Prop where
  pc : r._PC = r'._PC
  gpr : ∀ i j, j < 64 → L.gpr i j → r.gpr[i].getLsbD j = r'.gpr[i].getLsbD j
  sp : ∀ j, j < 64 → L.sp j → r.SP_EL0.getLsbD j = r'.SP_EL0.getLsbD j
  n : L.n → r.PSTATE.N = r'.PSTATE.N
  z : L.z → r.PSTATE.Z = r'.PSTATE.Z
  c : L.c → r.PSTATE.C = r'.PSTATE.C
  v : L.v → r.PSTATE.V = r'.PSTATE.V

namespace PublicBits.Agree
variable {L : PublicBits} {r r' : ArmFull.Regs}

theorem refl (L : PublicBits) (r : ArmFull.Regs) : L.Agree r r :=
  ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl⟩

theorem gpr_eq (h : L.Agree r r') (i : Fin 31) (pub : ∀ j < 64, L.gpr i j) :
    r.gpr[i] = r'.gpr[i] :=
  BitVec.eq_of_getLsbD_eq fun j hj => h.gpr i j hj (pub j hj)

theorem sp_eq (h : L.Agree r r') (pub : ∀ j < 64, L.sp j) : r.SP_EL0 = r'.SP_EL0 :=
  BitVec.eq_of_getLsbD_eq fun j hj => h.sp j hj (pub j hj)

theorem gpr_low (h : L.Agree r r') (i : Fin 31) {width : Nat} (w : width ≤ 64)
    (pub : ∀ j < width, L.gpr i j) :
    r.gpr[i].extractLsb' 0 width = r'.gpr[i].extractLsb' 0 width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, h.gpr i j (by omega) (pub j hj)]

end PublicBits.Agree
end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
