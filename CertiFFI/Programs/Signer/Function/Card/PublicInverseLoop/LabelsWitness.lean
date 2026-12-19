/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Labels
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0State

public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (regsK)
set_option autoImplicit false

private def tested : PublicBits :=
  ⟨fun i j => i = 0 ∧ j = 0, fun _ => True, False, True, False, False⟩

private def input (r : ArmFull.Regs) (x : BitVec 64) : ArmFull.Regs :=
  { r with gpr := r.gpr.set 0 x }

/-- Exercise a partial policy on different register values. A change to
bit one is permitted while changing the tested bit or Z is rejected. -/
theorem labels_input :
    ∃ (L : PublicBits) (r s b f : ArmFull.Regs), L.gpr 0 0 ∧ L.z ∧
      L.Agree r s ∧ r.gpr[0] ≠ s.gpr[0] ∧ ¬ L.Agree r b ∧ ¬ L.Agree r f ∧
      r.gpr[0] = 0 ∧ s.gpr[0] = 2 ∧ b.gpr[0] = 1 ∧ r.PSTATE.Z ≠ f.PSTATE.Z := by
  let r := input regsK 0
  let s := input regsK 2
  let b := input regsK 1
  let f := { r with PSTATE := { r.PSTATE with Z := ~~~r.PSTATE.Z } }
  refine ⟨tested, r, s, b, f, ⟨rfl, rfl⟩, trivial, ?_, ?_, ?_, ?_,
    rfl, rfl, rfl, ?_⟩
  · refine ⟨rfl, ?_, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    rintro i j _ ⟨rfl, rfl⟩
    simp only [r, s, input, Fin.getElem_fin]
    decide
  · simp only [r, s, input, Vector.getElem_set_self]
    decide
  · intro h
    have eq := h.gpr 0 0 (by decide) ⟨rfl, rfl⟩
    simp only [r, b, input, Fin.getElem_fin] at eq
    exact (by decide : (0#64).getLsbD 0 ≠ (1#64).getLsbD 0) eq
  · intro h
    have ne : ∀ z : BitVec 1, z ≠ ~~~z := by decide
    exact ne _ (h.z trivial)
  · exact (by decide : ∀ z : BitVec 1, z ≠ ~~~z) _

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
