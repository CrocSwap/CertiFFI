/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.BranchAgreement
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.LabelsWitness

public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.LoopBranch
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl.Forms IsaWitness.Forms.Impl.Forms.Branch
set_option autoImplicit false

/-- Agreement on bit zero suffices for a test branch but cannot justify the
word zero test. Changing bit zero or Z reverses the corresponding decision. -/
theorem decisions_input :
    ∃ (L : PublicBits) (r s b f : Regs), L.Agree r s ∧
      PublicAt L 0 (BitTest.position 0 0) ∧ Flags L 0 ∧
      BitTest.bitMatches 1 0 0 (Compare.operand 0 0 r) =
        BitTest.bitMatches 1 0 0 (Compare.operand 0 0 s) ∧
      IsZero (Compare.operand 0 0 r) ≠ IsZero (Compare.operand 0 0 s) ∧
      BitTest.bitMatches 1 0 0 (Compare.operand 0 0 r) ≠
        BitTest.bitMatches 1 0 0 (Compare.operand 0 0 b) ∧
      Conditional.holds 0 r.PSTATE ≠ Conditional.holds 0 f.PSTATE := by
  obtain ⟨L, r, s, b, f, bit, z, h, _, _, _, hr, hs, hb, hf⟩ := labels_input
  have p : PublicAt L 0 (BitTest.position 0 0) := fun _ => bit
  refine ⟨L, r, s, b, f, h, p, Or.inl ⟨Or.inl rfl, z⟩, test h 1 0 0 0 p, ?_, ?_, ?_⟩
  · simp only [Compare.operand, Compare.gprValue, show 0 < 31 by decide, ↓reduceDIte, hr, hs]
    decide
  · simp only [Compare.operand, Compare.gprValue, show 0 < 31 by decide, ↓reduceDIte, hr, hb]
    decide
  · have flip : ∀ x y : BitVec 1, x ≠ y → (x == 1#1) ≠ (y == 1#1) := by decide
    exact flip _ _ hf

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.LoopBranch
