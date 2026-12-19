/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ComputeExtractCase
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0State

public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Compute
open IsaWitness.Forms.Impl.Forms
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (regsK)
set_option autoImplicit false
set_option maxRecDepth 20000

/-- EXTR #1 selects Rn[0] for bit 63. Rm[0] is discarded. Swapping the
sources would therefore invert the labels exercised here. -/
theorem extractExample :
    ∃ (L : PublicBits) (x : Extract.Operands) (r t b : ArmFull.Regs),
      Extract.bad x = false ∧ sliceLabel L x 63 ∧ ¬ sliceLabel L x 0 ∧
      L.Agree r t ∧ ¬ L.Agree r b ∧
      (write L false x.Rd (sliceLabel L x)).Agree (extractWrite x r) (extractWrite x t) ∧
      (extractWrite x r).gpr[2] = (extractWrite x t).gpr[2] ∧
      ((extractWrite x r).gpr[2]).getLsbD 63 ≠ ((extractWrite x b).gpr[2]).getLsbD 63 := by
  let L : PublicBits := ⟨fun i j => i = 0 ∧ j = 0, fun _ => False, False, False, False, False⟩
  let x : Extract.Operands := ⟨1, 1, 1, 2, 0, 1⟩
  let r := { regsK with gpr := (regsK.gpr.set 0 0).set 1 0 }
  let t := { regsK with gpr := (regsK.gpr.set 0 0).set 1 1 }
  let b := { regsK with gpr := (regsK.gpr.set 0 1).set 1 0 }
  have same : L.Agree r t := by
    refine ⟨rfl, ?_, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    rintro i j _ ⟨rfl, rfl⟩
    decide +kernel
  refine ⟨L, x, r, t, b, rfl, fun _ => ⟨rfl, rfl⟩, ?_, same, ?_,
    extract_agree same x rfl, by decide +kernel, by decide +kernel⟩
  · intro label
    have bad : (1 : Fin 31) = 0 ∧ (1 : Nat) = 0 := label (by decide +kernel)
    cases bad.2
  · intro h
    exact (by decide +kernel : r.gpr[0].getLsbD 0 ≠ b.gpr[0].getLsbD 0)
      (h.gpr 0 0 (by decide) ⟨rfl, rfl⟩)

/-- Legal boundary at bit 31 of W, zero high half, N mismatch and out-of-range W. -/
theorem extractBoundaries :
    Extract.bad ⟨0, 0, 31, 0, 1, 2⟩ = false ∧
      Extract.result ⟨0, 0, 31, 0, 1, 2⟩
        { regsK with gpr := (regsK.gpr.set 1 1).set 2 0x80000000 } = 3#64 ∧
      Extract.bad ⟨1, 0, 1, 0, 1, 2⟩ = true ∧
      Extract.bad ⟨0, 0, 32, 0, 1, 2⟩ = true := by decide +kernel

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Compute
