/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ComputeShift
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0State

public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Compute
open IsaWitness.Forms.Impl.Forms
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (regsK)
set_option autoImplicit false
set_option maxRecDepth 20000

/-- XZR + ASR #63 uses only the sign bit. Flipping that bit changes
the result, whereas the discarded low bit may differ. -/
theorem signExample :
    ∃ (L : PublicBits) (x : AddSubShift.Fields) (r t b : ArmFull.Regs),
      AddSubShift.bad x = false ∧ shiftKnown L x ∧ L.Agree r t ∧ ¬ L.Agree r b ∧
      r.gpr[0] ≠ t.gpr[0] ∧ AddSubShift.result false false x r =
        AddSubShift.result false false x t ∧
      (AddSubShift.writeResult false false x r).gpr[1] ≠
        (AddSubShift.writeResult false false x b).gpr[1] := by
  let L : PublicBits := ⟨fun i j => i = 0 ∧ j = 63, fun _ => False, False, False, False, False⟩
  let x : AddSubShift.Fields := ⟨1, 2, 0, 63, 31, 1⟩
  let r := { regsK with gpr := regsK.gpr.set 0 0 }
  let t := { regsK with gpr := regsK.gpr.set 0 1 }
  let b := { regsK with gpr := regsK.gpr.set 0 0x8000000000000000#64 }
  have pub : shiftKnown L x := by
    constructor
    · exact fun _ _ h => by cases h
    · intro j hj used
      change j < 64 at hj
      change 63 ≤ j at used
      exact ⟨rfl, by omega⟩
  have h : L.Agree r t := by
    refine ⟨rfl, ?_, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    rintro i j _ ⟨rfl, rfl⟩
    decide +kernel
  refine ⟨L, x, r, t, b, rfl, pub, h, ?_, by decide +kernel,
    shiftedValue h false x rfl pub, by decide +kernel⟩
  intro bad
  exact (by decide +kernel : r.gpr[0].getLsbD 63 ≠ b.gpr[0].getLsbD 63)
    (bad.gpr 0 63 (by decide) ⟨rfl, rfl⟩)

theorem rejectedShift :
    AddSubShift.bad ⟨1, 3, 0, 0, 0, 1⟩ = true ∧
      AddSubShift.bad ⟨0, 0, 0, 32, 0, 1⟩ = true := by decide +kernel

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Compute
