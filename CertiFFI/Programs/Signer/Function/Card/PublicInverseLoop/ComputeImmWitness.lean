/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ComputeImm
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0State

public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Compute
open IsaWitness.Forms.Impl.Forms
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (regsK)
set_option autoImplicit false
set_option maxRecDepth 20000

/-- A scaled immediate wraps the stack pointer. SUBS with the same fields
compares with SP but discards its result. MOVZ overwrites the old high half.
These are register updates, without a stack access or a claim of reachability. -/
theorem immediateExample :
    ∃ (r : ArmFull.Regs) (x : AddSubImm.Fields) (m : MoveWide.Fields),
      x.Rn = 31 ∧ x.Rd = 31 ∧ x.sh = 1 ∧
      r.SP_EL0 = 0xfffffffffffff000#64 ∧
      (AddSubImm.writeResult false false x r).SP_EL0 = 0 ∧
      (AddSubImm.writeResult true true x r).SP_EL0 = r.SP_EL0 ∧
      m.sf = 0 ∧ MoveWide.bad m = false ∧
      (MoveWide.writeResult .MoveWideOp_Z m r).gpr[0] = 0xabcd0000#64 :=
  ⟨{ regsK with SP_EL0 := 0xfffffffffffff000#64, gpr := regsK.gpr.set 0 0xffffffffffffffff#64 },
    ⟨1, 31, 31, 1, 1⟩, ⟨0, 1, 0xabcd, 0⟩, rfl, rfl, rfl, rfl, by decide +kernel,
    rfl, rfl, rfl, by decide +kernel⟩

/-- Dropping the source does not license relabelling a low result bit.
Two initially agreeing inputs give different low bits and identical high halves. -/
theorem hiddenSource :
    ∃ (L : PublicBits) (r t : ArmFull.Regs) (x : AddSubImm.Fields),
      L.Agree r t ∧ (immLabels L false x).gpr 0 32 ∧
      ¬ (immLabels L false x).gpr 0 0 ∧
      (immLabels L false x).Agree (AddSubImm.writeResult false true x r)
        (AddSubImm.writeResult false true x t) ∧
      ((AddSubImm.writeResult false true x r).gpr[0]).getLsbD 0 ≠
        ((AddSubImm.writeResult false true x t).gpr[0]).getLsbD 0 := by
  let L : PublicBits := ⟨fun _ _ => False, fun _ => True, True, True, True, True⟩
  let r := { regsK with gpr := regsK.gpr.set 1 0 }
  let t := { regsK with gpr := regsK.gpr.set 1 1 }
  let x : AddSubImm.Fields := ⟨0, 0, 1, 1, 0⟩
  have h : L.Agree r t :=
    ⟨rfl, fun _ _ _ h => False.elim h, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl⟩
  refine ⟨L, r, t, x, h, Or.inl (Nat.le_refl 32), ?_, addSubImm_agree h false true x, ?_⟩
  · change ¬ (32 ≤ (0 : Nat) ∨ immKnown L x)
    rintro (bad | all)
    · omega
    · exact all 0 (by decide +kernel)
  · decide +kernel

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Compute
