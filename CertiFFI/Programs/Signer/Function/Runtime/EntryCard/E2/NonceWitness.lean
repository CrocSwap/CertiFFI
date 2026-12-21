/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.E2.Defs
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Evidence.Join
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Route.Finish

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.E2
open Seal Seal.ProgramWitness Seal.ArchWitness Seal.Evidence Seal.Evidence.Join
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path.Places
open IsaWitness.Std (State)
set_option autoImplicit false
set_option maxRecDepth 20000

/-- Seven instructions of the generated route reach the signer's first word
with the saved fifth argument in X4. The negative control changes only X4. -/
theorem nonceEntryWitness :
    Seal.X (setup tables) (input tables) record kernel state ∧
    ∃ xs t, Steps state xs t ∧ xs.length = 7 ∧ t.regs._PC = p7.pc ∧
      Visit (layout p585.pc) state p7 virtualByte t ∧
      t.regs.gpr[4] = state.regs.gpr[22] ∧ NonceNull t ∧
      ¬ NonceNull { t with regs := { t.regs with gpr := t.regs.gpr.setIfInBounds 4 1 } } := by
  have run : Segment (layout p585.pc) state p0 p7 virtualByte virtualByte 7 :=
    (((step0 edge0).append (step1 edge1)).append ((step2 edge2).append (step3 edge3))).append
      (((step4 edge4).append (step5 edge5)).append (step6 edge6))
  obtain ⟨xs, t, steps, len, _, v⟩ := run state firstVisit
  have move : t.regs.gpr[4] = state.regs.gpr[22] := by
    rw [v.gpr, savedNonceNull joint]
    rfl
  refine ⟨joint, xs, t, steps, len, v.track.ready.atPC, v, move, nonceNull_of_saved joint move, ?_⟩
  simp [NonceNull, Vector.setIfInBounds]

end CertiFFI.Programs.Signer.Runtime.EntryCard.E2
end
