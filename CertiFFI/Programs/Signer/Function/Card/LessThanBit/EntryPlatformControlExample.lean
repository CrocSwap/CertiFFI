/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformControl
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessMStart

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform.ControlExample
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface.Model
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessM
set_option autoImplicit false
set_option maxRecDepth 30000

/-- Vary only the PC to exercise register transfer. This is a model
example of the footprint hypothesis, with no execution claim. -/
def sample (k : Nat) : State :=
  { stS with regs := { stS.regs with _PC := stS.regs._PC + BitVec.ofNat 64 (4 * k) } }

theorem exampleControls :
    (sample 0).regs._PC ≠ (sample 1).regs._PC ∧
    ∀ j ≤ 1, ModelEmulatorOff (seeReset (sample j)) ∧
      Register.__tlb_enabled.get (sample j).regs = false := by
  refine ⟨by decide +kernel, controlsThrough sample 1 emu (by decide +kernel) ?_⟩
  intro k _
  refine ⟨[.field .«__emulator_termination_opcode», .bBool .__tlb_enabled], ?_,
    by simp, by simp⟩
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · rfl
  · exact IsaWitness.Std.UserView.LocAlg.copy_self (.bBool .__tlb_enabled) (sample (k+1)).regs

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform.ControlExample
