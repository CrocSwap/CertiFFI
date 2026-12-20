/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Fetch

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open ProgramWitness OSWitness.Standard OSWitness.Standard.SealHardware
open OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Card.Runtime
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false
set_option maxRecDepth 20000

theorem arch {r : LaunchRecord} (pl : Placement r) : Arch (input tables) r state := by
  have pc : state.regs._PC = addr r Facts.postSealRootOff := by
    rw [addr,pl.base]; rfl
  have hz := reset (bt := .seal) memory
  change IsaWitness.Std.Cycle.seeReset state = state at hz
  refine ⟨pc,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,?_,?_,rfl,?_,chip (bt := .seal) memory,controls (bt := .seal) memory,
    host (bt := .seal) memory,?_,?_,?_,?_,?_,replay memory⟩
  · intro h; exact ArmFull.__InstrEnc.noConfusion h
  · rw [hz]; exact emulator (bt := .seal) memory
  · have er : ∀ m : Memory, (initial .seal m).regs = (initial .seal ∅).regs := fun _ => rfl
    have eq : state.regs = (initial .seal ∅).regs := er memory
    rw [eq]; exact ArchWitness.core (bt := .seal)
  · rw [hz]; exact maintained (bt := .seal) memory dataBacked
  · rw [hz]; exact entryRun (bt := .seal) memory
  · rw [hz]; exact user (bt := .seal) memory
  · rw [hz]; exact cfg (bt := .seal)
  · rw [hz]; exact readDescDisjoint (bt := .seal)

end CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
end
