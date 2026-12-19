/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.ModelEmulator
public import IsaWitness.Cycle.Export.ModelTlbControl

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface.Model
open IsaWitness.Cycle.Export
set_option autoImplicit false

/-- B37 and B43. Use the register footprint of each intervening transition.
The caller supplies the actual ordered states, including environment steps.
This model setting says nothing about hardware invalidation. -/
theorem controlsThrough (states : Nat → State) (last : Nat)
    (opcode : Register.__emulator_termination_opcode.get (states 0).regs = none)
    (disabled : Register.__tlb_enabled.get (states 0).regs = false)
    (frame : ∀ k < last, ∃ ls : List Loc, Agree ls (states k).regs (states (k+1)).regs ∧
      Loc.field .«__emulator_termination_opcode» ∈ ls ∧ Loc.bBool .__tlb_enabled ∈ ls) :
    ∀ j ≤ last, ModelEmulatorOff (seeReset (states j)) ∧
      Register.__tlb_enabled.get (states j).regs = false := by
  intro j hj
  induction j with
  | zero => exact ⟨(ModelEmulator.atEntry _).mpr opcode, disabled⟩
  | succ k ih =>
    obtain ⟨off, tlb⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨ls, agree, opLoc, tlbLoc⟩ := frame k hj
    exact ⟨ModelEmulator.of_agree (s := states k) (t := states (k+1)) agree opLoc off,
      ModelTlbControl.of_agree (s := states k) (t := states (k+1)) agree tlbLoc tlb⟩

/-- SEE reset leaves an armed emulator opcode armed. -/
theorem armed (s : State) (op : BitVec 32) :
    ¬ ModelEmulatorOff (seeReset
      { s with regs := Register.__emulator_termination_opcode.set (some op) s.regs }) :=
  fun h => Option.noConfusion ((ModelEmulator.initialized_iff s (some op)).mp h)

theorem enabledTlb (s : State) :
    ¬ ModelTlbDisabled { s with regs := Register.__tlb_enabled.set true s.regs } :=
  fun h => Bool.noConfusion ((ModelTlbControl.initialized_iff s true).mp h)

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform
