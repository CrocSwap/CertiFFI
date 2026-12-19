/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Grades.Interface.CT1

/-! Register-source checks for ORR and its MOV alias. -/
public section
namespace CertiFFI.Grades.Witnesses
open IsaWitness.Std

theorem mov_zero_sources :
    insnOperandLocsV3 0xaa1f03e1#32 = [] := by decide

/-- ORR X8, X3, X5, LSL #41 reads both registers and no accumulator or flags. -/
theorem orr_shift_sources :
    insnOperandLocsV3 0xaa05a468#32 = [.gpr ⟨3, by decide⟩, .gpr ⟨5, by decide⟩] := by decide

theorem orr_word_sources :
    insnOperandLocsV3 0x2a071be2#32 = [.gpr ⟨7, by decide⟩] := by decide

theorem orr_preserves_other_decoding :
    insnOperandLocsV3 0xaa25a468#32 = insnOperandLocsV2 0xaa25a468#32 ∧
    insnOperandLocsV3 0x2a05a468#32 = insnOperandLocsV2 0x2a05a468#32 ∧
    insnOperandLocsV2 0xaa1f03e1#32 = [.gpr ⟨0, by decide⟩, .nzcv] := by decide

end CertiFFI.Grades.Witnesses
