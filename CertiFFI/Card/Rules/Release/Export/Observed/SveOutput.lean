/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Observed.SveOutput
public import IsaWitness.Release.Export.Observed.SveRun
public import CertiFFI.Card.Rules.Release.Export.Observed.SveRows
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Release.Observed.Sve
open IsaWitness.Release.Observed.Sve
set_option autoImplicit false
public section
variable {real : Type} [SailReal real] {s t : State} {w : BitVec 32}

/-- The sampled LD1B bank, arbitrary destination low slices, and a rejected FFR change. -/
theorem fixture :
    ∃ a, report 0xa400a000 a a 0xffff 0xffff 0xffff 0xffff ∧
      a 0 = 0x11111111111111111111111111111111 ∧ a 1 = 0x22222222222222222222222222222222 ∧
      a 2 = 0x33333333333333333333333333333333 ∧ a 3 = 0x44444444444444444444444444444444 ∧
      (∀ val : BitVec 128, ∃ b, report 0xa400a000 a b 0xffff 0xffff 0xffff 0xffff ∧
        (b 0).extractLsb' 0 128 = val) ∧
      ¬ report 0xa400a000 a a 0xffff 0xffff 0xffff 0 := by
  let a := fun j : Fin 32 => if j = 0 then 0x11111111111111111111111111111111#2048
    else if j = 1 then 0x22222222222222222222222222222222
    else if j = 2 then 0x33333333333333333333333333333333
    else 0x44444444444444444444444444444444
  refine ⟨a,⟨observed _ _,rfl,rfl⟩,rfl,rfl,rfl,rfl,?_,fun h =>
    (show (0#16) ≠ 0xffff by decide) h.2.2⟩
  intro val
  have h := arbitrary 0 a val
  exact ⟨_,⟨h.1,rfl,rfl⟩,h.2⟩

end
end CertiFFI.Card.Rules.Release.Observed.Sve
