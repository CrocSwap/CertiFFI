/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Grades.Interface.Config

@[expose] public noncomputable section
namespace CertiFFI.Grades.Witnesses
set_option autoImplicit false

def dummyMemCfg : IsaWitness.Std.MemModel.ChipMemConfig :=
  { variant := IsaWitness.Std.MemModel.Variant.el0Default
  , admissible := ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
      fun h => Bool.noConfusion h, rfl, rfl⟩ }

def sampleGradeCfg : GradeConfig :=
  { dit := true, sb := true, ssbs := true, csv2 := true, csv3 := true,
    bti := true, pac := true, memConfig := dummyMemCfg }

end CertiFFI.Grades.Witnesses
