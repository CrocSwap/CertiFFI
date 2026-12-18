/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Forms.Export.InstructionData.Common.Data2

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Forms.Impl
set_option autoImplicit false

/-- The registers after `ret`'s branch-type writes, before the profile calls. -/
def retRegs (r : Regs) : Regs :=
  Register.Branchtypetaken.set .BranchType_RET (Register.BTypeNext.set 0#2 r)

/-- The registers after `ret`, from the start registers `r`. -/
def retFinal (Rn : BitVec 5) (r : Regs) : Regs :=
  { retRegs r with
    _PC := IsaWitness.Forms.Impl.Forms.Branch.normalizedAddress (retRegs r)
      (IsaWitness.Forms.Impl.Forms.Branch.Compare.gprValue Rn.toNat r),
    __BranchTaken := true }

end CertiFFI.Card.Rules.Release.Export.SvebM1b
