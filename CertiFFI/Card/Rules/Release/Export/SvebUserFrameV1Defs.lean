/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import CertiFFI.Card.Rules.Release.Export.SvebUserFrameDefs
public import IsaWitness.Forms.Export.Inventory

@[expose] public section
open IsaWitness.ModelIface.Model

set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b

/-- `B` keeps `A`'s `FPCR`, `PSTATE.DIT`, `PSTATE.SSBS`, `TPIDR_EL0` and `TPIDRRO_EL0`. -/
def ExtraKept (A B : Regs) : Prop :=
  B.FPCR = A.FPCR ∧ B.PSTATE.DIT = A.PSTATE.DIT ∧ B.PSTATE.SSBS = A.PSTATE.SSBS ∧
    B.bank_BitVec_64 .TPIDR_EL0 = A.bank_BitVec_64 .TPIDR_EL0 ∧
    B.bank_BitVec_64 .TPIDRRO_EL0 = A.bank_BitVec_64 .TPIDRRO_EL0

/-- The card cycle's user-register frame for `PreservedV1`: `UserKept` and `ExtraKept`. -/
def UserKeptV1 (A B : Regs) : Prop := UserKept A B ∧ ExtraKept A B

end CertiFFI.Card.Rules.Release.Export.SvebM1b
