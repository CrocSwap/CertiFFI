/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Forms.Export.Inventory

@[expose] public section
open IsaWitness.ModelIface.Model

set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b

/-- `B` keeps `A`'s `SP_EL0`, EL, NZCV and the low 128 bits of every `Z` register. -/
def UserKept (A B : Regs) : Prop :=
  B.SP_EL0 = A.SP_EL0 ∧ B.PSTATE.EL = A.PSTATE.EL ∧ B.PSTATE.N = A.PSTATE.N ∧
    B.PSTATE.Z = A.PSTATE.Z ∧ B.PSTATE.C = A.PSTATE.C ∧ B.PSTATE.V = A.PSTATE.V ∧
    ∀ i : Fin 32, (B._Z[i]).extractLsb' 0 128 = (A._Z[i]).extractLsb' 0 128

end CertiFFI.Card.Rules.Release.Export.SvebM1b
