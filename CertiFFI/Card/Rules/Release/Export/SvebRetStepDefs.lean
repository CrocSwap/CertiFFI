/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import CertiFFI.Card.Rules.Release.Export.SvebRetDefs
public import IsaWitness.Forms.Export.Inventory

@[expose] public section
open IsaWitness.ModelIface.Model
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std

open IsaWitness.Forms.Impl
set_option autoImplicit false

/-- The `ret` side conditions at the post-prefix state with registers `r`. DO NOT CITE: the
profile clause (all registers kept) is likely unsatisfiable (the PMU writes `CycleAmbient`); use
`SvebRetArm` (`ret_arm`, `ret_gpr_K`), which carries `StepReady` through profiling instead. -/
def RetReady (r : Regs) (m : Std.ExtHashMap Nat (BitVec 8)) : Prop :=
  IsaWitness.Forms.Impl.Forms.Branch.gcsPushAt r = false ∧
  ∀ (st : State) (op : ProfOp), st.regs = retRegs r → st.mem = m →
    ∃ t, (Call.profile op).run st = .ok () t ∧ t.regs = st.regs ∧ t.mem = st.mem

end CertiFFI.Card.Rules.Release.Export.SvebM1b
