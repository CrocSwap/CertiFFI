/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Base.Interface.EndOfDecode

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- A `B` site. -/
def siteB (w : BitVec 32) (u : State) : Prop :=
  ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    ∀ s' : State, s'.regs = Register.SEE.set
      Form.b_uncond_aarch64_instrs_branch_unconditional_immediate.seeIndex s0.regs → btiFault s' = false

/-- A `B.cond` site. -/
def siteBcond (w : BitVec 32) (u : State) : Prop :=
  ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    ∀ s' : State, s'.regs = Register.SEE.set
      Form.b_cond_aarch64_instrs_branch_conditional_cond.seeIndex s0.regs → btiFault s' = false

/-- A `CBZ` site. -/
def siteCbz (w : BitVec 32) (u : State) : Prop :=
  ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    ∀ s' : State, s'.regs = Register.SEE.set
      Form.cbz_aarch64_instrs_branch_conditional_compare.seeIndex s0.regs → btiFault s' = false

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
