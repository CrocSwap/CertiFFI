/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Cycle.Interface.SeeReset

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- A register-form step's output from `s` to `t` for word `w`: PC + 4, `X[d] := v`, the flags
`fl`'s bits, `SP_EL0`/`TPIDR_EL0`/`TPIDRRO_EL0` kept, and the executing state's reach with `t`'s
memory. -/
def RegOut (w : BitVec 32) (s t : State) (d : Nat) (v : BitVec 64) (fl : BitVec 4) : Prop :=
  t.regs._PC = s.regs._PC + 4#64 ∧ t.regs.gpr = s.regs.gpr.setIfInBounds d v ∧
    (t.regs.PSTATE.N = Sail.BitVec.extractLsb fl 3 3 ∧
      t.regs.PSTATE.Z = Sail.BitVec.extractLsb fl 2 2 ∧
      t.regs.PSTATE.C = Sail.BitVec.extractLsb fl 1 1 ∧
      t.regs.PSTATE.V = Sail.BitVec.extractLsb fl 0 0) ∧
    t.regs.SP_EL0 = s.regs.SP_EL0 ∧
    t.regs.bank_BitVec_64 .TPIDR_EL0 = s.regs.bank_BitVec_64 .TPIDR_EL0 ∧
    t.regs.bank_BitVec_64 .TPIDRRO_EL0 = s.regs.bank_BitVec_64 .TPIDRRO_EL0 ∧
    ∃ sExec, (∃ sF drawn, ReachExec (seeReset s) sF sExec drawn w) ∧ t.mem = sExec.mem

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
