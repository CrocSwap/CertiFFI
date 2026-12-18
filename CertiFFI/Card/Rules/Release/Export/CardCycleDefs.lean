/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Cycle.Interface.Outcome

@[expose] public section
open IsaWitness.ModelIface.Model
set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.CardCycle
open IsaWitness.Std IsaWitness.Std.Cycle

/-- **D2 per-form arm (the interface the card's form arms meet).** At the cycle start `u` (the
card's `seeReset s`) with fetched word `w`: every executing form and case that the cycle reaches
for `w` runs normally and stays at EL0. The register-form arm (surge) and the LDP and RET arms
(sve-byte) discharge it from the card's Site premises. -/
def FormRunOkAt (real : Type) [SailReal real] (inv : InventoryWitnesses) (u : State)
    (w : BitVec 32) : Prop :=
  ∀ sF sX sExec (drawn : __InstrEnc × BitVec 32) (d : DecodedForm inv)
    (cs : Case d.witness.spec.Fields),
    ReachExec u sF sX drawn w → ExecForm real inv w sX sExec d cs →
    ∃ sMid, (cs.prog real d.fields).run sExec = .ok () sMid ∧ sMid.regs.PSTATE.EL = 0#2

end CertiFFI.Card.Rules.Release.Export.CardCycle
end
