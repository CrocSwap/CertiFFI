/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.TraceInv
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Inventory
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.QuietPoll
public import CertiFFI.Card.Rules.Release.Export.CalleeSummary.Defs

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
set_option autoImplicit false

variable {real : Type} [SailReal real] [SailReal.Laws real]

/-- What a 15-cycle run from the entry `s0` returns with. -/
def FinR (e : Ent) (s0 t : State) : Prop :=
  t.regs._PC = e.g0[30] ∧ Inv e s0 15 t ∧ QuietPend t.regs ∧ t.regs.PSTATE.BTYPE = 0#2 ∧
    Resumes real invF s0 t

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
