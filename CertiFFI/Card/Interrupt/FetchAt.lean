/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
import IsaWitness.ModelIface.Step.Export.InterruptView
public import OSWitness.Deploy.NoResidual
import IsaWitness.ModelIface.Arch.Export.S3Fetch

public section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine OSWitness.Deploy
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false

/-- The signed fetch premise concerns this occurrence at its own PC.
Resetting SEE leaves the PC, memory and translation configuration intact. -/
theorem cleanOfAtFetch {s : State} (atFetch : NoResidual.AtFetch s) :
    ∀ c, cfgAt (resetSeeV42 s) (resetSeeV42 s).regs._PC = some c →
      (translate c (memOf (resetSeeV42 s)) fetchAccess (resetSeeV42 s).regs._PC).residuals = [] := by
  obtain ⟨d,acc,cfg,got,clean⟩ := atFetch
  intro c hc
  have same := IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset s s.regs._PC
  obtain rfl := Option.some.inj ((same.trans cfg).symm.trans hc)
  rw [IsaWitness.ModelIface.Arch.S3Fetch.Facts.ifetchAcc_access got] at clean
  exact clean

end CertiFFI.Card.Interrupt
end
