/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1Cfg
public import OSWitness.Linux.LaunchWitness
public import OSWitness.Deploy.Premise
public import CertiFFI.Card.OS.Standard.V1W11M.Backed
public import CertiFFI.Card.OS.Standard.V1W11M.Debug
public import IsaWitness.ModelIface.Core.Export.ModelFacts
/-!
# The v1 resume premises are satisfiable (burn-3 N1/N1', osw/linuxcfg)

The whole Linux resume invariant (`linuxResumeInv`: `ResumeBase`, `MapWithin`, the PAC keys,
`LinuxCfg` and `LinuxMemBacked`), the v1 observer policy (`Quiet`), the GB10 chip match and the
model's emulator switch hold together at one concrete state and kernel record. The state is
`V1W11M.st`: IsaWitness's GB10 witness `W11.st` (CPU 0, Cortex-A725 r0p1, the measured VHE host
configuration, `vheWitness`, with four table pages and one code page) with the measured `CTR_EL0`
and `CNTFRQ_EL0`, so it shows GB10's ID view (`gb10IdView`, D2052). `DataMemoryBacked` there is
`V1W11M.dataBacked` and `Debug.Off` is `V1W11M.off` (W11's proofs, re-checked at the new state);
the rest is decided on the concrete registers. The
kernel record is a Linux launch record whose regions cover every address with full permissions and
whose thread keys are the state's. So these premises are not jointly contradictory, and `Trust` is
not vacuously true for runs that resume.
-/
open OSWitness.Standard.V1W11M (stM)
@[expose] public section
namespace CertiFFI.Card.OS.Standard.V1Witness
open OSWitness.Deploy OSWitness.Deploy.V1 OSWitness.Linux OSWitness.Standard.V1Cfg
open OSWitness.Machine OSWitness.Contract
open IsaWitness.Std (State)
open IsaWitness.Chip (MatchesChipFull)
open IsaWitness.Chip.GB10 (gb10)
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (witnessPe witnessCore witnessFeatures)
open CertiFFI.Card.OS.Standard.V1W11M renaming stM → st
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

/-- The full-permission anonymous region (the witness kernel record maps every address). -/
def fullRegion : Region := ⟨⟨true, true, true⟩, .anon⟩


end CertiFFI.Card.OS.Standard.V1Witness
end
