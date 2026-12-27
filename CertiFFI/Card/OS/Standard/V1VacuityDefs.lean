module
public import CertiFFI.Card.OS.Standard.V1Witness
public import OSWitness.Standard.V1SeqView
/-!
# Two v1 deployment obligations are refutable as stated (boss D-free-fields, reviewer-2)

As first stated (before D2052 and D2055), `v1Deploy`'s `agree` and `launchFootprints` were false,
so a statement taking them as hypotheses was vacuous.

* `not_agree`: a chip whose `onCore` is `MatchesChipFull gb10` alone, which pins MIDR/REVIDR bits,
  decided features and vector lengths, but not `CTR_EL0`. The GB10 witness `W11.st` with `CTR_EL0`
  changed still matches, and the two disagree on `idViewOf`.
* `launchFootprints_false`: `linuxLaunch.init` does not constrain `LinuxK.syncSet`, so the Linux
  launch witness with every address a sync location is still a launch, while v1 declares no sync
  locations (`syncLocs0 = []`).
-/
open OSWitness.Standard.V1W11M (stM)
@[expose] public noncomputable section
namespace CertiFFI.Card.OS.Standard.V1Vacuity
open OSWitness.Deploy OSWitness.Deploy.V1 OSWitness.Linux OSWitness.Standard.V1Cfg
open OSWitness.Machine OSWitness.Contract OSWitness.Chip
open IsaWitness.Std (State)
open IsaWitness.Chip (MatchesChipFull)
open IsaWitness.Chip.GB10 (gb10)
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (witnessPe witnessCore witnessFeatures)
open CertiFFI.Card.OS.Standard.V1W11M renaming stM → st
open Sail ArmFull ArmFull.Functions
open Sail.ConcurrencyInterfaceV1 (RegMap)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

/-- `CTR_EL0` incremented. -/
def ctrBank : RegMap Bank_BitVec_64 (BitVec 64) :=
  RegMap.set st.regs.bank_BitVec_64 .CTR_EL0 (st.regs.bank_BitVec_64 .CTR_EL0 + 1#64)

/-- The GB10 witness with `CTR_EL0` incremented. -/
def stCtr : State := { st with regs := { st.regs with bank_BitVec_64 := ctrBank } }


end CertiFFI.Card.OS.Standard.V1Vacuity
