/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.SealTest.Function.W1Seal
/-!
# CertiFFI.Programs.SealTest.Function.W1Cycle

Contract W1 (surge, reviewer-2 D2049 PASS): the D2049 witness of IsaWitness's SVC cycle export
`SvcCycle.svcCycle_af`. The model-level proof lives in IsaWitness (`Release.Export.W1Seal`, isaw
2deed62bd): at the seal's first state `stP` (W11 with the seal prefix `SVC #0; MOVZ X0, #4;
MOVZ X1, #0; SVC #0` at VA 0, PC 0; a synthetic seal prefix, not the deployed `v1_seal`), the
`SVC #0` cycle runs and ends in an SVC exception entry (EC `0x15`) to EL1/EL2 with `stP`'s EL0
configuration and memory and its projected registers with the PC advanced by 4.

Scope (reviewer-2, D2169): the memory conclusion here is only the `noUpd` case at `stP` (whose
code leaf has `AF = 1`). The general case is `SvcCycle.svcCycle_af`, witnessed by
`SvcCycleAFWitness.svcCycle_af_witness` (launch-1, `AF = 0` code leaf). Consumer rule: a W2, W3
or l6-contract theorem that needs memory equality across the SVC goes through `svcCycle_af`,
never through this `noUpd` case; its own D2049 witness may still sit at `stP`.
-/
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.SealTest.Function.W1
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Release.Export
open Sail ArmFull ArmFull.Functions

/-- **W1, D2049**: `svcCycle` holds at `W1Seal.stP` (IsaWitness `W1Seal.svcCycle_stP`). -/
theorem svcCycle_stP (real : Type) [SailReal real] [SailReal.Laws real] :
    type_of% (W1Seal.svcCycle_stP real) :=
  W1Seal.svcCycle_stP real

end CertiFFI.Programs.SealTest.Function.W1
