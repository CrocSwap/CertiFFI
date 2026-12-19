/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.CycleStmt

public section
namespace CertiFFI.Card.Rules.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false

/-- The errors `execHandler` sends to `AArch64_UndefinedFault`. -/
@[expose] def UndefLike (e : exception) : Prop :=
  ((IsSEE e || IsUNDEFINED e) || IsUNPREDICTABLE e) = true

/-- The caught block of the instruction body: fetch address, fetch, the decode prelude, decode
and execute, the retired event. -/
@[expose] noncomputable def caughtBlock (real : Type) [SailReal real] : SailM Unit :=
  userFetchAddr >>= fun pc => (__FetchInstr pc : SailM (__InstrEnc × BitVec 32)) >>= fun d =>
    userMid d.1 d.2 >>= fun _ => __DecodeExecute (real := real) d.1 d.2 >>= fun _ =>
      PMUEvent PMU_EVENT_INST_RETIRED

end CertiFFI.Card.Rules.Release.TwoRun
