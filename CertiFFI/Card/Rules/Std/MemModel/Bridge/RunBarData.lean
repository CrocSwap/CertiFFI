/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.MemModelRunData

open IsaWitness.Std.MemModel.Bridge (RunTrace)
public section
namespace CertiFFI.Card.Rules.Std.MemModel.Bridge
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.Thread
set_option autoImplicit false

/-- `DxB` types to the cat barrier kind for `DMB` (`isDmb`) or `DSB`; Nonshareable gives none. -/
@[expose] def dxbKind (isDmb : Bool) (d : ArmFull.DxB) : Option BarrierKind :=
  match d.domain with
  | .MBReqDomain_Nonshareable => none
  | _ =>
    match d.types, isDmb with
    | .MBReqTypes_Reads, true => some .dmbLd
    | .MBReqTypes_Writes, true => some .dmbSt
    | .MBReqTypes_All, true => some .dmbFull
    | .MBReqTypes_Reads, false => some .dsbLd
    | .MBReqTypes_Writes, false => some .dsbSt
    | .MBReqTypes_All, false => some .dsbFull

/-- The cat barrier kind of a Sail barrier (see the module doc). -/
@[expose] def barKindOf : ArmFull.Barrier → Option BarrierKind
  | .Barrier_DMB d => dxbKind true d
  | .Barrier_DSB d => dxbKind false d
  | .Barrier_ISB _ => some .isb
  | _ => none

/-- Barrier kinds of a Sail log, in order. -/
@[expose] def barsOfLog (log : List Sail.ConcurrencyInterfaceV1.Event) : List BarrierKind :=
  log.filterMap fun
    | .barrier b => barKindOf b
    | _ => none

/-- Barrier kinds of step `i` of a run: its cycle log's barriers; none for atomic steps. -/
@[expose] def runBars (R : RunTrace) (i : Nat) : List BarrierKind :=
  match R.steps[i]? with
  | some (.cycle x) => barsOfLog x.log
  | _ => []

end CertiFFI.Card.Rules.Std.MemModel.Bridge
