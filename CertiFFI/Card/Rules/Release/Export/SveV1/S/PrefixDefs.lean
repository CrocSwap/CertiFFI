/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.SveV1.BFields
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.DataVATraceV3

public section
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1

open Leak
set_option autoImplicit false
open Bytes
open IsaWitness.Std.SimdLength

namespace St1bBi
open IsaWitness.Std.SveV1.St1bBi

@[expose] def FailedRows (x : Fields) (s t : State) (ex : exception) : Prop :=
  let vl := (lengthAt s.regs).toNat
  let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
  let addr := address x.imm4.toInt (lanes x vl) (base x.rn s.regs)
  ∃ (done : List Nat) (i : Nat) (rest : List Nat) (u : State) (d : AccessDescriptor),
    ((List.range' 0 (lanes x vl)).filter fun j : Nat => Mask.active m (width x) j) =
      done ++ i :: rest ∧
    dataVATraceV3 (eventDelta s t) = done.map (fun j : Nat => (some (addr j).toNat, 1, true)) ∧
    Mem_set (addr i) 1 d (lowByte (zValue (zt x) vl s.regs) (width x) i) u =
      .error (.User ex) t

end St1bBi
end CertiFFI.Card.Rules.Std.SveV1
