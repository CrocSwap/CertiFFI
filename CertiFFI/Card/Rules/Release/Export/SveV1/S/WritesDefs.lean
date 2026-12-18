/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Interface.SveV1.B
public import IsaWitness.ModelIface.Step.Interface.SveV1.BFields

@[expose] public noncomputable section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1.St1bBi

open IsaWitness.Std
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1.St1bBi

open IsaWitness.Std.SimdLength Bytes
set_option autoImplicit false

def Writes (x : Fields) (r : Regs) (y t : State) : Prop :=
  let vl := (lengthAt r).toNat
  let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) r
  let ids := (List.range' 0 (lanes x vl)).filter fun i : Nat => Mask.active m (width x) i
  let addr := address x.imm4.toInt (lanes x vl) (base x.rn r)
  let src := zValue (zt x) vl r
  ∃ seed, let acc := accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) seed y.regs
          ByteFold (fun i a b => ∃ v, Mem_set (addr i) 1 acc (lowByte src (width x) i) a = .ok v b)
            (fun _ _ _ => False) ids y t ids none

end CertiFFI.Card.Rules.Std.SveV1.St1bBi
