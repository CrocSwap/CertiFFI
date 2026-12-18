/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.PrefixDefs
public import IsaWitness.ModelIface.Step.Interface.SveV1.BFields

@[expose] public noncomputable section

open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull
namespace CertiFFI.Card.Rules.Std.SveV1

set_option autoImplicit false
open IsaWitness.Std.SimdLength

open Bytes
variable {real : Type} [SailReal real] {x s z t : State} {w : BitVec 32}

def AbortMemoryBI (a : Ld1bBi.Fields) (s z : State) : Prop :=
  let n := Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)
  let m := pValue (Ld1bBi.pg a) n s.regs
  let addr := Ld1bBi.address a.imm4.toInt n (base a.rn s.regs)
  ∃ (v : State) (seed : AccessDescriptor),
    let acc := accSVEV2 .MemOp_LOAD false true (a.rn.toNat != 31) seed v.regs
    v.regs = Register.SEE.set DeltaKey.ld1bBi.desc.see s.regs ∧ v.mem = s.mem ∧
    Mask.anyActive m 8 = true ∧
    LoadPrefixBI ((List.range' 0 n).filter fun j : Nat => Mask.active m 8 j) addr acc v z

end CertiFFI.Card.Rules.Std.SveV1
