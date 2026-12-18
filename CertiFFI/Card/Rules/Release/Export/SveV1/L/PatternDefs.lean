/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.ReadTraceDefs
public import IsaWitness.ModelIface.Decode.Export.InstructionData.FormsStep.SveV1.P.AccessPath
public import IsaWitness.ModelIface.Step.Interface.SveV1.BFields

@[expose] public noncomputable section

open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull
namespace CertiFFI.Card.Rules.Std.SveV1

set_option autoImplicit false
open IsaWitness.Std.SimdLength

open Bytes
variable {real : Type} [SailReal real] {x s z t : State} {w : BitVec 32}

def LoadPatternBI (x z : State) (a : Ld1bBi.Fields) : Prop :=
  (∃ value, z.regs._Z = (SimdReg.updateZ (Ld1bBi.zt a) value x.regs)._Z) ∧
      let vl := (lengthAt x.regs).toNat
      let n := Sail.Int.toNatChecked (Int.ediv vl 8)
      let m := pValue (Ld1bBi.pg a) n x.regs
      ∃ (v : State) (seed : AccessDescriptor) (init : BitVec vl) (data : BitVec 8),
        GateFrame {x with regs := Register.SEE.set DeltaKey.ld1bBi.desc.see x.regs} v ∧
        let addr := Ld1bBi.address a.imm4.toInt n (base a.rn x.regs)
        let desc := accSVEV2 .MemOp_LOAD false true (a.rn.toNat != 31) seed v.regs
        (load m (Ld1bBi.zt a) n addr desc data init).run v = .ok () z ∧
        ReadTraceBI m (Ld1bBi.zt a) addr desc init v z z

end CertiFFI.Card.Rules.Std.SveV1
