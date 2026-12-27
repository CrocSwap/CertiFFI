/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.S.ControlDefs
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Forms.Interface.SveV1.B
public import IsaWitness.ModelIface.Step.Interface.SveV1.BFields
public import IsaWitness.ModelIface.Step.Interface.SveV1.V.Trap

open IsaWitness.Std.SveV1 (St1bFaultMemory)
public section

open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

set_option autoImplicit false
open Bytes
open IsaWitness.Std.SimdLength
namespace St1bBi
open IsaWitness.Std.SveV1.St1bBi

@[expose] def AbortMemory (x : Fields) (s z : State) : Prop :=
  let vl := (lengthAt s.regs).toNat
  let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
  let src := zValue (zt x) vl s.regs
  let addr := address x.imm4.toInt (lanes x vl) (base x.rn s.regs)
  Mask.anyActive m (width x) = true ∧
    ∃ y seed, y.regs = Register.SEE.set DeltaKey.st1bBi.desc.see s.regs ∧
      y.mem = s.mem ∧ y.events = s.events ∧
      let acc := accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) seed y.regs
      ∃ (done : List Nat) (i : Nat) (rest : List Nat) (u : State),
        ((List.range' 0 (lanes x vl)).filter fun j : Nat => Mask.active m (width x) j) =
          done ++ i :: rest ∧
        ByteFold (fun j a b => ∃ v, Mem_set (addr j) 1 acc (lowByte src (width x) j) a = .ok v b)
          (fun _ _ _ => False) done y u done none ∧
        u.regs = y.regs ∧ ExecInvW [] y u ∧
        Mem_set (addr i) 1 acc (lowByte src (width x) i) u =
          .error (.User (.Error_ExceptionTaken ())) z ∧
        SveAbortTrace (addr i) acc y.regs z ∧ St1bFaultMemory (addr i) acc u z

end St1bBi
end CertiFFI.Card.Rules.Std.SveV1
