/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Release.Export.SveV1.S.ControlDefs
public import IsaWitness.ModelIface.Step.Interface.SveV1.V.Byte

open IsaWitness.Std.SveV1 (St1bFaultMemory)
public section
open IsaWitness.ModelIface.Model
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1

set_option autoImplicit false

open IsaWitness.Std.Translate

variable {real : Type} [SailReal real] {s f x z t : State} {w : BitVec 32}
  {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}
open Bytes

namespace St1bBi
open IsaWitness.Std.SveV1.St1bBi

@[expose] noncomputable def PartialMemory (x : Fields) (vl : Nat) (s z final : State) : Prop :=
  let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
  let src := zValue (zt x) vl s.regs
  let addr := address x.imm4.toInt (lanes x vl) (Bytes.base x.rn s.regs)
  Mask.anyActive m (width x) = true ∧
  ∃ (v : State) (seed : AccessDescriptor),
    let a := accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) seed s.regs
    v.regs = s.regs ∧ v.mem = s.mem ∧ v.events = s.events ∧
    (Bytes.store m src (width x) (lanes x vl) addr a).run v =
      .error (.User (.Error_ExceptionTaken ())) z ∧
    ∃ (done : List Nat) (i : Nat) (rest : List Nat) (u : State),
      ((List.range' 0 (lanes x vl)).filter fun j : Nat => Mask.active m (width x) j) =
        done ++ i :: rest ∧
      Completed (fun j : Nat => Mem_set (addr j) 1 a (lowByte src (width x) j)) done v u ∧
      Mem_set (addr i) 1 a (lowByte src (width x) i) u =
        .error (.User (.Error_ExceptionTaken ())) z ∧
      SveAbortTrace (addr i) a v.regs z ∧ St1bFaultMemory (addr i) a u final

end St1bBi
end CertiFFI.Card.Rules.Std.SveV1
