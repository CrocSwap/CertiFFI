/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Cycle.Interface.CallContract
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ViewBytes
public import CertiFFI.Card.OS.Standard.V1AbiDefs

open IsaWitness.Std.UserView.Abi (CodeAt)
open IsaWitness.Std.UserView.Abi (Image)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std.UserView.Abi
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.Abi OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- The user-side entry facts (on the run's user side; the caller's `BL` to `base`). -/
structure CardEntryU (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base pa pb ret lb : BitVec 64)
    (img : Image)
    (u : UserSide) : Prop where
  pc : (CertiFFI.Card.OS.Standard.abiView u).pc = base
  x0 : (CertiFFI.Card.OS.Standard.abiView u).gpr 0 = pa
  x1 : (CertiFFI.Card.OS.Standard.abiView u).gpr 1 = pb
  x30 : (CertiFFI.Card.OS.Standard.abiView u).gpr 30 = ret
  retOut : ret ≠ base
  /-- The return address is outside the line and a user address (the caller's `x30`). -/
  retLine : ¬ CertiFFI.Card.Rules.Release.Export.SvebM1b.InLine base 35 ret
  retLow : ret.toNat < 2 ^ 55
  code : CodeAt (CertiFFI.Card.OS.Standard.abiView u) lb img
  codeIs : img.code = codeBytes
  start : img.start lb = base
  objA : ∀ i < 4,
    read64 (CertiFFI.Card.OS.Standard.abiView u) (addr pa (8 + 8 * i)) = some ([a0, a1, a2, a3].getD i 0)
  objB : ∀ i < 4,
    read64 (CertiFFI.Card.OS.Standard.abiView u) (addr pb (8 + 8 * i)) = some ([b0, b1, b2, b3].getD i 0)
  boundA : pa.toNat + 40 ≤ 2 ^ 55
  boundB : pb.toNat + 40 ≤ 2 ^ 55
  boundBase : base.toNat + 140 ≤ 2 ^ 55
  align : base.toNat % 4 = 0
  btype : u.regs.btype = 0#2
  il : u.regs.il = 0#1

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
