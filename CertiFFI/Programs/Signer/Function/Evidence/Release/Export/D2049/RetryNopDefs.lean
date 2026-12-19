/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0View
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3
public import CertiFFI.Card.Bridge.Release.Export.SveV1.Step

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.RetryNop
set_option autoImplicit false
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Release
open IsaWitness.Release.Instruction.Translation IsaWitness.ModelIface.Arch.L3A.Chain
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness (stC byteC pageByte)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
open CertiFFI.Card.Tests.State
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export

/-- `NOP`'s bytes, little-endian. -/
def nopB : Nat → BitVec 8
  | 0 => 0x1f#8
  | 1 => 0x20#8
  | 2 => 0x03#8
  | _ => 0xd5#8

/-- A state with the four bytes at PA `0x20080..0x20083` replaced by `NOP`. -/
def patch (s : State) : State :=
  { s with mem := (((s.mem.insert 0x20080 (nopB 0)).insert 0x20081 (nopB 1)).insert 0x20082
    (nopB 2)).insert 0x20083 (nopB 3) }

/-- The retry witness state. -/
def stN : State := patch (stK true)

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.RetryNop
