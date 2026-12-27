/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Tests.State.W11.Ram
public import CertiFFI.Card.Tests.State.W11.Debug
public import CertiFFI.Card.Rules.Release.Export.SvebViewKeep
public import CertiFFI.Card.Rules.Release.Export.S3RebuildStart
public import CertiFFI.Card.Tests.State.CycleKeepsUserSplitPLWitness
public import CertiFFI.Card.Rules.Release.Export.FetchUpdateView
public import CertiFFI.Card.Rules.Release.Export.CardProgress
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Cycle
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.UserSvc
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.UserSyncEnd
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.ReceiptTransport
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.S4
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import CertiFFI.Card.Bridge.Release.Export.SveV1.Step

@[expose] public noncomputable section
namespace CertiFFI.Programs.SealTest.Function.W1Seal
set_option autoImplicit false
open OSWitness.Deploy.Execution.Assumptions
open CertiFFI.Card.Tests.State
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.Instruction.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.CodeFetchView CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open IsaWitness.Std.Cycle IsaWitness.Std.UserView

/-- The seal prefix's words: `SVC #0`, `MOVZ X0, #4`, `MOVZ X1, #0`, `SVC #0`. -/
def codeW (i : Nat) : BitVec 32 :=
  let svc := BitVec.ofNat 32 ((0b11010100 <<< 24) + 1)
  let movz := fun (rd imm : Nat) =>
    BitVec.ofNat 32 ((1 <<< 31) + (2 <<< 29) + (0b100101 <<< 23) + (imm <<< 5) + rd)
  if i = 0 then svc else if i = 1 then movz 0 4
  else if i = 2 then movz 1 0 else if i = 3 then svc else 0#32

/-- The code page's bytes: the words little-endian at `0..15`, else zero. -/
def pageByte (o : Nat) : BitVec 8 :=
  if o < 16 then (codeW (o / 4)).extractLsb' (o % 4 * 8) 8 else 0

/-- Physical memory: W11's table pages; the code page holds the seal prefix. -/
def byteP (x : Nat) : BitVec 8 := if x / 4096 = 32 then pageByte (x % 4096) else W11.byte x

/-- The first seal state: W11 with the seal page, PC 0, `X8 = 167`, `X0 = 38`, `X1 = 1`. -/
def stP : State :=
  { W11.st with
    regs := { W11.st.regs with
      _PC := 0#64
      gpr := ((W11.st.regs.gpr.set 8 167#64).set 0 38#64).set 1 1#64 }
    mem := W11.ram.foldl (fun m x => m.insert x (byteP x)) ∅ }

/-- The EL0 read of VA `i` hits PA `0x20000 + i` with no update, its fetch is mapped, and the
configuration's output size is below 56 bits. -/
def chk (i : Nat) : Option Cfg → Bool
  | some cc => (match okResult (translate cc byteP ⟨false, true, false, true⟩ (BitVec.ofNat 64 i))
      with | some (pa, u) => pa == 0x20000 + i && u.isNone | none => false) &&
    (okResult (translate cc byteP ⟨true, false, false, true⟩ (BitVec.ofNat 64 i))).isSome &&
    decide (cc.oaBits < 56)
  | none => false

end CertiFFI.Programs.SealTest.Function.W1Seal
