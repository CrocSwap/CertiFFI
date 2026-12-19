/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessStart
public import CertiFFI.Card.Rules.Release.Export.KitStoreUMem

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.WriteReadyProbe
set_option autoImplicit false
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness
open Sail ArmFull ArmFull.Functions

/-- The data page's leaf: PA `0x21000`, UXN, AF, SH = 11, AP = 01 (EL0 read/write), page. -/
def dataLeaf : BitVec 64 := 0x0040000000021743#64

/-- Physical memory: `stS`'s, with the data leaf at `0x3008`. -/
def byteW (x : Nat) : BitVec 8 :=
  if 0x3008 ≤ x ∧ x < 0x3010 then dataLeaf.extractLsb' ((x - 0x3008) * 8) 8 else byteC x

/-- The leaf's byte addresses. -/
def leafAt : List Nat := (List.range 8).map (0x3008 + ·)

/-- The probe state. -/
def stW : State :=
  { stS with mem := leafAt.foldl (fun m x => m.insert x (byteW x)) stS.mem }

/-- The 8-byte EL0 data write of VA `0x1000 + i`. -/
abbrev wAcc : Access := ⟨false, false, true, true⟩

/-- The store's access descriptor (`CreateAccDescGPR` at EL0, draw `D`). -/
abbrev accW (D : AccessDescriptor) : AccessDescriptor :=
  IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false true D stW.regs

/-- Byte `i`: the write hits PA `0x21000 + i` with no update; every walk read is in the tables. -/
def okW (c : Cfg) (i : Nat) : Bool :=
  (match okResult (translate c byteW wAcc (0x1000#64 + BitVec.ofNat 64 i)) with
    | some (pa, u) => pa == 0x21000 + i && u.isNone
    | none => false) &&
  (translate c byteW wAcc (0x1000#64 + BitVec.ofNat 64 i)).reads.all
    (fun a => decide (a + 8 ≤ 0x4000))

def chkW : Option Cfg → Bool
  | some c => (List.range 8).all (okW c) &&
      runVal (AArch64_S1Enabled c.regime .AccessType_GPR) stW == some true
  | none => false

/-- The plan: byte `i` to PA `0x21000 + i`, no descriptor update. -/
def planW : List (Nat × Option LeafUpdate) := (List.range 8).map fun i => (0x21000 + i, none)

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.WriteReadyProbe
