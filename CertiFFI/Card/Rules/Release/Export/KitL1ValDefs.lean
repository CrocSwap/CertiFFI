/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.Forms.Export.InstructionData.AddSubImm.Data
public import IsaWitness.Forms.Export.InstructionData.AddressRelative.Data
public import IsaWitness.Forms.Export.InstructionData.MoveWide.Data

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model

namespace CertiFFI.Card.Rules.Release.Export.KitL1
open IsaWitness.Forms.Impl IsaWitness.Std.UserView
set_option autoImplicit false

/-- The user view's flags, as `setNZCV`'s argument (`N Z C V`, high to low). -/
def userNZCV (u : UserRegs) : BitVec 4 := u.n +++ u.z +++ u.c +++ u.v

/-- Operand 1 over the user view: SP for `Rn = 31`, else `Xn`. -/
def op64U (Rn : BitVec 5) (u : UserRegs) : BitVec 64 :=
  if h : Rn.toNat < 31 then u.gpr ⟨Rn.toNat, h⟩ else u.sp

/-- ADD/SUB (immediate)'s value (zero-extended for `sf = 0`) and flags, over the user view. -/
def addSubImmU (op : Bool) (x : Forms.AddSubImm.Fields) (u : UserRegs) : BitVec 64 × BitVec 4 :=
  if x.sf = 1#1 then
    let rr := AddWithCarry (op64U x.Rn u)
      (Forms.AddSubImm.opnd2 op (Forms.AddSubImm.immOf x.imm12 x.sh)) (Forms.AddSubImm.cin op)
    (rr.1, rr.2)
  else
    let rr := AddWithCarry (BitVec.setWidth 32 (op64U x.Rn u))
      (Forms.AddSubImm.opnd2 op (Forms.AddSubImm.immOf32 x.imm12 x.sh)) (Forms.AddSubImm.cin op)
    (Sail.BitVec.zeroExtend rr.1 64, rr.2)

/-- The user view's GPRs as the model's GPR file. -/
def gprVec (u : UserRegs) : Vector (BitVec 64) 31 := Vector.ofFn u.gpr

/-- `Xn` (or `XZR` for `31`) from a GPR file: `AddSubShift.rd64` reads only the GPRs. -/
def rd64G (n : BitVec 5) (g : Vector (BitVec 64) 31) : BitVec 64 :=
  if n.toNat = 31 then 0#64 else g[n.toNat]?.getD 0

/-- `Wn` (or `WZR`) from a GPR file. -/
def rd32G (n : BitVec 5) (g : Vector (BitVec 64) 31) : BitVec 32 :=
  if n.toNat = 31 then 0#32 else BitVec.extractLsb 31 0 (g[n.toNat]?.getD 0)

/-- The move-wide value from a GPR file (`MOVK` reads the old `Rd`). -/
def moveWideG (op : MoveWideOp) (x : Forms.MoveWide.Fields) (g : Vector (BitVec 64) 31) :
    BitVec 64 :=
  if x.sf = 1#1 then Forms.MoveWide.moveResult op x.hw x.imm (rd64G x.Rd g)
  else Sail.BitVec.zeroExtend (Forms.MoveWide.moveResult op x.hw x.imm (rd32G x.Rd g)) 64

/-- The ADR/ADRP value from the instruction's own PC. -/
def addrRelU (page : Bool) (o : Forms.AddressRelative.Operands) (u : UserRegs) : BitVec 64 :=
  (if page then BitVec.updateSubrange u.pc 11 0 0#12 else u.pc) +
    Forms.AddressRelative.displacement page o

/-- The logical-immediate operand from a GPR file. -/
def logicalOperandG (n : Nat) (src : BitVec 5) (g : Vector (BitVec 64) 31) : BitVec n :=
  if n = 64 then BitVec.castWidth (rd64G src g) else BitVec.castWidth (rd32G src g)

/-- The logical-immediate result at width `n`, from a GPR file. -/
def logicalImmG {n : Nat} (op : LogicalOp) (src : BitVec 5) (mask : BitVec n)
    (g : Vector (BitVec 64) 31) : BitVec n :=
  Forms.LogicalImm.applyOp op (logicalOperandG n src g) mask

/-- The register file with GPRs `g` and every other register at its default: the shifted forms'
results read only the GPRs (`rd64`/`rd32`), so they are values of `g`. -/
def onGpr (g : Vector (BitVec 64) 31) : Regs := { (default : Regs) with gpr := g }

end CertiFFI.Card.Rules.Release.Export.KitL1
