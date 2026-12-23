/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.WordResult
public import CertiFFI.Card.Rules.Release.Export.KitL1Bits

/-! Scalar carry and select reductions over operand values and incoming NZCV. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.FlagValue
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false

def operand (g : Vector (BitVec 64) 31) (r : BitVec 5) : BitVec 64 :=
  if h : r.toNat < 31 then g[r.toNat] else 0

private theorem readX (g : Vector (BitVec 64) 31) (r : BitVec 5) :
    KitL1.rd64G r g = operand g r := by
  unfold operand
  split
  · exact WordResult.read64 g r ‹_›
  · have := r.isLt
    simp [KitL1.rd64G, show r.toNat = 31 by omega]

private theorem readW (g : Vector (BitVec 64) 31) (r : BitVec 5) :
    KitL1.rd32G r g = WordResult.low (operand g r) := by
  unfold operand
  split
  · exact WordResult.read g r ‹_›
  · have := r.isLt
    simp only [KitL1.rd32G, show r.toNat = 31 by omega, ↓reduceIte]
    rfl

def carry (wide sub : Bool) (a b : BitVec 64) (fl : BitVec 4) : BitVec 64 × BitVec 4 :=
  let c := Sail.BitVec.extractLsb fl 1 1
  if wide then ArmFull.Functions.AddWithCarry a (AddSubImm.opnd2 sub b) c
  else
    let z := ArmFull.Functions.AddWithCarry (WordResult.low a)
      (AddSubImm.opnd2 sub (WordResult.low b)) c
    (Sail.BitVec.zeroExtend z.1 64, z.2)

theorem carry_eq (g : Vector (BitVec 64) 31) (sub : Bool) (x : AddSubCarry.Operands)
    (fl : BitVec 4) :
    carryVal sub x g (Sail.BitVec.extractLsb fl 1 1) =
      carry x.wide sub (operand g x.Rn) (operand g x.Rm) fl := by
  simp only [carryVal, carry, readX, readW]

def choose (wide inc inv : Bool) (cond fl : BitVec 4) (a b : BitVec 64) : BitVec 64 :=
  if wide then
    if condHolds cond fl then a else Conditional.alter inc inv b
  else Sail.BitVec.zeroExtend (if condHolds cond fl then WordResult.low a
    else Conditional.alter inc inv (WordResult.low b)) 64

theorem select_eq (g : Vector (BitVec 64) 31) (pc sp : BitVec 64)
    (inc inv : Bool) (x : Conditional.Operands) (fl : BitVec 4) :
    KitL1.selectU inc inv x (snapRegs pc g sp fl) =
      choose x.wide inc inv x.condition fl (operand g x.Rn) (operand g x.rhs) := by
  have regs : KitL1.gprVec (snapRegs pc g sp fl) = g := by
    ext i hi
    simp [KitL1.gprVec, snapRegs]
  have cond : KitL1.holdsU x.condition (snapRegs pc g sp fl) = condHolds x.condition fl := rfl
  rw [KitL1.selectU_val, regs, cond]
  simp only [choose, readX, readW]

end CertiFFI.Card.Entry.CallSafety.FlagValue
end
