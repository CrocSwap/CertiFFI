/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.TransferOps
public import CertiFFI.Card.Rules.Release.Export.KitL1Bitfield

/-! Operand values for scalar bitfield, extraction, reversal and variable shifts. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Scalar
open CertiFFI.Card.Walk CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false

variable (g : Vector (BitVec 64) 31)

def narrow (v : BitVec 64) : BitVec 32 := BitVec.extractLsb 31 0 v

private theorem lowRead (r : BitVec 5) :
    KitL1.rd32G r g = narrow (KitL1.rd64G r g) := by
  unfold KitL1.rd32G KitL1.rd64G
  split <;> rfl

def fieldArg (n : Nat) (v : BitVec 64) : BitVec n :=
  if n = 64 then IsaWitness.ModelIface.Model.BitVec.castWidth v
  else IsaWitness.ModelIface.Model.BitVec.castWidth (narrow v)

private theorem fieldRead (n : Nat) (r : BitVec 5) :
    KitL1.operandG n r g = fieldArg n (KitL1.rd64G r g) := by
  unfold fieldArg
  rw [← lowRead]
  rfl

def fieldValue (extend clear : Bool) (x : MaskImmediate.Fields)
    (ok : (Bitfield.masks x).isSome = true) (dst src : BitVec 64) : BitVec 64 :=
  let masks := (Bitfield.masks x).get ok
  BitVec.setWidth 64 (Bitfield.result extend clear (fieldArg _ dst) (fieldArg _ src)
    x.immr.toNat x.imms.toNat masks.1 masks.2)

theorem fieldStep (extend clear : Bool) (x : MaskImmediate.Fields)
    (ok : (Bitfield.masks x).isSome = true) :
    KitL1.bitfieldG extend clear x ((Bitfield.masks x).get ok).1
      ((Bitfield.masks x).get ok).2 g =
    fieldValue extend clear x ok (if clear then 0 else KitL1.rd64G x.Rd g)
      (KitL1.rd64G x.Rn g) := by
  unfold KitL1.bitfieldG fieldValue
  rw [fieldRead, fieldRead]
  cases clear <;> rfl

def extractValue (x : Extract.Operands) (a b : BitVec 64) : BitVec 64 :=
  if (x.sf == 1#1) = true then BitVec.extractLsb' x.lsb.toNat 64 (a +++ b)
  else BitVec.setWidth 64 (BitVec.extractLsb' x.lsb.toNat 32 (narrow a +++ narrow b))

theorem extractStep (x : Extract.Operands) :
    extrVal x g = extractValue x (KitL1.rd64G x.Rn g) (KitL1.rd64G x.Rm g) := by
  unfold extrVal extractValue
  rw [lowRead, lowRead]

/-- Evaluate the public REV operation with its sole input in register zero. -/
def reverseValue (wide : Bool) (a : BitVec 64) : BitVec 64 :=
  Reversal.Byte.value (if wide then .X64 else .W32) 0 (KitL1.onGpr (Vector.replicate 31 a))

theorem reverseStep (wide : Bool) (rn : BitVec 5) :
    Reversal.Byte.value (if wide then .X64 else .W32) rn (KitL1.onGpr g) =
    reverseValue wide (KitL1.rd64G rn g) := by
  cases wide
  · -- W reads check WZR before narrowing. Resolve the five-bit index first.
    rcases rn with ⟨⟨n, h⟩⟩
    change n < 32 at h
    iterate 32
      cases n
      · rfl
      rename_i n
    omega
  · rfl

def variableValue (kind : IsaWitness.ModelIface.Model.ShiftType) (wide : Bool)
    (a b : BitVec 64) : BitVec 64 :=
  if wide then VariableShift.shift kind a (b.toNat % 64)
  else IsaWitness.ModelIface.Model.BitVec.zeroExtend
    (VariableShift.shift kind (narrow a) ((narrow b).toNat % 32)) 64

theorem variableStep (kind : IsaWitness.ModelIface.Model.ShiftType) (x : VariableShift.Operands) :
    VariableShift.result kind x (KitL1.onGpr g) =
      variableValue kind x.wide (KitL1.rd64G x.Rn g) (KitL1.rd64G x.Rm g) := by
  unfold variableValue
  rw [← lowRead, ← lowRead]
  rfl

/-- For a shift alias, the two decoded masks retain exactly one side of the rotation. -/
theorem shiftAlias {n : Nat} (src dst wm tm : BitVec n) (r s : Nat) (left : Bool)
    (hr : r < n)
    (rot : IsaWitness.ModelIface.Model.ROR src r =
      (src >>> r) ||| (src <<< (n - r)))
    (mask : wm &&& tm = if left then BitVec.allOnes n <<< (n - r)
      else BitVec.allOnes n >>> r) :
    Bitfield.result false true dst src r s wm tm =
      if left then src <<< (n - r) else src >>> r := by
  have eq : Bitfield.result false true dst src r s wm tm =
      IsaWitness.ModelIface.Model.ROR src r &&& wm &&& tm := by simp [Bitfield.result]
  rw [eq, rot, BitVec.and_assoc, mask]
  cases left <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ext i hi <;>
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft,
      BitVec.getElem_ushiftRight, BitVec.getLsbD_allOnes] <;>
    by_cases h : i < n - r
  · have k : r + i < n := by omega
    simp [h, k]
  · have k : n ≤ r + i := by omega
    simp [h, BitVec.getLsbD_of_ge src _ k, Nat.not_lt.mpr k]
  · simp [h]
  · have k : n ≤ r + i := by omega
    simp [h, BitVec.getLsbD_of_ge src _ k]

end CertiFFI.Card.Entry.CallSafety.Scalar
