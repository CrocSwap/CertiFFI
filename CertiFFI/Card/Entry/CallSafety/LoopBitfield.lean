/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.TransferOps
public import CertiFFI.Card.Rules.Release.Export.KitL1Bitfield
public import IsaWitness.ModelIface.Arch.Export.KitBitfieldM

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

/-- With equal operands EXTR is precisely a rotation, including shift zero. -/
theorem extractRotate {n : Nat} (x : BitVec n) (r : Nat) (hr : r < n) :
    BitVec.extractLsb' r n (x ++ x) = BitVec.rotateRight x r := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    BitVec.getLsbD_rotateRight_of_lt hr]
  by_cases h : i < n - r
  · simp [hi, h, show r + i < n by omega]
  · simp [hi, h, show ¬ r + i < n by omega, show r + i - n = i - (n - r) by omega]

theorem lslValue {n : Nat} (x : BitVec n) (r : Nat) :
    VariableShift.shift .ShiftType_LSL x r = x <<< r := by
  cases r <;> rfl

theorem lsrValue {n : Nat} (x : BitVec n) (r : Nat) :
    VariableShift.shift .ShiftType_LSR x r = x >>> r := by
  cases r with
  | zero =>
    change x <<< (0 : Nat) = x >>> (0 : Nat)
    rw [BitVec.shiftLeft_zero, BitVec.ushiftRight_zero]
  | succ r => rfl

theorem asrValue {n : Nat} (x : BitVec n) (r : Nat) :
    VariableShift.shift .ShiftType_ASR x r = x.sshiftRight r := rfl

theorem rotateValue {n : Nat} (x : BitVec n) (r : Nat) (hr : r < n) :
    IsaWitness.ModelIface.Model.ROR x r = x.rotateRight r := by
  rw [BitVec.rotateRight_def, Nat.mod_eq_of_lt hr]
  simp only [IsaWitness.ModelIface.Model.ROR, ArmFull.Functions.ROR,
    Sail.BitVec.length, Sail.BitVec.castWidth_eq]
  by_cases h : r = 0
  · subst r
    simp
  · have nz : (r == 0) = false := by simp [h]
    have hm : Nat.mod r n = r := Nat.mod_eq_of_lt hr
    simp only [nz, Bool.false_eq_true, ite_false, hm]
    rw [show (n : Int) - r = ((n - r : Nat) : Int) by omega]
    cases r
    · contradiction
    · rfl

theorem rorValue {n : Nat} (x : BitVec n) (r : Nat) (hr : r < n) :
    VariableShift.shift .ShiftType_ROR x r = x.rotateRight r :=
  rotateValue x r hr

/-- Unsigned bitfields keep the intersection of the decoded masks. -/
theorem unsignedField {n : Nat} (src dst wm tm : BitVec n) (r s : Nat)
    (hr : r < n) (mask : BitVec n) (hm : wm &&& tm = mask) :
    Bitfield.result false true dst src r s wm tm = src.rotateRight r &&& mask := by
  simp [Bitfield.result, rotateValue src r hr, BitVec.and_assoc, hm]

theorem insertField {n : Nat} (src dst wm tm : BitVec n) (r s : Nat)
    (hr : r < n) (mask : BitVec n) (hm : wm &&& tm = mask) :
    Bitfield.result false false dst src r s wm tm =
      (dst &&& ~~~mask) ||| (src.rotateRight r &&& mask) := by
  subst mask
  simp only [Bitfield.result, Bool.false_eq_true, ite_false, rotateValue src r hr]
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not]
  cases wm[i] <;> cases tm[i] <;> simp

theorem signedField {n : Nat} (src dst wm tm : BitVec n) (r s : Nat)
    (hr : r < n) (mask top : BitVec n) (hm : wm &&& tm = mask) (ht : tm = top)
    (hsign : IsaWitness.ModelIface.Model.BitVec.castWidth
      (IsaWitness.ModelIface.Model.BitVec.replicateBits
        (BitVec.setWidth 1 (IsaWitness.ModelIface.Model.BitVec.join1
          [IsaWitness.ModelIface.Model.BitVec.access src s])) n) =
      if src.getLsbD s then BitVec.allOnes n else 0#n) :
    Bitfield.result true true dst src r s wm tm =
      (if src.getLsbD s then ~~~top else 0#n) ||| (src.rotateRight r &&& mask) := by
  subst top
  simp only [Bitfield.result, ite_true, hsign, rotateValue src r hr]
  cases src.getLsbD s <;> simp [BitVec.and_assoc, hm]

theorem signWord (v : BitVec 32) (i : Nat) (h : i < 32) :
    IsaWitness.ModelIface.Model.BitVec.castWidth
      (IsaWitness.ModelIface.Model.BitVec.replicateBits
        (BitVec.setWidth 1 (IsaWitness.ModelIface.Model.BitVec.join1
          [IsaWitness.ModelIface.Model.BitVec.access v i])) 32) =
      if v.getLsbD i then BitVec.allOnes 32 else 0#32 := by
  have ha : IsaWitness.ModelIface.Model.BitVec.access v i = BitVec.ofBool (v.getLsbD i) := by
    simp only [IsaWitness.ModelIface.Model.BitVec.access]
    congr 1
    rw [getElem!_pos v i h, BitVec.getLsbD_eq_getElem h]
  rw [ha]
  cases v.getLsbD i <;> decide +kernel

/-- SBFM that ends at the sign bit shifts right and repeats the sign. -/
theorem signedShift {w : Nat} (x top : BitVec w) (r s : Nat) (hr : r < w) (hs : s + 1 = w)
    (h : top = BitVec.allOnes w >>> r) :
    ((if x.getLsbD s then ~~~top else 0#w) ||| (x.rotateRight r &&& top)) = x.sshiftRight r := by
  subst h
  have last : x.msb = x.getLsbD s := by
    rw [BitVec.msb_eq_getLsbD_last, show w - 1 = s by omega]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_sshiftRight, last,
    BitVec.getLsbD_rotateRight_of_lt hr]
  by_cases k : i < w - r
  · have lt : r + i < w := by omega
    cases x.getLsbD s <;> simp [k, hi, lt, show ¬w ≤ i by omega]
  · have ge : ¬r + i < w := by omega
    cases x.getLsbD s <;> simp [k, hi, ge, show ¬w ≤ i by omega]

/-- SBFM without a rotation extends the sign of the low bits. -/
theorem signedLow {w : Nat} (x top : BitVec w) (s : Nat) (hs : s < w)
    (h : top = BitVec.allOnes w >>> (w - (s + 1))) :
    ((if x.getLsbD s then ~~~top else 0#w) ||| (x.rotateRight 0 &&& top)) =
      (x.setWidth (s + 1)).signExtend w := by
  subst h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_signExtend,
    BitVec.getLsbD_rotateRight_of_lt (by omega), BitVec.msb_eq_getLsbD_last]
  by_cases k : i < s + 1
  · cases e : x.getLsbD s <;>
      simp [k, hi, show w - (s + 1) + i < w by omega, show i < w - 0 by omega]
  · cases e : x.getLsbD s <;> simp [k, hi, e, show ¬w - (s + 1) + i < w by omega]

end CertiFFI.Card.Entry.CallSafety.Scalar
