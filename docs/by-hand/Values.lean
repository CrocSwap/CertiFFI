import CertiFFI.Card.Entry.CallSafety.CompareValue
import CertiFFI.Card.Entry.CallSafety.LoopScalar
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.VersionSnapshots
import CertiFFI.Card.Entry.CallSafety.StructRead

/-! From the terms in Paths.lean to ordinary values. One example for each kind of instruction, on the left the term as the
generator writes it. Change the register numbers, keep the proof. All of this is for 64-bit registers. -/
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
variable (g : Vector (BitVec 64) 31) (pc sp : BitVec 64)

-- add x0, x1, x2
example : (AddSubShift.result false false ⟨1, 0, 2, 0, 1, 0⟩ (KitL1.onGpr g)).1 = g[1] + g[2] := by
  rw [Scalar.addLslX _ _ _ _ _ (by decide) (by decide)]; exact congrArg _ (BitVec.shiftLeft_zero _)
-- add x0, x1, x2, lsl #3
example : (AddSubShift.result false false ⟨1, 0, 2, 3, 1, 0⟩ (KitL1.onGpr g)).1 = g[1] + g[2] <<< 3 :=
  Scalar.addLslX _ _ _ _ _ (by decide) (by decide)
-- sub x0, x1, x2
example : (AddSubShift.result false true ⟨1, 0, 2, 0, 1, 0⟩ (KitL1.onGpr g)).1 = g[1] - g[2] :=
  Scalar.subRegX _ _ _ _ (by decide) (by decide)
-- add x0, x1, #5   and   sub x0, x1, #5 (also subs)
example : (KitL1.addSubImmU false ⟨1, 0, 1, 5, 0⟩ (snapRegs pc g sp 0#4)).1 = g[1] + 5 :=
  Transfer.addImm _ _ _ _ _ _ (by decide)
example : (KitL1.addSubImmU true ⟨1, 0, 1, 5, 0⟩ (snapRegs pc g sp 0#4)).1 = g[1] - 5 :=
  Scalar.subX _ _ _ _ _ _ (by decide)
-- mul x0, x1, x2   and   madd x0, x1, x2, x3 (that is x3 + x1 * x2)
example : mulVal (Multiply.Madd.op ⟨1, 2, 31, 1, 0⟩) (Multiply.Madd.operands ⟨1, 2, 31, 1, 0⟩) g = g[1] * g[2] :=
  Scalar.mulX _ _ _ _ (by decide) (by decide)
example : mulVal (Multiply.Madd.op ⟨1, 2, 3, 1, 0⟩) (Multiply.Madd.operands ⟨1, 2, 3, 1, 0⟩) g = g[3] + g[1] * g[2] :=
  Scalar.maddX _ _ _ _ _ (by decide) (by decide) (by decide)
-- and, orr, eor x0, x1, x2
example : (LogicalShift.result .LogicalOp_AND false (LogicalShift.And.operands ⟨1, 0, 2, 0, 1, 0⟩) (KitL1.onGpr g)).1 =
    g[1] &&& g[2] := Scalar.andX _ _ _ _ (by decide) (by decide)
example : (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands ⟨1, 0, 2, 0, 1, 0⟩) (KitL1.onGpr g)).1 =
    g[1] ||| g[2] := Scalar.orX _ _ _ _ (by decide) (by decide)
example : (LogicalShift.result .LogicalOp_EOR false (LogicalShift.Eor.operands ⟨1, 0, 2, 0, 1, 0⟩) (KitL1.onGpr g)).1 =
    g[1] ^^^ g[2] := Scalar.xorX _ _ _ _ (by decide) (by decide)
-- mov x0, x1   and   mov x0, #5
example : (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands ⟨1, 0, 1, 0, 31, 0⟩) (KitL1.onGpr g)).1 =
    g[1] := Transfer.copyX _ _ _ (by decide)
example : KitL1.moveWideG .MoveWideOp_Z ⟨1, 0, 5, 0⟩ g = 5#64 := by
  change KitL1.moveWideG .MoveWideOp_Z ⟨1, 0, 5, 0⟩ (Vector.replicate 31 0) = _; decide +kernel
-- a value loaded with ldr x, and with ldr w (the upper 32 bits become 0)
example (d : BitVec 64) : LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth d) = d := Transfer.loadX _
example (d : BitVec 32) : LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth d) = d.setWidth 64 := Transfer.loadW _ (by decide)
-- the value that str x1 stores
example : IsaWitness.Forms.Impl.LdstKit.storeData 64 1 (KitL1.onGpr g) = g[1] := Versions.storeReg _ _ (by decide)
-- flags: cmp x1, #7 (also subs)   and   cmp x1, x2
example : (KitL1.addSubImmU true ⟨1, 31, 1, 7, 0⟩ (snapRegs pc g sp 0#4)).2 = FlagValue.arithmetic true g[1] 7#64 := rfl
example : (AddSubShift.result true true ⟨1, 0, 2, 0, 1, 31⟩ (KitL1.onGpr g)).2 = FlagValue.arithmetic true g[1] g[2] := by
  change (ArmFull.Functions.AddWithCarry (KitL1.rd64G 1 g) (AddSubImm.opnd2 true (KitL1.rd64G 2 g <<< (0 : Nat)))
    (AddSubImm.cin true)).2 = _
  rw [BitVec.shiftLeft_zero, WordResult.read64 g 1 (by decide), WordResult.read64 g 2 (by decide)]
  rfl
-- conditions after cmp a, b: eq ne hs lo hi ls ge lt gt le are CompareValue.sub_eq, sub_ne, ..., sub_le
example (a b : BitVec 64) : condHolds 1#4 (FlagValue.arithmetic true a b) = decide (a ≠ b) := CompareValue.sub_ne (.inr rfl) a b
example (a b : BitVec 64) : condHolds 3#4 (FlagValue.arithmetic true a b) = decide (a < b) := CompareValue.sub_lo (.inr rfl) a b
example (a b : BitVec 64) : condHolds 11#4 (FlagValue.arithmetic true a b) = decide (a.toInt < b.toInt) :=
  CompareValue.sub_lt (.inr rfl) a b
-- the test of cbz x1 (Paths.lean writes `= true` for the branch taken, `= false` for not taken)
example : cbzIsZero 1 1 g = decide (g[1] = 0#64) := CompareValue.cbzX _ 1 (by decide) rfl
-- csel x0, x1, x2, lo, when the flags `fl` say p
example (fl : BitVec 4) (p : Prop) [Decidable p] (h : condHolds 3#4 fl = decide p) :
    KitL1.selectU false false ⟨true, 3, 1, 2, 0, 0⟩ (snapRegs pc g sp fl) = if p then g[1] else g[2] := by
  rw [FlagValue.select_eq]; exact CompareValue.cselX h _ _
-- which register: the one just written, or another one
example (x : BitVec 64) : (g.setIfInBounds 1 x)[1] = x := Scalar.written _ (by decide) rfl _
example (x : BitVec 64) : (g.setIfInBounds 1 x)[2] = g[2] := Scalar.kept _ (by decide) (by decide) _
