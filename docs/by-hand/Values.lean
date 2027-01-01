module
public import CertiFFI.Card.Entry.CallSafety.CompareValue
public import CertiFFI.Card.Entry.CallSafety.LoopScalar
public import CertiFFI.Card.Entry.CallSafety.TransferOps
public import CertiFFI.Card.Entry.CallSafety.VersionSnapshots
public import CertiFFI.Card.Entry.CallSafety.StructRead
public import CertiFFI.Card.Entry.CallSafety.MemoryValues

/-! From the terms in Paths.lean to ordinary values. One example for each kind of instruction, on the left the term as the
generator writes it. Change the register numbers, keep the proof. First 64-bit registers, then 32-bit registers and halfword loads. -/

@[expose] public section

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
-- movk x0, #c: at the 32-bit registers below, with `Values32.movkX`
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

/-! ## 32-bit registers and halfword loads

A 32-bit instruction reads the low 32 bits (`g[r].setWidth 32`), computes in `BitVec 32`, and clears the upper
32 bits (`(...).setWidth 64`). Copy the theorems in `Values32` that your proof needs into `Proof.lean`.
For a later step `afterK`, first instantiate the line as a small helper for arbitrary `g` (and `fl`),
then apply it to `(afterK image t).g` — that keeps `g[0]` syntactic and avoids unfolding earlier steps.
Use `Option.getD_some` (not `rfl`/`change`) to unwrap `(afterK image t).fl.getD 0#4` after `ccmp`,
and `refine congrArg (g.setIfInBounds k) ?_` instead of `congr 1` on nested step terms. -/

namespace Values32

/-- Reading a 32-bit register takes the low 32 bits of the 64-bit register. -/
theorem read32 (g : Vector (BitVec 64) 31) (r : BitVec 5) (hr : r.toNat < 31) :
    KitL1.rd32G r g = g[r.toNat].setWidth 32 := by
  rw [WordResult.read g r hr]
  exact (BitVec.setWidth_eq_extractLsb' (by decide)).symm

/-- `add wD, wN, wM{, lsl #k}` (with `s = true`, also `adds`). -/
theorem addLslW (g : Vector (BitVec 64) 31) (s : Bool) (rm rn rd : BitVec 5) (k : BitVec 6)
    (hm : rm.toNat < 31) (hn : rn.toNat < 31) :
    (AddSubShift.result s false ⟨0, 0, rm, k, rn, rd⟩ (KitL1.onGpr g)).1 =
      (g[rn.toNat].setWidth 32 + (g[rm.toNat].setWidth 32 <<< k.toNat)).setWidth 64 := by
  change (ArmFull.Functions.AddWithCarry (KitL1.rd32G rn g)
    (AddSubImm.opnd2 false (KitL1.rd32G rm g <<< k.toNat)) (AddSubImm.cin false)).1.setWidth 64 = _
  rw [KitL1.awc_add32, read32 g rn hn, read32 g rm hm]

/-- `add wD, wN, wM` (with `s = true`, also `adds`). -/
theorem addRegW (g : Vector (BitVec 64) 31) (s : Bool) (rm rn rd : BitVec 5)
    (hm : rm.toNat < 31) (hn : rn.toNat < 31) :
    (AddSubShift.result s false ⟨0, 0, rm, 0, rn, rd⟩ (KitL1.onGpr g)).1 =
      (g[rn.toNat].setWidth 32 + g[rm.toNat].setWidth 32).setWidth 64 := by
  simpa using addLslW g s rm rn rd 0 hm hn

/-- `sub wD, wN, wM{, lsl #k}` (with `s = true`, also `subs`). -/
theorem subLslW (g : Vector (BitVec 64) 31) (s : Bool) (rm rn rd : BitVec 5) (k : BitVec 6)
    (hm : rm.toNat < 31) (hn : rn.toNat < 31) :
    (AddSubShift.result s true ⟨0, 0, rm, k, rn, rd⟩ (KitL1.onGpr g)).1 =
      (g[rn.toNat].setWidth 32 - (g[rm.toNat].setWidth 32 <<< k.toNat)).setWidth 64 := by
  change (ArmFull.Functions.AddWithCarry (KitL1.rd32G rn g)
    (AddSubImm.opnd2 true (KitL1.rd32G rm g <<< k.toNat)) (AddSubImm.cin true)).1.setWidth 64 = _
  rw [KitL1.awc_sub32, read32 g rn hn, read32 g rm hm]

/-- `sub wD, wN, wM` (with `s = true`, also `subs`). -/
theorem subRegW (g : Vector (BitVec 64) 31) (s : Bool) (rm rn rd : BitVec 5)
    (hm : rm.toNat < 31) (hn : rn.toNat < 31) :
    (AddSubShift.result s true ⟨0, 0, rm, 0, rn, rd⟩ (KitL1.onGpr g)).1 =
      (g[rn.toNat].setWidth 32 - g[rm.toNat].setWidth 32).setWidth 64 := by
  simpa using subLslW g s rm rn rd 0 hm hn

/-- `add wD, wN, #imm` (also `adds`). -/
theorem addImmW (g : Vector (BitVec 64) 31) (pc sp : BitVec 64) (rd rn : BitVec 5) (imm : BitVec 12)
    (hn : rn.toNat < 31) :
    (KitL1.addSubImmU false ⟨0, rd, rn, imm, 0⟩ (snapRegs pc g sp 0#4)).1 =
      (g[rn.toNat].setWidth 32 + imm.setWidth 32).setWidth 64 := by
  rw [KitL1.addSubImmU_val32 _ _ _ (show (0#1 : BitVec 1) ≠ 1#1 by decide)]
  simp only [KitL1.op64U, dite_eq_left hn]
  rfl

/-- `sub wD, wN, #imm` (also `subs`). -/
theorem subImmW (g : Vector (BitVec 64) 31) (pc sp : BitVec 64) (rd rn : BitVec 5) (imm : BitVec 12)
    (hn : rn.toNat < 31) :
    (KitL1.addSubImmU true ⟨0, rd, rn, imm, 0⟩ (snapRegs pc g sp 0#4)).1 =
      (g[rn.toNat].setWidth 32 - imm.setWidth 32).setWidth 64 := by
  rw [KitL1.addSubImmU_val32 _ _ _ (show (0#1 : BitVec 1) ≠ 1#1 by decide)]
  simp only [KitL1.op64U, dite_eq_left hn]
  rfl

/-- `and wD, wN, wM`. -/
theorem andRegW (g : Vector (BitVec 64) 31) (rm rn rd : BitVec 5)
    (hm : rm.toNat < 31) (hn : rn.toNat < 31) :
    (LogicalShift.result .LogicalOp_AND false (LogicalShift.And.operands ⟨0, 0, rm, 0, rn, rd⟩) (KitL1.onGpr g)).1 =
      (g[rn.toNat].setWidth 32 &&& g[rm.toNat].setWidth 32).setWidth 64 := by
  change (KitL1.rd32G rn g &&& (KitL1.rd32G rm g <<< (0 : Nat))).setWidth 64 = _
  rw [BitVec.shiftLeft_zero, read32 g rn hn, read32 g rm hm]

/-- `and wD, wN, #mask`. `same` is a fact about constants only: `by decide +kernel`. -/
theorem andImmW (g : Vector (BitVec 64) 31) (n : BitVec 1) (immr imms : BitVec 6) (rn rd : BitVec 5)
    (mask : BitVec 32) (hn : rn.toNat < 31)
    (ok : (LogicalImm.masks (⟨0, n, immr, imms, rn, rd⟩ : MaskImmediate.Fields)).isSome = true)
    (same : ((LogicalImm.masks (⟨0, n, immr, imms, rn, rd⟩ : MaskImmediate.Fields)).get ok).1.toNat = mask.toNat) :
    Sail.BitVec.zeroExtend (KitL1.logicalImmG .LogicalOp_AND rn
      ((LogicalImm.masks (⟨0, n, immr, imms, rn, rd⟩ : MaskImmediate.Fields)).get ok).1 g) 64 =
      (g[rn.toNat].setWidth 32 &&& mask).setWidth 64 := by
  have step (m : BitVec 32) :
      Sail.BitVec.zeroExtend (KitL1.logicalImmG .LogicalOp_AND rn m g) 64 =
        (g[rn.toNat].setWidth 32 &&& m).setWidth 64 := by
    have op : KitL1.operandG 32 rn g = g[rn.toNat].setWidth 32 := by
      unfold KitL1.operandG LogicalImm.operand AddSubShift.rd32 AddSubShift.rd64 KitL1.onGpr
      simp [hn, Nat.ne_of_lt hn]
      exact (BitVec.setWidth_eq_extractLsb' (by decide)).symm
    change BitVec.setWidth 64 (KitL1.operandG 32 rn g &&& m) = _
    rw [op]
  exact (congrArg (fun m : BitVec 32 => Sail.BitVec.zeroExtend (KitL1.logicalImmG .LogicalOp_AND rn m g) 64)
    (BitVec.eq_of_toNat_eq same)).trans (step mask)

/-- `movz wD, #imm{, lsl #16}`. `val` is a fact about constants only: `by decide +kernel`. -/
theorem movzW (g : Vector (BitVec 64) 31) (hw : BitVec 2) (imm : BitVec 16) (rd : BitVec 5) {v : BitVec 64}
    (val : KitL1.moveWideG .MoveWideOp_Z ⟨0, hw, imm, rd⟩ (Vector.replicate 31 0) = v) :
    KitL1.moveWideG .MoveWideOp_Z ⟨0, hw, imm, rd⟩ g = v := val

/-- `movn wD, #imm{, lsl #16}` (upper 32 bits are 0). `val` is a fact about constants only: `by decide +kernel`. -/
theorem movnW (g : Vector (BitVec 64) 31) (hw : BitVec 2) (imm : BitVec 16) (rd : BitVec 5) {v : BitVec 64}
    (val : KitL1.moveWideG .MoveWideOp_N ⟨0, hw, imm, rd⟩ (Vector.replicate 31 0) = v) :
    KitL1.moveWideG .MoveWideOp_N ⟨0, hw, imm, rd⟩ g = v := val

/-- Flags of `cmp wN, wM` (`rd = 31`) and `subs wD, wN, wM`. -/
theorem cmpRegW (g : Vector (BitVec 64) 31) (rm rn rd : BitVec 5)
    (hm : rm.toNat < 31) (hn : rn.toNat < 31) :
    (AddSubShift.result true true ⟨0, 0, rm, 0, rn, rd⟩ (KitL1.onGpr g)).2 =
      FlagValue.arithmetic true (g[rn.toNat].setWidth 32) (g[rm.toNat].setWidth 32) := by
  change (ArmFull.Functions.AddWithCarry (KitL1.rd32G rn g)
    (AddSubImm.opnd2 true (KitL1.rd32G rm g <<< (0 : Nat))) (AddSubImm.cin true)).2 = _
  rw [BitVec.shiftLeft_zero, read32 g rn hn, read32 g rm hm]
  rfl

/-- Flags of `cmp wN, #imm` (`rd = 31`) and `subs wD, wN, #imm`. -/
theorem cmpImmW (g : Vector (BitVec 64) 31) (pc sp : BitVec 64) (rd rn : BitVec 5) (imm : BitVec 12)
    (hn : rn.toNat < 31) :
    (KitL1.addSubImmU true ⟨0, rd, rn, imm, 0⟩ (snapRegs pc g sp 0#4)).2 =
      FlagValue.arithmetic true (g[rn.toNat].setWidth 32) (imm.setWidth 32) := by
  change (ArmFull.Functions.AddWithCarry ((KitL1.op64U rn (snapRegs pc g sp 0#4)).setWidth 32)
    (AddSubImm.opnd2 true (AddSubImm.immOf32 imm 0)) (AddSubImm.cin true)).2 = _
  simp only [KitL1.op64U, dite_eq_left hn]
  rfl

/-- `movk xD, #c, lsl #(16 * hw)`: 16 bits are new, the others are those of the old value. Don't use `change` or `rfl` in place of
`unfold`: in a file with `module` that is quick, but `check` may not get through it (slow-proofs.md, cause 7). -/
theorem movkX (g : Vector (BitVec 64) 31) (hw : BitVec 2) (imm : BitVec 16) (rd : BitVec 5) (hr : rd.toNat < 31) :
    KitL1.moveWideG .MoveWideOp_K (⟨1, hw, imm, rd⟩ : MoveWide.Fields) g = MoveWide.moveResult .MoveWideOp_K hw imm g[rd.toNat] := by
  have open_ : KitL1.moveWideG .MoveWideOp_K (⟨1, hw, imm, rd⟩ : MoveWide.Fields) g =
      MoveWide.moveResult .MoveWideOp_K hw imm (KitL1.rd64G rd g) := by
    unfold KitL1.moveWideG
    exact ite_eq_left rfl
  rw [open_, WordResult.read64 g rd hr]

/-- `movk wD, #c, lsl #(16 * hw)`: 16 bits are new, 16 are those of the old value, and the upper 32 bits become 0. Needs `read32`. -/
theorem movkW (g : Vector (BitVec 64) 31) (hw : BitVec 2) (imm : BitVec 16) (rd : BitVec 5) (hr : rd.toNat < 31) :
    KitL1.moveWideG .MoveWideOp_K (⟨0, hw, imm, rd⟩ : MoveWide.Fields) g =
      (MoveWide.moveResult .MoveWideOp_K hw imm (g[rd.toNat].setWidth 32)).setWidth 64 := by
  have open_ : KitL1.moveWideG .MoveWideOp_K (⟨0, hw, imm, rd⟩ : MoveWide.Fields) g =
      Sail.BitVec.zeroExtend (MoveWide.moveResult .MoveWideOp_K hw imm (KitL1.rd32G rd g)) 64 := by
    unfold KitL1.moveWideG
    exact ite_eq_right (show ¬(0#1 = 1#1) by decide)
  rw [open_, read32 g rd hr]
  rfl

end Values32

-- add w0, w1, w2   and   add w0, w1, #5
example : (AddSubShift.result false false (⟨0, 0, 2, 0, 1, 0⟩ : AddSubShift.Fields) (KitL1.onGpr g)).1 =
    (g[1].setWidth 32 + g[2].setWidth 32).setWidth 64 :=
  Values32.addRegW g false 2 1 0 (by decide) (by decide)
example : (KitL1.addSubImmU false (⟨0, 0, 1, 5, 0⟩ : AddSubImm.Fields) (snapRegs pc g sp 0#4)).1 =
    (g[1].setWidth 32 + 5#32).setWidth 64 :=
  Values32.addImmW g pc sp 0 1 5 (by decide)
-- sub w0, w1, w2,   sub w0, w1, w2, lsl #3,   and   sub w0, w1, #5
example : (AddSubShift.result false true (⟨0, 0, 2, 0, 1, 0⟩ : AddSubShift.Fields) (KitL1.onGpr g)).1 =
    (g[1].setWidth 32 - g[2].setWidth 32).setWidth 64 :=
  Values32.subRegW g false 2 1 0 (by decide) (by decide)
example : (AddSubShift.result false true (⟨0, 0, 2, 3, 1, 0⟩ : AddSubShift.Fields) (KitL1.onGpr g)).1 =
    (g[1].setWidth 32 - (g[2].setWidth 32 <<< 3)).setWidth 64 :=
  Values32.subLslW g false 2 1 0 3 (by decide) (by decide)
example : (KitL1.addSubImmU true (⟨0, 0, 1, 5, 0⟩ : AddSubImm.Fields) (snapRegs pc g sp 0#4)).1 =
    (g[1].setWidth 32 - 5#32).setWidth 64 :=
  Values32.subImmW g pc sp 0 1 5 (by decide)
-- subs w1, w0, w1   and   subs w1, w0, #7 (both value `.1` and flags `.2`)
example : (AddSubShift.result true true (⟨0, 0, 1, 0, 0, 1⟩ : AddSubShift.Fields) (KitL1.onGpr g)).1 =
    (g[0].setWidth 32 - g[1].setWidth 32).setWidth 64 :=
  Values32.subRegW g true 1 0 1 (by decide) (by decide)
example : (AddSubShift.result true true (⟨0, 0, 1, 0, 0, 1⟩ : AddSubShift.Fields) (KitL1.onGpr g)).2 =
    FlagValue.arithmetic true (g[0].setWidth 32) (g[1].setWidth 32) :=
  Values32.cmpRegW g 1 0 1 (by decide) (by decide)
example : (KitL1.addSubImmU true (⟨0, 1, 0, 7, 0⟩ : AddSubImm.Fields) (snapRegs pc g sp 0#4)).1 =
    (g[0].setWidth 32 - 7#32).setWidth 64 :=
  Values32.subImmW g pc sp 1 0 7 (by decide)
example : (KitL1.addSubImmU true (⟨0, 1, 0, 7, 0⟩ : AddSubImm.Fields) (snapRegs pc g sp 0#4)).2 =
    FlagValue.arithmetic true (g[0].setWidth 32) 7#32 :=
  Values32.cmpImmW g pc sp 1 0 7 (by decide)
-- and w0, w1, w2   and   and w0, w0, #0xff
example : (LogicalShift.result .LogicalOp_AND false (LogicalShift.And.operands ⟨0, 0, 2, 0, 1, 0⟩) (KitL1.onGpr g)).1 =
    (g[1].setWidth 32 &&& g[2].setWidth 32).setWidth 64 :=
  Values32.andRegW g 2 1 0 (by decide) (by decide)
example : Sail.BitVec.zeroExtend (KitL1.logicalImmG .LogicalOp_AND 0#5
    ((LogicalImm.masks (⟨0, 0, 0, 7, 0, 0⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 g) 64 =
    (g[0].setWidth 32 &&& 0xff#32).setWidth 64 :=
  Values32.andImmW g 0 0 7 0 0 0xff#32 (by decide) (by decide +kernel) (by decide +kernel)
-- movz w0, #0,   movz w0, #42,   movz w0, #0x1234, lsl #16,   and   movn w0, #4 (that is -5 in 32 bits, upper half 0)
example : KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 0, 0⟩ : MoveWide.Fields) g = 0#64 := Scalar.zeroW g 0
example : KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 42, 0⟩ : MoveWide.Fields) g = 42#64 :=
  Values32.movzW g 0 42 0 (by decide +kernel)
example : KitL1.moveWideG .MoveWideOp_Z (⟨0, 1, 4660, 0⟩ : MoveWide.Fields) g = 0x12340000#64 :=
  Values32.movzW g 1 4660 0 (by decide +kernel)
example : KitL1.moveWideG .MoveWideOp_N (⟨0, 0, 4, 0⟩ : MoveWide.Fields) g = (-5#32).setWidth 64 :=
  Values32.movnW g 0 4 0 (by decide +kernel)
example : KitL1.moveWideG .MoveWideOp_N (⟨0, 1, 4660, 0⟩ : MoveWide.Fields) g = (~~~0x12340000#32).setWidth 64 :=
  Values32.movnW g 1 4660 0 (by decide +kernel)
-- movk x0, #0x1234, lsl #48   when the value before is known: 16 bits are new, the others stay
example (h : g[0] = 0x1111222233334444#64) : KitL1.moveWideG .MoveWideOp_K (⟨1, 3, 0x1234, 0⟩ : MoveWide.Fields) g = 0x1234222233334444#64 := by
  rw [Values32.movkX _ _ _ _ (by decide)]; change MoveWide.moveResult _ _ _ g[0] = _; rw [h]; decide +kernel
-- the same when the step before wrote the register: movk x4, #0xfeff after x4 = 0xfefefefefefefefe
example : KitL1.moveWideG .MoveWideOp_K (⟨1, 0, 0xfeff, 4⟩ : MoveWide.Fields) (g.setIfInBounds 4 0xfefefefefefefefe#64) = 0xfefefefefefefeff#64 := by
  rw [Values32.movkX _ _ _ _ (by decide), Scalar.written _ _ (by decide)]; decide +kernel
-- movk w0, #0xabcd, lsl #16   when the value before is known: the upper 32 bits become 0
example (h : g[0] = 0x1111222233334444#64) : KitL1.moveWideG .MoveWideOp_K (⟨0, 1, 0xabcd, 0⟩ : MoveWide.Fields) g = 0xabcd4444#64 := by
  rw [Values32.movkW _ _ _ _ (by decide)]; change (MoveWide.moveResult _ _ _ (g[0].setWidth 32)).setWidth 64 = _; rw [h]; decide +kernel
-- flags: cmp w0, w1   and   cmp w0, #6
example : (AddSubShift.result true true (⟨0, 0, 1, 0, 0, 31⟩ : AddSubShift.Fields) (KitL1.onGpr g)).2 =
    FlagValue.arithmetic true (g[0].setWidth 32) (g[1].setWidth 32) :=
  Values32.cmpRegW g 1 0 31 (by decide) (by decide)
example : (KitL1.addSubImmU true (⟨0, 31, 0, 6, 0⟩ : AddSubImm.Fields) (snapRegs pc g sp 0#4)).2 =
    FlagValue.arithmetic true (g[0].setWidth 32) 6#32 :=
  Values32.cmpImmW g pc sp 31 0 6 (by decide)
-- all ten conditions after 32-bit cmp a, b: eq, ne, hs, lo, hi, ls, ge, lt, gt, le
-- Note: `a < b` on BitVec is unsigned (`a.toNat < b.toNat`); `a.toInt < b.toInt` is signed.
example (a b : BitVec 32) : condHolds 0#4 (FlagValue.arithmetic true a b) = decide (a = b) := CompareValue.sub_eq (.inl rfl) a b
example (a b : BitVec 32) : condHolds 1#4 (FlagValue.arithmetic true a b) = decide (a ≠ b) := CompareValue.sub_ne (.inl rfl) a b
example (a b : BitVec 32) : condHolds 2#4 (FlagValue.arithmetic true a b) = decide (b ≤ a) := CompareValue.sub_hs (.inl rfl) a b
example (a b : BitVec 32) : condHolds 3#4 (FlagValue.arithmetic true a b) = decide (a < b) := CompareValue.sub_lo (.inl rfl) a b
example (a b : BitVec 32) : condHolds 8#4 (FlagValue.arithmetic true a b) = decide (b < a) := CompareValue.sub_hi (.inl rfl) a b
example (a b : BitVec 32) : condHolds 9#4 (FlagValue.arithmetic true a b) = decide (a ≤ b) := CompareValue.sub_ls (.inl rfl) a b
example (a b : BitVec 32) : condHolds 10#4 (FlagValue.arithmetic true a b) = decide (b.toInt ≤ a.toInt) := CompareValue.sub_ge (.inl rfl) a b
example (a b : BitVec 32) : condHolds 11#4 (FlagValue.arithmetic true a b) = decide (a.toInt < b.toInt) := CompareValue.sub_lt (.inl rfl) a b
example (a b : BitVec 32) : condHolds 12#4 (FlagValue.arithmetic true a b) = decide (b.toInt < a.toInt) := CompareValue.sub_gt (.inl rfl) a b
example (a b : BitVec 32) : condHolds 13#4 (FlagValue.arithmetic true a b) = decide (a.toInt ≤ b.toInt) := CompareValue.sub_le (.inl rfl) a b
-- ccmp: register (`&&`), immediate (`&&`), and immediate (`||`)
example (fl : BitVec 4) (p : Prop) [Decidable p] (h : condHolds 3#4 fl = decide p) :
    condHolds 3#4 (compareU false true (Conditional.CcmpReg.operands ⟨0, 2, 3, 1, 2⟩) (snapRegs pc g sp fl)) =
      decide (p ∧ g[1].setWidth 32 < g[2].setWidth 32) := by
  rw [CompareValue.compare_eq]
  exact CompareValue.both h (CompareValue.sub_lo (.inl rfl) _ _) (by decide)
example (fl : BitVec 4) (p : Prop) [Decidable p] (h : condHolds 9#4 fl = decide p) :
    condHolds 9#4 (compareU true true (Conditional.CcmpImm.operands ⟨0, 4, 9, 1, 2⟩) (snapRegs pc g sp fl)) =
      decide (p ∧ g[1].setWidth 32 ≤ 4#32) := by
  rw [CompareValue.compare_eq]
  exact CompareValue.both h (CompareValue.sub_ls (.inl rfl) _ _) (by decide)
example (fl : BitVec 4) (p : Prop) [Decidable p] (h : condHolds 1#4 fl = decide (¬p)) :
    condHolds 0#4 (compareU true true (Conditional.CcmpImm.operands ⟨0, 7, 1, 1, 4⟩) (snapRegs pc g sp fl)) =
      decide (p ∨ g[1].setWidth 32 = 7#32) := by
  rw [CompareValue.compare_eq]
  exact CompareValue.either h (CompareValue.sub_eq (.inl rfl) _ _) (by decide)
-- csinc, cset, cinc (and csel) in 32 bits, when the flags `fl` say `p`
example (fl : BitVec 4) (p : Prop) [Decidable p] (h : condHolds 3#4 fl = decide p) :
    KitL1.selectU true false (Conditional.Csinc.operands ⟨0, 2, 3, 1, 0⟩) (snapRegs pc g sp fl) =
      (if p then g[1].setWidth 32 else g[2].setWidth 32 + 1).setWidth 64 := by
  rw [FlagValue.select_eq]; exact CompareValue.csincW h _ _
example (fl : BitVec 4) (p : Prop) [Decidable p] (h : condHolds 3#4 fl = decide p) :
    KitL1.selectU true false (Conditional.Csinc.operands ⟨0, 31, 2, 31, 0⟩) (snapRegs pc g sp fl) =
      if p then 1#64 else 0#64 := by
  rw [FlagValue.select_eq]; exact CompareValue.cset h (by decide) false
example (fl : BitVec 4) (p : Prop) [Decidable p] (h : condHolds 3#4 fl = decide p) :
    KitL1.selectU true false (Conditional.Csinc.operands ⟨0, 0, 2, 0, 0⟩) (snapRegs pc g sp fl) =
      (if p then g[0].setWidth 32 + 1 else g[0].setWidth 32).setWidth 64 := by
  rw [FlagValue.select_eq]; exact CompareValue.cincW h (by decide) _
example (fl : BitVec 4) (p : Prop) [Decidable p] (h : condHolds 3#4 fl = decide p) :
    KitL1.selectU false false (Conditional.Csel.operands ⟨0, 2, 3, 1, 0⟩) (snapRegs pc g sp fl) =
      (if p then g[1].setWidth 32 else g[2].setWidth 32).setWidth 64 := by
  rw [FlagValue.select_eq]; exact CompareValue.cselW h _ _
-- csinv and csetm in 32 bits, when the flags `fl` say `p`
example (fl : BitVec 4) (p : Prop) [Decidable p] (h : condHolds 3#4 fl = decide p) :
    KitL1.selectU false true (Conditional.Csinv.operands ⟨0, 2, 3, 1, 0⟩) (snapRegs pc g sp fl) =
      (if p then g[1].setWidth 32 else ~~~(g[2].setWidth 32)).setWidth 64 := by
  rw [FlagValue.select_eq]; exact CompareValue.csinvW h _ _
example (fl : BitVec 4) (p : Prop) [Decidable p] (h : condHolds 3#4 fl = decide p) :
    KitL1.selectU false true (Conditional.Csinv.operands ⟨0, 31, 2, 31, 0⟩) (snapRegs pc g sp fl) =
      if p then 0xffffffff#64 else 0#64 := by
  rw [FlagValue.select_eq]; exact CompareValue.csetm h (by decide) false
-- halfword loads: ldrh / ldurh (zero-extended), ldrsh into w (sign-extended to 32, upper 32 zero), ldrsh into x (sign-extended to 64)
example (d : BitVec 16) : LdstKit.loadVal 16 32 false (Sail.BitVec.castWidth d) = d.setWidth 64 :=
  Transfer.loadW d (by decide)
example (d : BitVec 16) : LdstKit.loadVal 16 32 true (Sail.BitVec.castWidth d) = (d.signExtend 32).setWidth 64 :=
  Transfer.loadSW d rfl
example (d : BitVec 16) : LdstKit.loadVal 16 64 true (Sail.BitVec.castWidth d) = d.signExtend 64 :=
  Transfer.loadSX d rfl
-- cmp writes register 31 (`wzr`), which changes no register
example (x : BitVec 64) : g.setIfInBounds 31 x = g := Claim.Memory.set31 g x
-- narrowing a widened 32-bit result back to 32 bits (for the next instruction, or for `Claim.arg 32` / `Claim.reg 32`)
example (x : BitVec 64) : x.extractLsb' 0 32 = x.setWidth 32 := CompareValue.lowWord x
example (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := Claim.Memory.narrow32 x
example (d : BitVec 16) : (d.setWidth 64).setWidth 32 = d.setWidth 32 := BitVec.setWidth_setWidth_of_le d (by decide)
example (x : BitVec 32) : (x.setWidth 64).extractLsb' 0 32 = x := WordResult.low_widen x
