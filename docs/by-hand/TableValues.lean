/- For proofs by hand (docs/by-hand): how code finds an entry of a table in the program file, from the terms
in Paths.lean to ordinary values. Library only. The examples at the end are lines for Values.lean. -/
module
public import CertiFFI.Card.Entry.CallSafety.LoopScalar
public import CertiFFI.Card.Entry.CallSafety.Table
public import CertiFFI.Card.Entry.CallSafety.TransferOps
public import CertiFFI.Card.Walk.OpStepLoadReg
public import CertiFFI.Card.Walk.WordResult

@[expose] public section

open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
namespace TableValues
variable {g g' : Vector (BitVec 64) 31}

/-- `and xD, xN, #mask`. `same` is a statement about numbers only: `by decide +kernel`. -/
theorem maskValue (g : Vector (BitVec 64) 31) (n : BitVec 1) (immr imms : BitVec 6) (rn rd : BitVec 5) (mask : BitVec 64) (hn : rn.toNat < 31)
    (ok : (LogicalImm.masks (⟨1, n, immr, imms, rn, rd⟩ : MaskImmediate.Fields)).isSome = true)
    (same : ((LogicalImm.masks (⟨1, n, immr, imms, rn, rd⟩ : MaskImmediate.Fields)).get ok).1.toNat = mask.toNat) :
    Sail.BitVec.zeroExtend (KitL1.logicalImmG .LogicalOp_AND rn
      ((LogicalImm.masks (⟨1, n, immr, imms, rn, rd⟩ : MaskImmediate.Fields)).get ok).1 g) 64 = g[rn.toNat] &&& mask := by
  have step (m : BitVec 64) : Sail.BitVec.zeroExtend (KitL1.logicalImmG .LogicalOp_AND rn m g) 64 = KitL1.rd64G rn g &&& m :=
    BitVec.setWidth_eq _
  exact ((congrArg (fun m : BitVec 64 => Sail.BitVec.zeroExtend (KitL1.logicalImmG .LogicalOp_AND rn m g) 64) (BitVec.eq_of_toNat_eq same)).trans (step mask)).trans
    (congrArg (· &&& mask) (WordResult.read64 g rn hn))

/-- `adrp xD, page`: the 4096-byte page in which the instruction stands, plus the distance in the instruction. No register is read.
`file` is a statement about numbers only: `by decide +kernel`. -/
theorem pageValue (g : Vector (BitVec 64) 31) (F : AddressRelative.Adrp.Fields) (pc sp : BitVec 64) {page : BitVec 64}
    (file : KitL1.pageOf pc + AddressRelative.displacement true (AddressRelative.Adrp.operands F) = page) :
    KitL1.addrRelU true (AddressRelative.Adrp.operands F) (snapRegs pc g sp 0#4) = page := file

/-- `add xD, xN, #low` when xN holds the page: the address. -/
theorem lowValue (pc sp : BitVec 64) (rd rn : BitVec 5) (low : BitVec 12) {page place : BitVec 64} (hn : rn.toNat < 31)
    (there : g[rn.toNat] = page) (file : page + low.setWidth 64 = place) :
    (KitL1.addSubImmU false ⟨1, rd, rn, low, 0⟩ (snapRegs pc g sp 0#4)).1 = place := by
  rw [Transfer.addImm _ _ _ _ _ _ hn, there]
  exact file

/-- The address of `ldr wT, [xB, xI, lsl #sh]` when xB holds the table and xI the index: entry `index`, with entries of 2^sh bytes. -/
theorem entryAddress (sp : BitVec 64) (rb ri : BitVec 5) (sh : Nat) {place index : BitVec 64} (hb : rb.toNat < 31) (hi : ri.toNat < 31) (hs : sh ≤ 3)
    (base : g[rb.toNat] = place) (at' : g[ri.toNat] = index) :
    baseOf g sp rb + regOffsetG ri 3 sh g = Table.addr place (2 ^ sh) index.toNat := by
  unfold baseOf regOffsetG
  rw [if_neg (by omega), WordResult.read64 g rb hb, WordResult.read64 g ri hi, base, at']
  exact Table.uxtx_addr place index sh hs

/-- The same for `[xB, wI, uxtw #sh]`: only the lower 32 bits of xI count. -/
theorem entryAddressW (sp : BitVec 64) (rb ri : BitVec 5) (sh : Nat) {place index : BitVec 64} (hb : rb.toNat < 31) (hi : ri.toNat < 31) (hs : sh ≤ 3)
    (base : g[rb.toNat] = place) (at' : g[ri.toNat] = index) :
    baseOf g sp rb + regOffsetG ri 2 sh g = Table.addr place (2 ^ sh) (index.setWidth 32).toNat := by
  unfold baseOf regOffsetG
  rw [if_neg (by omega), WordResult.read64 g rb hb, WordResult.read64 g ri hi, base, at']
  exact Table.uxtw_addr place index sh hs

/-- The code masks a loaded 32-bit number in a 64-bit register, the model masks the number itself. -/
theorem wideMask (x m : BitVec 32) : (x.setWidth 64 &&& m.setWidth 64).toNat = (x &&& m).toNat := by
  rw [← BitVec.setWidth_and, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (x &&& m).isLt (by decide))

/-! ## Lines for Values.lean -/
variable (g : Vector (BitVec 64) 31) (sp : BitVec 64)
-- and x0, x0, #15   and   and x5, x7, #0xff
example : Sail.BitVec.zeroExtend (KitL1.logicalImmG .LogicalOp_AND 0#5
    ((LogicalImm.masks (⟨1, 1, 0, 3, 0, 0⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 g) 64 = g[0] &&& 15#64 :=
  maskValue g 1 0 3 0 0 15#64 (by decide) _ (by decide +kernel)
example : Sail.BitVec.zeroExtend (KitL1.logicalImmG .LogicalOp_AND 7#5
    ((LogicalImm.masks (⟨1, 1, 0, 7, 7, 5⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 g) 64 = g[7] &&& 0xff#64 :=
  maskValue g 1 0 7 7 5 0xff#64 (by decide) _ (by decide +kernel)
-- adrp x1 at 0x10000184, page 0x10000000   and   adrp x9 at 0x10000184, two pages on
example : KitL1.addrRelU true (AddressRelative.Adrp.operands ⟨0, 0, 1⟩) (snapRegs 0x10000184#64 g sp 0#4) = 0x10000000#64 :=
  pageValue g _ _ _ (by decide +kernel)
example : KitL1.addrRelU true (AddressRelative.Adrp.operands ⟨2, 0, 9⟩) (snapRegs 0x10000184#64 g sp 0#4) = 0x10002000#64 :=
  pageValue g _ _ _ (by decide +kernel)
-- then add x1, x1, #688
example (h : g[1] = 0x10000000#64) : (KitL1.addSubImmU false ⟨1, 1, 1, 688, 0⟩ (snapRegs 0x10000188#64 g sp 0#4)).1 = 0x100002b0#64 :=
  lowValue _ _ 1 1 688 (by decide) h (by decide)
-- then ldr w0, [x1, x0, lsl #2]
example (h1 : g[1] = 0x100002b0#64) (h0 : g[0] = 5#64) : baseOf g sp 1 + regOffsetG 0 3 2 g = Table.addr 0x100002b0#64 4 5 :=
  entryAddress sp 1 0 2 (by decide) (by decide) (by decide) h1 h0
end TableValues
#print axioms TableValues.maskValue
#print axioms TableValues.pageValue
#print axioms TableValues.lowValue
#print axioms TableValues.entryAddress
#print axioms TableValues.entryAddressW
#print axioms TableValues.wideMask
