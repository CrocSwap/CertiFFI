/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeTable
public import CertiFFI.Card.Walk.Control
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeFlags
public import CertiFFI.Card.Walk.MemoryDecode
public import CertiFFI.Card.Walk.Decode
public import CertiFFI.Card.Walk.Thread
public import CertiFFI.Card.Walk.Terminal
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeSetup
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.StepsMf
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.AluFields

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open SvebM1b KitL1 S3RebuildCfg CycleKeepsUserSplitPL
namespace FreeSite
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
variable {r : LaunchRecord} {P : VA → Prop} {e : FreeObj.Ent} {k : LinuxK} {s : State}

open IsaWitness.Forms.Impl
private theorem lsrW8_val (g : Vector (BitVec 64) 31) (x : BitVec 32) (h9 : g[9] = x.setWidth 64) :
    KitL1.bitfieldG false true FreeObj.lsrW8 FreeObj.lsrW8W FreeObj.lsrW8T g = (x >>> 24).setWidth 64 := by
  have hw : FreeObj.lsrW8W = (0xffffffff#32 : BitVec 32) := DecRefV2.bv_eq_kernel _ _ (by decide +kernel)
  have ht : FreeObj.lsrW8T = (0xff#32 : BitVec 32) := DecRefV2.bv_eq_kernel _ _ (by decide +kernel)
  unfold KitL1.bitfieldG; rw [hw, ht]
  unfold KitL1.operandG Forms.Bitfield.result FreeObj.lsrW8
  simp only [KitL1.onGpr, IsaWitness.Forms.Impl.Forms.LogicalImm.operand,
    IsaWitness.Forms.Impl.Forms.LogicalImm.width,
    IsaWitness.Forms.Impl.Forms.AddSubShift.rd32,
    show (0#1 = 1#1) = False by decide, show (32 = 64) = False by decide,
    show (9#5).toNat = 9 from rfl, show (24#6).toNat = 24 from rfl,
    show (9 = 31) = False by decide, show (24 == 0) = false by decide,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
    Vector.getElem?_eq_getElem (by decide : 9 < 31), Option.getD_some, h9,
    ArmFull.Functions.ROR, Sail.BitVec.castWidth, Sail.BitVec.length,
    show Nat.mod 24 32 = 24 from rfl]
  clear hw ht h9 g
  apply congrArg (BitVec.setWidth 64)
  rw [show BitVec.extractLsb 31 0 (BitVec.setWidth 64 x) = x by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]]
  change (0#32 &&& ~~~0xff#32 |||
      (0#32 &&& ~~~0xffffffff#32 ||| (x >>> 24 ||| x <<< 8) &&& 0xffffffff#32) &&& 0xff#32) =
    x >>> 24
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_not,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, Bool.false_and, Bool.false_or]
  have hff : (0xffffffff#32).getLsbD i = true := by
    have : (0xffffffff#32).toNat = 2 ^ 32 - 1 := rfl
    rw [BitVec.getLsbD, this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  have hmask : (0xff#32).getLsbD i = decide (i < 8) := by
    have : (0xff#32).toNat = 2 ^ 8 - 1 := rfl
    rw [BitVec.getLsbD, this, Nat.testBit_two_pow_sub_one]
  rw [hff, hmask, Bool.and_true]
  by_cases hsmall : i < 8
  · simp [hsmall]
  · simp [hsmall, BitVec.getLsbD_of_ge x (24 + i) (by omega)]


theorem step1 (x : XF r P e k s) : (freeTable e).Block s 1 1 := by
  walk_reg x.valid
  · exact pcAdd (by decide) (by decide +kernel)
  · erw [lsrW8_val (e.gAt 1) e.hi (x9At1 e)]
    rfl
  · intro v _
    exact FreeObj.Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem step10 (x : XF r P e k s) : (freeTable e).Block s 10 1 := by
  walk_reg x.valid
  · exact pcAdd (by decide) (by decide +kernel)
  · erw [DecRefV2.lsrX9_val (e.gAt 10) e.a (x0At10 e)]
    rfl
  · intro v _
    exact FreeObj.Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem step11 (x : XF r P e k s) : (freeTable e).Block s 11 1 := by
  walk_reg x.valid
  · exact pcAdd (by decide) (by decide +kernel)
  · erw [DecRefV2.ubfxX10_val (e.gAt 11) e.a (x0At11 e)]
    rfl
  · intro v _
    exact FreeObj.Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end FreeSite
end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
