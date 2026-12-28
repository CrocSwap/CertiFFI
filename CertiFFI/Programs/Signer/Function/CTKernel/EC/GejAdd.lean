/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Values
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.BlockGlue
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.CallChains
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtGejAddBlocks

/-!
# Binary→Math Functional Proof: `ct_gej_add` (152 words)

Proves that the compiled AArch64 code of `ct_gej_add` (`CtGejAddBlocks.block0..block31`,
31 linked `bl` sites: 27 FE calls (`sqr`×4, `mul`×13, `sub`×6, `isZero`×4), 1 `ct_gej_double`,
3 `ct_gej_cmov`, 96-byte struct copy to `rPtr` in block 31, and `ret` at index 151) inhabits
`GejAddCalleeContract` (supporting arbitrary aliasing among `rPtr`, `aPtr`, `bPtr`) with
stack depth `672 + gejAddCalleeStack`.

Standard 3 axioms only.
-/

open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC

open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open CertiFFI.Math.Limbs4
open CertiFFI.Math.WeierstrassJac
open CertiFFI.Programs.Signer.Function.CTKernel.FE
open CertiFFI.Programs.Signer.Function.CTKernel.EC.Secp256k1Table
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtGejAdd
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtGejAddBlocks
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser

set_option autoImplicit false
set_option maxHeartbeats 1500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-! ## Public `ct_gej_add` Callee Contract, Sites, & 672-Byte Frame Layout -/

/-- `ct_gej_add(gej_t *r, const gej_t *a, const gej_t *b)` contract in terms of `affAdd`,
requiring and preserving canonical Jacobian coordinates (`GejCanonical`). -/
def GejAddCalleeContract (E : Env) (gejAddPC : BitVec 64) [FL : FieldLaw Fp]
    (stackDepth : Nat) (Pre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop) : Prop :=
  ∀ (s0 : State) (retPC rPtr aPtr bPtr : BitVec 64) (a b : GejVal) (P : BitVec 64 → Prop),
    GejCanonical a → GejCanonical b →
    (∀ va, P va → Untagged va) →
    (∀ va, P va → ¬ InRange rPtr 96 va) →
    (∀ va, P va → ¬ InStackScratch s0.regs.SP_EL0 stackDepth va) →
    Contract E gejAddPC retPC
      (fun s =>
        s = s0 ∧
        Pre rPtr aPtr bPtr s ∧
        gprAt s 0 = rPtr ∧ gprAt s 1 = aPtr ∧ gprAt s 2 = bPtr ∧
        gprAt s 30 = retPC ∧
        GejMemAt s aPtr a ∧ GejMemAt s bPtr b)
      (fun t =>
        (∃ out : GejVal,
          GejMemAt t rPtr out ∧
          GejCanonical out ∧
          out.toJacPt.toAff = affAdd a.toJacPt.toAff b.toJacPt.toAff) ∧
        CalleeSavedEq s0 t ∧
        MemAgreeOn P s0 t)

/-- The 18 32-byte local scratch slots inside `[sp0 - 672, sp0 - 96)`:
0..2=`dbl`, 3..5=`gen`, 6=`t1`, 7=`v`, 8=`hhh`, 9=`hh`, 10=`rr`, 11=`h`,
12=`s2`, 13=`s1`, 14=`u2`, 15=`u1`, 16=`z2z2`, 17=`z1z1`. -/
def addSlot (sp0 : BitVec 64) (k : Nat) : BitVec 64 :=
  sp0 - 672#64 + BitVec.ofNat 64 (32 * k)

/-- Linked `bl` call sites of `ct_gej_add` (27 FE calls + 1 `ct_gej_double` + 3 `ct_gej_cmov`). -/
structure GejAddSites (E : Env) (base : BitVec 64) (addrs : FeAddrs)
    (gejDoublePC gejCmovPC : BitVec 64) where
  bl13  : BlSite E (pcAt base 13)  addrs.sqr
  bl16  : BlSite E (pcAt base 16)  addrs.sqr
  bl20  : BlSite E (pcAt base 20)  addrs.mul
  bl24  : BlSite E (pcAt base 24)  addrs.mul
  bl28  : BlSite E (pcAt base 28)  addrs.mul
  bl32  : BlSite E (pcAt base 32)  addrs.mul
  bl36  : BlSite E (pcAt base 36)  addrs.mul
  bl40  : BlSite E (pcAt base 40)  addrs.mul
  bl44  : BlSite E (pcAt base 44)  addrs.sub
  bl48  : BlSite E (pcAt base 48)  addrs.sub
  bl50  : BlSite E (pcAt base 50)  addrs.isZero
  bl53  : BlSite E (pcAt base 53)  addrs.isZero
  bl56  : BlSite E (pcAt base 56)  addrs.isZero
  bl59  : BlSite E (pcAt base 59)  addrs.isZero
  bl63  : BlSite E (pcAt base 63)  addrs.sqr
  bl67  : BlSite E (pcAt base 67)  addrs.mul
  bl71  : BlSite E (pcAt base 71)  addrs.mul
  bl75  : BlSite E (pcAt base 75)  addrs.sqr
  bl79  : BlSite E (pcAt base 79)  addrs.sub
  bl83  : BlSite E (pcAt base 83)  addrs.sub
  bl87  : BlSite E (pcAt base 87)  addrs.sub
  bl91  : BlSite E (pcAt base 91)  addrs.sub
  bl95  : BlSite E (pcAt base 95)  addrs.mul
  bl99  : BlSite E (pcAt base 99)  addrs.mul
  bl103 : BlSite E (pcAt base 103) addrs.sub
  bl107 : BlSite E (pcAt base 107) addrs.mul
  bl111 : BlSite E (pcAt base 111) addrs.mul
  bl114 : BlSite E (pcAt base 114) gejDoublePC
  bl123 : BlSite E (pcAt base 123) gejCmovPC
  bl127 : BlSite E (pcAt base 127) gejCmovPC
  bl131 : BlSite E (pcAt base 131) gejCmovPC

/-- Saved callee-save slots in `[sp0 - 96, sp0)`. -/
def AddFrame672Saved (s : State) (sp0 x29 x30 x28 x26 x25 x24 x23 x22 x21 x20 x19 : BitVec 64) : Prop :=
  (∀ j < 16, el0ReadByte? s (sp0 - 96#64 + BitVec.ofNat 64 j) =
    some ((IsaWitness.Release.Export.SvebM1b.pair16 x29 x30).extractLsb' (8 * j) 8)) ∧
  (∀ j < 8, el0ReadByte? s (sp0 - 80#64 + BitVec.ofNat 64 j) =
    some (x28.extractLsb' (8 * j) 8)) ∧
  (∀ j < 16, el0ReadByte? s (sp0 - 64#64 + BitVec.ofNat 64 j) =
    some ((IsaWitness.Release.Export.SvebM1b.pair16 x26 x25).extractLsb' (8 * j) 8)) ∧
  (∀ j < 16, el0ReadByte? s (sp0 - 48#64 + BitVec.ofNat 64 j) =
    some ((IsaWitness.Release.Export.SvebM1b.pair16 x24 x23).extractLsb' (8 * j) 8)) ∧
  (∀ j < 16, el0ReadByte? s (sp0 - 32#64 + BitVec.ofNat 64 j) =
    some ((IsaWitness.Release.Export.SvebM1b.pair16 x22 x21).extractLsb' (8 * j) 8)) ∧
  (∀ j < 16, el0ReadByte? s (sp0 - 16#64 + BitVec.ofNat 64 j) =
    some ((IsaWitness.Release.Export.SvebM1b.pair16 x20 x19).extractLsb' (8 * j) 8))

/-- Maximum callee stack depth across FE callees, `ct_gej_double`, and `ct_gej_cmov`. -/
def gejAddCalleeStack (stacks : FeStacks) (dblStack cmovStack : Nat) : Nat :=
  max stacks.sqr (max stacks.mul (max stacks.sub (max stacks.isZero (max dblStack cmovStack))))

/-- Total-correctness entry precondition for `ct_gej_add` (`672 + gejAddCalleeStack` bytes).
Supports arbitrary aliasing among `rPtr`, `aPtr`, and `bPtr`. -/
structure GejAddPre (E : Env) (stacks : FeStacks) (pres : FePres)
    (dblStack cmovStack : Nat)
    (dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop)
    (rPtr aPtr bPtr : BitVec 64) (s₀ : State) : Prop where
  spAlign : (s₀.regs.SP_EL0 != ArmFull.Functions.Align_bits s₀.regs.SP_EL0 16) = false
  sp96Align : ((s₀.regs.SP_EL0 - 96#64) != ArmFull.Functions.Align_bits (s₀.regs.SP_EL0 - 96#64) 16) = false
  sp672Align : ((s₀.regs.SP_EL0 - 672#64) != ArmFull.Functions.Align_bits (s₀.regs.SP_EL0 - 672#64) 16) = false
  spGe672 : 672 ≤ s₀.regs.SP_EL0.toNat
  spLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55
  wrSave29 : WriteOK E s₀ (s₀.regs.SP_EL0 - 96#64) 16
  alSave29 : Mem.Store.isAligned (s₀.regs.SP_EL0 - 96#64) 16 = true
  wrSave28 : WriteOK E s₀ (s₀.regs.SP_EL0 - 80#64) 8
  alSave28 : Mem.Store.isAligned (s₀.regs.SP_EL0 - 80#64) 8 = true
  wrSave26 : WriteNormalOK E s₀ (s₀.regs.SP_EL0 - 64#64) 16
  alSave26 : Mem.Store.isAligned (s₀.regs.SP_EL0 - 64#64) 8 = true
  wrSave24 : WriteNormalOK E s₀ (s₀.regs.SP_EL0 - 48#64) 16
  alSave24 : Mem.Store.isAligned (s₀.regs.SP_EL0 - 48#64) 8 = true
  wrSave22 : WriteNormalOK E s₀ (s₀.regs.SP_EL0 - 32#64) 16
  alSave22 : Mem.Store.isAligned (s₀.regs.SP_EL0 - 32#64) 8 = true
  wrSave20 : WriteNormalOK E s₀ (s₀.regs.SP_EL0 - 16#64) 16
  alSave20 : Mem.Store.isAligned (s₀.regs.SP_EL0 - 16#64) 8 = true
  frameNormal : ∀ j < 672,
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀)
      (s₀.regs.SP_EL0 - 672#64 + BitVec.ofNat 64 j)
  rLow : rPtr.toNat + 96 ≤ 2 ^ 55
  aLow : aPtr.toNat + 96 ≤ 2 ^ 55
  bLow : bPtr.toNat + 96 ≤ 2 ^ 55
  rWr : ∀ k < 6, WriteNormalOK E s₀ (rPtr + BitVec.ofNat 64 (16 * k)) 16
  rAl : ∀ k < 6, Mem.Store.isAligned (rPtr + BitVec.ofNat 64 (16 * k)) 8 = true
  rDisjFrame : DisjointRange rPtr 96 (s₀.regs.SP_EL0 - 672#64) 672
  aDisjFrame : DisjointRange aPtr 96 (s₀.regs.SP_EL0 - 672#64) 672
  bDisjFrame : DisjointRange bPtr 96 (s₀.regs.SP_EL0 - 672#64) 672
  rDisjScratch : ∀ d ≤ gejAddCalleeStack stacks dblStack cmovStack,
    DisjointRange rPtr 96 (s₀.regs.SP_EL0 - 672#64 - BitVec.ofNat 64 d) d
  aDisjScratch : ∀ d ≤ gejAddCalleeStack stacks dblStack cmovStack,
    DisjointRange aPtr 96 (s₀.regs.SP_EL0 - 672#64 - BitVec.ofNat 64 d) d
  bDisjScratch : ∀ d ≤ gejAddCalleeStack stacks dblStack cmovStack,
    DisjointRange bPtr 96 (s₀.regs.SP_EL0 - 672#64 - BitVec.ofNat 64 d) d
  frameDisjScratch : ∀ d ≤ gejAddCalleeStack stacks dblStack cmovStack,
    DisjointRange (s₀.regs.SP_EL0 - 672#64) 672 (s₀.regs.SP_EL0 - 672#64 - BitVec.ofNat 64 d) d
  fePre : ∀ s, Walks (seeReset s₀) (seeReset s) → (∃ w, E.code (gprAt s 30) w) → s.regs.SP_EL0 = s₀.regs.SP_EL0 - 672#64 →
    (∀ dst src, (∃ k < 18, dst = addSlot s₀.regs.SP_EL0 k) →
      ((∃ k < 18, src = addSlot s₀.regs.SP_EL0 k) ∨ (src = aPtr ∨ src = aPtr + 32#64 ∨ src = aPtr + 64#64) ∨ (src = bPtr ∨ src = bPtr + 32#64 ∨ src = bPtr + 64#64)) →
      pres.sqr dst src s) ∧
    (∀ dst x y, (∃ k < 18, dst = addSlot s₀.regs.SP_EL0 k) →
      ((∃ k < 18, x = addSlot s₀.regs.SP_EL0 k) ∨ (x = aPtr ∨ x = aPtr + 32#64 ∨ x = aPtr + 64#64) ∨ (x = bPtr ∨ x = bPtr + 32#64 ∨ x = bPtr + 64#64)) →
      ((∃ k < 18, y = addSlot s₀.regs.SP_EL0 k) ∨ (y = aPtr ∨ y = aPtr + 32#64 ∨ y = aPtr + 64#64) ∨ (y = bPtr ∨ y = bPtr + 32#64 ∨ y = bPtr + 64#64)) →
      pres.mul dst x y s ∧ pres.sub dst x y s) ∧
    (∀ x, ((∃ k < 18, x = addSlot s₀.regs.SP_EL0 k) ∨ (x = aPtr ∨ x = aPtr + 32#64 ∨ x = aPtr + 64#64) ∨ (x = bPtr ∨ x = bPtr + 32#64 ∨ x = bPtr + 64#64)) →
      pres.isZero x s) ∧
    dblPre (addSlot s₀.regs.SP_EL0 0) aPtr s ∧
    cmovPre (addSlot s₀.regs.SP_EL0 3) (addSlot s₀.regs.SP_EL0 0) s ∧
    cmovPre (addSlot s₀.regs.SP_EL0 3) bPtr s ∧
    cmovPre (addSlot s₀.regs.SP_EL0 3) aPtr s
  retMapped : ∃ retW, E.code (gprAt s₀ 30) retW
  stackSplit : ∀ va, InRange (s₀.regs.SP_EL0 - 672#64) 672 va →
    InStackScratch s₀.regs.SP_EL0 (672 + gejAddCalleeStack stacks dblStack cmovStack) va
  scratchSplit : ∀ d ≤ gejAddCalleeStack stacks dblStack cmovStack, ∀ va,
    InStackScratch (s₀.regs.SP_EL0 - 672#64) d va →
    InStackScratch s₀.regs.SP_EL0 (672 + gejAddCalleeStack stacks dblStack cmovStack) va

/-! ## Top-Level BitVec, Slot, & Instruction Helpers (Zero Inline `bv_omega`!) -/

private theorem add_pcAt_step (base : BitVec 64) (i : Nat) :
    pcAt base i + 4#64 = pcAt base (i + 1) := by
  unfold pcAt; rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem add_sp_add0   (sp0 : BitVec 64) : sp0 - 672#64 + BitVec.ofNat 64 (0 : BitVec 12).toNat   = addSlot sp0 0 := by unfold addSlot; bv_omega
private theorem add_sp_add96  (sp0 : BitVec 64) : sp0 - 672#64 + BitVec.ofNat 64 (96 : BitVec 12).toNat  = addSlot sp0 3 := by unfold addSlot; bv_omega
private theorem add_sp_add192 (sp0 : BitVec 64) : sp0 - 672#64 + BitVec.ofNat 64 (192 : BitVec 12).toNat = addSlot sp0 6 := by unfold addSlot; bv_omega
private theorem add_sp_add224 (sp0 : BitVec 64) : sp0 - 672#64 + BitVec.ofNat 64 (224 : BitVec 12).toNat = addSlot sp0 7 := by unfold addSlot; bv_omega
private theorem add_sp_add256 (sp0 : BitVec 64) : sp0 - 672#64 + BitVec.ofNat 64 (256 : BitVec 12).toNat = addSlot sp0 8 := by unfold addSlot; bv_omega
private theorem add_sp_add288 (sp0 : BitVec 64) : sp0 - 672#64 + BitVec.ofNat 64 (288 : BitVec 12).toNat = addSlot sp0 9 := by unfold addSlot; bv_omega

private theorem add_fp_sub32  (sp0 : BitVec 64) : sp0 - 96#64 - BitVec.ofNat 64 (32 : BitVec 12).toNat  = addSlot sp0 17 := by unfold addSlot; bv_omega
private theorem add_fp_sub64  (sp0 : BitVec 64) : sp0 - 96#64 - BitVec.ofNat 64 (64 : BitVec 12).toNat  = addSlot sp0 16 := by unfold addSlot; bv_omega
private theorem add_fp_sub96  (sp0 : BitVec 64) : sp0 - 96#64 - BitVec.ofNat 64 (96 : BitVec 12).toNat  = addSlot sp0 15 := by unfold addSlot; bv_omega
private theorem add_fp_sub128 (sp0 : BitVec 64) : sp0 - 96#64 - BitVec.ofNat 64 (128 : BitVec 12).toNat = addSlot sp0 14 := by unfold addSlot; bv_omega
private theorem add_fp_sub160 (sp0 : BitVec 64) : sp0 - 96#64 - BitVec.ofNat 64 (160 : BitVec 12).toNat = addSlot sp0 13 := by unfold addSlot; bv_omega
private theorem add_fp_sub192 (sp0 : BitVec 64) : sp0 - 96#64 - BitVec.ofNat 64 (192 : BitVec 12).toNat = addSlot sp0 12 := by unfold addSlot; bv_omega
private theorem add_fp_sub224 (sp0 : BitVec 64) : sp0 - 96#64 - BitVec.ofNat 64 (224 : BitVec 12).toNat = addSlot sp0 11 := by unfold addSlot; bv_omega
private theorem add_fp_sub256 (sp0 : BitVec 64) : sp0 - 96#64 - BitVec.ofNat 64 (256 : BitVec 12).toNat = addSlot sp0 10 := by unfold addSlot; bv_omega

private theorem add_x26_add32 (sp0 : BitVec 64) : addSlot sp0 3 + BitVec.ofNat 64 (32 : BitVec 12).toNat = addSlot sp0 4 := by unfold addSlot; bv_omega
private theorem add_x26_add64 (sp0 : BitVec 64) : addSlot sp0 3 + BitVec.ofNat 64 (64 : BitVec 12).toNat = addSlot sp0 5 := by unfold addSlot; bv_omega
private theorem add_ptr_add32 (p : BitVec 64)   : p + BitVec.ofNat 64 (32 : BitVec 12).toNat = p + 32#64 := by bv_omega
private theorem add_ptr_add64 (p : BitVec 64)   : p + BitVec.ofNat 64 (64 : BitVec 12).toNat = p + 64#64 := by bv_omega

private theorem add_sp_m96_add0 (sp0 : BitVec 64) : sp0 - 96#64 + BitVec.ofNat 64 (0 : BitVec 12).toNat = sp0 - 96#64 := by bv_omega
private theorem add_sp_sub576   (sp0 : BitVec 64) : sp0 - 96#64 - BitVec.ofNat 64 (576 : BitVec 12).toNat = sp0 - 672#64 := by bv_omega
private theorem add_sp_add576   (sp0 : BitVec 64) : sp0 - 672#64 + BitVec.ofNat 64 (576 : BitVec 12).toNat = sp0 - 96#64 := by bv_omega
private theorem add_sp_restore  (sp0 : BitVec 64) : sp0 - 96#64 + 96#64 = sp0 := by bv_omega

private theorem add_sp_m96_p16 (sp0 : BitVec 64) : sp0 - 96#64 + 16#64 = sp0 - 80#64 := by bv_omega
private theorem add_sp_m96_p32 (sp0 : BitVec 64) : sp0 - 96#64 + 32#64 = sp0 - 64#64 := by bv_omega
private theorem add_sp_m96_p48 (sp0 : BitVec 64) : sp0 - 96#64 + 48#64 = sp0 - 48#64 := by bv_omega
private theorem add_sp_m96_p64 (sp0 : BitVec 64) : sp0 - 96#64 + 64#64 = sp0 - 32#64 := by bv_omega
private theorem add_sp_m96_p80 (sp0 : BitVec 64) : sp0 - 96#64 + 80#64 = sp0 - 16#64 := by bv_omega

private theorem add_slot3_16 (sp0 : BitVec 64) : addSlot sp0 3 + 16#64 = sp0 - 672#64 + 112#64 := by unfold addSlot; bv_omega
private theorem add_slot4_0  (sp0 : BitVec 64) : addSlot sp0 3 + 32#64 = sp0 - 672#64 + 128#64 := by unfold addSlot; bv_omega
private theorem add_slot4_16 (sp0 : BitVec 64) : addSlot sp0 3 + 32#64 + 16#64 = sp0 - 672#64 + 144#64 := by unfold addSlot; bv_omega
private theorem add_slot5_0  (sp0 : BitVec 64) : addSlot sp0 3 + 64#64 = sp0 - 672#64 + 160#64 := by unfold addSlot; bv_omega
private theorem add_slot5_16 (sp0 : BitVec 64) : addSlot sp0 3 + 64#64 + 16#64 = sp0 - 672#64 + 176#64 := by unfold addSlot; bv_omega
private theorem add_slot3_0  (sp0 : BitVec 64) : addSlot sp0 3 = sp0 - 672#64 + 96#64 := by unfold addSlot; bv_omega
private theorem add_r32_16   (r : BitVec 64)   : r + 32#64 + 16#64 = r + 48#64 := by bv_omega
private theorem add_r64_16   (r : BitVec 64)   : r + 64#64 + 16#64 = r + 80#64 := by bv_omega
private theorem add_s672_p576 (sp0 : BitVec 64) (off : Nat) :
    sp0 - 672#64 + BitVec.ofNat 64 (576 + off) = sp0 - 96#64 + BitVec.ofNat 64 off := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, show sp0 - 672#64 + 576#64 = sp0 - 96#64 by bv_omega]
private theorem add_sub_add (sp : BitVec 64) (d : Nat) :
    sp - BitVec.ofNat 64 (672 + d) = sp - 672#64 - BitVec.ofNat 64 d := by
  rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = x; bv_omega
private theorem add_sub_add_cancel (sp : BitVec 64) (d : Nat) :
    sp - BitVec.ofNat 64 (672 + d) + BitVec.ofNat 64 d = sp - 672#64 := by
  rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = x; bv_omega

private theorem add_slot_inScratch (sp0 : BitVec 64) {k : Nat} (hk : k < 18) :
    InRange (sp0 - 672#64) 576 (addSlot sp0 k) := ⟨32 * k, by omega, rfl⟩

private theorem add_slot_inFrame (sp0 : BitVec 64) {k : Nat} (hk : k < 18) {q : BitVec 64}
    (hq : InRange (addSlot sp0 k) 32 q) : InRange (sp0 - 672#64) 672 q :=
  inRange_sub (off := 32 * k) (len := 32) (total := 672) (by omega) hq

private theorem add_gej_inFrame (sp0 : BitVec 64) {k : Nat} (hk : k + 3 ≤ 18) {q : BitVec 64}
    (hq : InRange (addSlot sp0 k) 96 q) : InRange (sp0 - 672#64) 672 q :=
  inRange_sub (off := 32 * k) (len := 96) (total := 672) (by omega) hq

private theorem add_slot_disj {sp0 : BitVec 64} (hGe : 672 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    {k1 k2 : Nat} (hk1 : k1 < 18) (hk2 : k2 < 18) (hne : k1 ≠ k2) :
    DisjointRange (addSlot sp0 k1) 32 (addSlot sp0 k2) 32 := by
  have hFrLow : (sp0 - 672#64).toNat + 672 ≤ 2 ^ 55 := by rw [sp_sub_toNat hGe]; omega
  exact range_sub_disj hFrLow (off1 := 32 * k1) (len1 := 32) (off2 := 32 * k2) (len2 := 32)
    (by omega) (by omega) (by omega)

private theorem add_slot_disj_gej {sp0 : BitVec 64} (hGe : 672 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    {k1 k2 : Nat} (hk1 : k1 < 18) (hk2 : k2 + 3 ≤ 18) (hsep : k1 < k2 ∨ k2 + 3 ≤ k1) :
    DisjointRange (addSlot sp0 k1) 32 (addSlot sp0 k2) 96 := by
  have hFrLow : (sp0 - 672#64).toNat + 672 ≤ 2 ^ 55 := by rw [sp_sub_toNat hGe]; omega
  exact range_sub_disj hFrLow (off1 := 32 * k1) (len1 := 32) (off2 := 32 * k2) (len2 := 96)
    (by omega) (by omega) (by omega)

private theorem add_gej_disj_gej {sp0 : BitVec 64} (hGe : 672 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    {k1 k2 : Nat} (hk1 : k1 + 3 ≤ 18) (hk2 : k2 + 3 ≤ 18) (hsep : k1 + 3 ≤ k2 ∨ k2 + 3 ≤ k1) :
    DisjointRange (addSlot sp0 k1) 96 (addSlot sp0 k2) 96 := by
  have hFrLow : (sp0 - 672#64).toNat + 672 ≤ 2 ^ 55 := by rw [sp_sub_toNat hGe]; omega
  exact range_sub_disj hFrLow (off1 := 32 * k1) (len1 := 96) (off2 := 32 * k2) (len2 := 96)
    (by omega) (by omega) (by omega)

private theorem add_slot_low {sp0 : BitVec 64} (hGe : 672 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    {k : Nat} (hk : k < 18) : (addSlot sp0 k).toNat + 32 ≤ 2 ^ 55 := by
  unfold addSlot; have hsub := sp_sub_toNat hGe
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hsub, Nat.mod_eq_of_lt (by omega)]; omega

private theorem add_gej_low {sp0 : BitVec 64} (hGe : 672 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    {k : Nat} (hk : k + 3 ≤ 18) : (addSlot sp0 k).toNat + 96 ≤ 2 ^ 55 := by
  unfold addSlot; have hsub := sp_sub_toNat hGe
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hsub, Nat.mod_eq_of_lt (by omega)]; omega

private theorem add_slot_untagged {sp0 : BitVec 64} (hGe : 672 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    {k : Nat} (hk : k < 18) {va : BitVec 64} (h : InRange (addSlot sp0 k) 32 va) : Untagged va :=
  untagged_of_inRange (add_slot_low hGe hLow hk) h

private theorem add_gej_untagged {sp0 : BitVec 64} (hGe : 672 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    {k : Nat} (hk : k + 3 ≤ 18) {va : BitVec 64} (h : InRange (addSlot sp0 k) 96 va) : Untagged va :=
  untagged_of_inRange (add_gej_low hGe hLow hk) h

private theorem add_ptr_part_low {p : BitVec 64} (hLow : p.toNat + 96 ≤ 2 ^ 55) {off : Nat} (ho : off + 32 ≤ 96) :
    (p + BitVec.ofNat 64 off).toNat + 32 ≤ 2 ^ 55 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

private theorem gejMemAt_of_memAgree_all {s t : State} {ptr : BitVec 64} {v : GejVal}
    {P : BitVec 64 → Prop} (hg : GejMemAt s ptr v) (hag : MemAgreeOn P s t)
    (hin : ∀ va, InRange ptr 96 va → P va) : GejMemAt t ptr v :=
  ⟨feMemAt_of_memAgree_all hg.1 hag (fun _ h => hin _ (inRange_sub (off := 0) (len := 32) (total := 96) (by omega) (by simpa using h))),
   feMemAt_of_memAgree_all hg.2.1 hag (fun _ h => hin _ (inRange_sub (off := 32) (len := 32) (total := 96) (by omega) h)),
   feMemAt_of_memAgree_all hg.2.2 hag (fun _ h => hin _ (inRange_sub (off := 64) (len := 32) (total := 96) (by omega) h))⟩

private theorem gejCanonical_cmov {u v : GejVal} {flag : BitVec 64}
    (hu : GejCanonical u) (hv : GejCanonical v) : GejCanonical (gejCmovVal u v flag) := by
  unfold gejCmovVal; split <;> assumption

private theorem movz_1_val (g : Vector (BitVec 64) 31) :
    IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 1, 8⟩ : MoveWide.Fields) g = 1#64 := by
  unfold IsaWitness.Release.Export.KitL1.moveWideG MoveWide.moveResult
  have h1 : (⟨0, 0, 1, 8⟩ : MoveWide.Fields).sf = 1#1 ↔ False := by decide
  have h2 : (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_N) = true ↔ False := by decide
  have h3 : (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_K) = true ↔ False := by decide
  simp only [h1, h2, h3, ↓reduceIte]; decide

private theorem subShift_val (g : Vector (BitVec 64) 31) (rm rn rd : BitVec 5)
    (hrm : rm.toNat < 31) (hrn : rn.toNat < 31) :
    (AddSubShift.result false true (⟨1, 0, rm, 0, rn, rd⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      g[rn.toNat] - g[rm.toNat] := by
  have h1 : (AddSubShift.result false true (⟨1, 0, rm, 0, rn, rd⟩ : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      (ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.rd64G rn g) (~~~(IsaWitness.Release.Export.KitL1.rd64G rm g <<< (0 : Nat))) 1#1).1 := rfl
  rw [h1, BitVec.shiftLeft_zero]
  change (ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.rd64G rn g) (AddSubImm.opnd2 true (IsaWitness.Release.Export.KitL1.rd64G rm g)) (AddSubImm.cin true)).1 = _
  rw [IsaWitness.Release.Export.KitL1.awc_sub64]
  simp only [IsaWitness.Release.Export.KitL1.rd64G, ite_eq_right (Nat.ne_of_lt hrn), ite_eq_right (Nat.ne_of_lt hrm),
    Vector.getElem?_eq_getElem hrn, Vector.getElem?_eq_getElem hrm, Option.getD_some]

private theorem is_dbl_reassoc (a_inf b_inf h_zero r_zero : BitVec 64) :
    (h_zero &&& (1#64 - a_inf)) &&& ((1#64 - b_inf) &&& r_zero) =
      h_zero &&& r_zero &&& (1#64 - a_inf) &&& (1#64 - b_inf) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]

/-! ## Opaque `BL` Call Wrappers for `ct_gej_double` and `ct_gej_cmov` -/

private theorem call_gej_double {E : Env} [FL : FieldLaw Fp] (good : E.Safe) (det : CodeDet E.code)
    {callPC pc : BitVec 64} {stk : Nat} {pre : BitVec 64 → BitVec 64 → State → Prop}
    (site : BlSite E callPC pc) (hCallee : GejDoubleCalleeContract E pc stk pre)
    (s₀ s_entry : State) (rPtr aPtr : BitVec 64) (a : GejVal) (P : BitVec 64 → Prop)
    (hW : Walks (seeReset s₀) (seeReset s_entry)) (hALow : aPtr.toNat + 96 ≤ 2 ^ 55)
    (hCA : GejCanonical a)
    (hP_r : ∀ va, P va → ¬ InRange rPtr 96 va)
    (hP_scr : ∀ va, P va → ¬ InStackScratch s_entry.regs.SP_EL0 stk va)
    (hPre : ∀ s_pre, Walks (seeReset s₀) (seeReset s_pre) → (∃ w, E.code (gprAt s_pre 30) w) →
      s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 → pre rPtr aPtr s_pre)
    (h0 : gprAt s_entry 0 = rPtr) (h1 : gprAt s_entry 1 = aPtr) (hA : GejMemAt s_entry aPtr a) :
    Contract E callPC (callPC + 4#64) (fun s => s = s_entry)
      (fun t =>
        Walks (seeReset s₀) (seeReset t) ∧
        (∃ out : GejVal, GejMemAt t rPtr out ∧ GejCanonical out ∧ out.toJacPt = jacDouble a.toJacPt) ∧
        t.regs.SP_EL0 = s_entry.regs.SP_EL0 ∧
        (∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s_entry i) ∧
        MemAgreeOn (fun q => Untagged q ∧ P q) s_entry t) := by
  intro s hAt hsEq; subst s
  have cCall := stepBlCall good det site
    (s₀ := s₀) (g := s_entry.regs.gpr) (sp := s_entry.regs.SP_EL0)
    (fl := none) (V := el0ReadByte? (seeReset s_entry))
    (Q := fun s_pre t =>
      (∃ out : GejVal, GejMemAt t rPtr out ∧ GejCanonical out ∧ out.toJacPt = jacDouble a.toJacPt) ∧
      CalleeSavedEq s_pre t ∧ MemAgreeOn (fun q => Untagged q ∧ P q) s_pre t)
    (fun s_pre hSt_pre => by
      have hsp_pre : s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 := hSt_pre.2.2.1
      have hagree : MemAgreeOn (fun q => Untagged q) s_entry s_pre := by
        intro q hu; rw [el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]
      have hA' := gejMemAt_of_memAgree_all hA hagree (fun va h => untagged_of_inRange hALow h)
      have hc := hCallee s_pre (callPC + 4#64) rPtr aPtr a (fun q => Untagged q ∧ P q) hCA (fun _ h => h.1) (fun va h => hP_r va h.2) (fun va h => by rw [hsp_pre]; exact hP_scr va h.2)
      refine Contract.conseq (fun s' hs' => ?_) hc (fun _ hq => hq)
      subst s'
      refine ⟨rfl, hPre s_pre hSt_pre.1 (by rw [gprAt_of_atState hSt_pre (by decide), Vector.getElem_set_self]; exact site.resume) hsp_pre, ?_, ?_, ?_, hA'⟩
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h0
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h1
      · rw [gprAt_of_atState hSt_pre (by decide)]; simp)
  obtain ⟨nc, t, rc, hAt', s_pre, hSt_pre, ⟨hRes, hCS, hMem⟩, hWt⟩ := cCall s_entry hAt (atState_of_walk hW)
  refine ⟨nc, t, rc, hAt', hWt, hRes, hCS.2.trans hSt_pre.2.2.1, ?_, ?_⟩
  · intro i hlo hhi; have hi : i < 31 := by omega
    have hcs := hCS.1 i hlo (by omega)
    rw [gprAt_of_atState hSt_pre hi, getElem_set_ne _ (by decide) hi (by omega), ← gprAt_eq_getElem hi] at hcs
    exact hcs
  · intro q ⟨hu, hq⟩; rw [hMem q ⟨hu, hq⟩, el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]

private theorem call_gej_cmov {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {callPC pc : BitVec 64} {stk : Nat} {pre : BitVec 64 → BitVec 64 → State → Prop}
    (site : BlSite E callPC pc) (hCallee : GejCmovCalleeContract E pc stk pre)
    (s₀ s_entry : State) (rPtr aPtr flag : BitVec 64) (r a : GejVal) (P : BitVec 64 → Prop)
    (hW : Walks (seeReset s₀) (seeReset s_entry))
    (hRLow : rPtr.toNat + 96 ≤ 2 ^ 55) (hALow : aPtr.toNat + 96 ≤ 2 ^ 55)
    (hP_r : ∀ va, P va → ¬ InRange rPtr 96 va)
    (hP_scr : ∀ va, P va → ¬ InStackScratch s_entry.regs.SP_EL0 stk va)
    (hPre : ∀ s_pre, Walks (seeReset s₀) (seeReset s_pre) → (∃ w, E.code (gprAt s_pre 30) w) →
      s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 → pre rPtr aPtr s_pre)
    (h0 : gprAt s_entry 0 = rPtr) (h1 : gprAt s_entry 1 = aPtr) (h2 : gprAt s_entry 2 = flag)
    (hR : GejMemAt s_entry rPtr r) (hA : GejMemAt s_entry aPtr a) :
    Contract E callPC (callPC + 4#64) (fun s => s = s_entry)
      (fun t =>
        Walks (seeReset s₀) (seeReset t) ∧
        GejMemAt t rPtr (gejCmovVal r a flag) ∧
        t.regs.SP_EL0 = s_entry.regs.SP_EL0 ∧
        (∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s_entry i) ∧
        MemAgreeOn (fun q => Untagged q ∧ P q) s_entry t) := by
  intro s hAt hsEq; subst s
  have cCall := stepBlCall good det site
    (s₀ := s₀) (g := s_entry.regs.gpr) (sp := s_entry.regs.SP_EL0)
    (fl := none) (V := el0ReadByte? (seeReset s_entry))
    (Q := fun s_pre t =>
      GejMemAt t rPtr (gejCmovVal r a flag) ∧ CalleeSavedEq s_pre t ∧ MemAgreeOn (fun q => Untagged q ∧ P q) s_pre t)
    (fun s_pre hSt_pre => by
      have hsp_pre : s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 := hSt_pre.2.2.1
      have hagree : MemAgreeOn (fun q => Untagged q) s_entry s_pre := by
        intro q hu; rw [el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]
      have hR' := gejMemAt_of_memAgree_all hR hagree (fun va h => untagged_of_inRange hRLow h)
      have hA' := gejMemAt_of_memAgree_all hA hagree (fun va h => untagged_of_inRange hALow h)
      have hc := hCallee s_pre (callPC + 4#64) rPtr aPtr flag r a (fun q => Untagged q ∧ P q) (fun _ h => h.1) (fun va h => hP_r va h.2) (fun va h => by rw [hsp_pre]; exact hP_scr va h.2)
      refine Contract.conseq (fun s' hs' => ?_) hc (fun _ hq => hq)
      subst s'
      refine ⟨rfl, hPre s_pre hSt_pre.1 (by rw [gprAt_of_atState hSt_pre (by decide), Vector.getElem_set_self]; exact site.resume) hsp_pre, ?_, ?_, ?_, ?_, hR', hA'⟩
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h0
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h1
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h2
      · rw [gprAt_of_atState hSt_pre (by decide)]; simp)
  obtain ⟨nc, t, rc, hAt', s_pre, hSt_pre, ⟨hRes, hCS, hMem⟩, hWt⟩ := cCall s_entry hAt (atState_of_walk hW)
  refine ⟨nc, t, rc, hAt', hWt, hRes, hCS.2.trans hSt_pre.2.2.1, ?_, ?_⟩
  · intro i hlo hhi; have hi : i < 31 := by omega
    have hcs := hCS.1 i hlo (by omega)
    rw [gprAt_of_atState hSt_pre hi, getElem_set_ne _ (by decide) hi (by omega), ← gprAt_eq_getElem hi] at hcs
    exact hcs
  · intro q ⟨hu, hq⟩; rw [hMem q ⟨hu, hq⟩, el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]

/-! ## Compact Frame Invariant `AddState` Across All 31 Calls -/

private structure AddState (s₀ : State) (rPtr aPtr bPtr : BitVec 64) (s : State) : Prop where
  walk  : Walks (seeReset s₀) (seeReset s)
  sp    : s.regs.SP_EL0 = s₀.regs.SP_EL0 - 672#64
  x19   : gprAt s 19 = rPtr
  x20   : gprAt s 20 = aPtr
  x21   : gprAt s 21 = bPtr
  x29   : gprAt s 29 = s₀.regs.SP_EL0 - 96#64
  frame : AddFrame672Saved s s₀.regs.SP_EL0 (gprAt s₀ 29) (gprAt s₀ 30) (gprAt s₀ 28)
            (gprAt s₀ 26) (gprAt s₀ 25) (gprAt s₀ 24) (gprAt s₀ 23) (gprAt s₀ 22)
            (gprAt s₀ 21) (gprAt s₀ 20) (gprAt s₀ 19)
  cs27  : gprAt s 27 = gprAt s₀ 27

private theorem addFrame_of_memAgree {s₀ s t : State} {P : BitVec 64 → Prop}
    (hFr : AddFrame672Saved s s₀.regs.SP_EL0 (gprAt s₀ 29) (gprAt s₀ 30) (gprAt s₀ 28)
            (gprAt s₀ 26) (gprAt s₀ 25) (gprAt s₀ 24) (gprAt s₀ 23) (gprAt s₀ 22)
            (gprAt s₀ 21) (gprAt s₀ 20) (gprAt s₀ 19))
    (hAg : MemAgreeOn P s t)
    (hIn : ∀ va, InRange (s₀.regs.SP_EL0 - 96#64) 96 va → P va) :
    AddFrame672Saved t s₀.regs.SP_EL0 (gprAt s₀ 29) (gprAt s₀ 30) (gprAt s₀ 28)
      (gprAt s₀ 26) (gprAt s₀ 25) (gprAt s₀ 24) (gprAt s₀ 23) (gprAt s₀ 22)
      (gprAt s₀ 21) (gprAt s₀ 20) (gprAt s₀ 19) := by
  have h1 : ∀ off len, off + len ≤ 96 → ∀ j < len, P (s₀.regs.SP_EL0 - 96#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off len ho j hj; exact hIn _ ⟨off + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [hAg _ (hIn _ ⟨j, by omega, rfl⟩)]; exact hFr.1 j hj
  · rw [hAg _ (by rw [← add_sp_m96_p16]; exact h1 16 8 (by omega) j hj)]; exact hFr.2.1 j hj
  · rw [hAg _ (by rw [← add_sp_m96_p32]; exact h1 32 16 (by omega) j hj)]; exact hFr.2.2.1 j hj
  · rw [hAg _ (by rw [← add_sp_m96_p48]; exact h1 48 16 (by omega) j hj)]; exact hFr.2.2.2.1 j hj
  · rw [hAg _ (by rw [← add_sp_m96_p64]; exact h1 64 16 (by omega) j hj)]; exact hFr.2.2.2.2.1 j hj
  · rw [hAg _ (by rw [← add_sp_m96_p80]; exact h1 80 16 (by omega) j hj)]; exact hFr.2.2.2.2.2 j hj

private theorem add_save_untagged {sp0 : BitVec 64} (hGe : 672 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    {va : BitVec 64} (h : InRange (sp0 - 96#64) 96 va) : Untagged va := by
  have hlow96 : (sp0 - 96#64).toNat + 96 ≤ 2 ^ 55 := by rw [sp_sub_toNat (by omega)]; omega
  exact untagged_of_inRange hlow96 h

private theorem add_save_inFrame (sp0 : BitVec 64) {va : BitVec 64}
    (h : InRange (sp0 - 96#64) 96 va) : InRange (sp0 - 672#64) 672 va := by
  obtain ⟨j, hj, rfl⟩ := h
  refine ⟨576 + j, by omega, ?_⟩
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, show sp0 - 672#64 + 576#64 = sp0 - 96#64 by bv_omega]

private theorem add_save_disj_slot {sp0 : BitVec 64} (hGe : 672 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    {k : Nat} (hk : k < 18) : DisjointRange (addSlot sp0 k) 32 (sp0 - 96#64) 96 := by
  have hFrLow : (sp0 - 672#64).toNat + 672 ≤ 2 ^ 55 := by rw [sp_sub_toNat hGe]; omega
  intro q h1 h2
  have h2' : InRange (sp0 - 672#64 + BitVec.ofNat 64 576) 96 q := by
    rwa [show sp0 - 672#64 + BitVec.ofNat 64 576 = sp0 - 96#64 by bv_omega]
  exact range_sub_disj hFrLow (off1 := 32 * k) (len1 := 32) (off2 := 576) (len2 := 96) (by omega) (by omega) (by omega) q h1 h2'

private theorem add_save_disj_gej {sp0 : BitVec 64} (hGe : 672 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    {k : Nat} (hk : k + 3 ≤ 18) : DisjointRange (addSlot sp0 k) 96 (sp0 - 96#64) 96 := by
  have hFrLow : (sp0 - 672#64).toNat + 672 ≤ 2 ^ 55 := by rw [sp_sub_toNat hGe]; omega
  intro q h1 h2
  have h2' : InRange (sp0 - 672#64 + BitVec.ofNat 64 576) 96 q := by
    rwa [show sp0 - 672#64 + BitVec.ofNat 64 576 = sp0 - 96#64 by bv_omega]
  exact range_sub_disj hFrLow (off1 := 32 * k) (len1 := 96) (off2 := 576) (len2 := 96) (by omega) (by omega) (by omega) q h1 h2'

private theorem addState_step_reg {s₀ s t : State} {rPtr aPtr bPtr : BitVec 64}
    (hSt : AddState s₀ rPtr aPtr bPtr s) (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hW : Walks (seeReset s₀) (seeReset t)) (hSp : t.regs.SP_EL0 = s.regs.SP_EL0)
    (h19 : gprAt t 19 = gprAt s 19) (h20 : gprAt t 20 = gprAt s 20) (h21 : gprAt t 21 = gprAt s 21)
    (h27 : gprAt t 27 = gprAt s 27) (h29 : gprAt t 29 = gprAt s 29)
    (hAg : MemAgreeOn (fun q => Untagged q) s t) :
    AddState s₀ rPtr aPtr bPtr t :=
  ⟨hW, hSp.trans hSt.sp, h19.trans hSt.x19, h20.trans hSt.x20, h21.trans hSt.x21, h29.trans hSt.x29,
   addFrame_of_memAgree hSt.frame hAg (fun _ h => add_save_untagged hGe hLow h),
   h27.trans hSt.cs27⟩

private theorem addState_step_call {s₀ s t : State} {rPtr aPtr bPtr : BitVec 64} {P : BitVec 64 → Prop}
    (hSt : AddState s₀ rPtr aPtr bPtr s) (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hW : Walks (seeReset s₀) (seeReset t)) (hSp : t.regs.SP_EL0 = s.regs.SP_EL0)
    (hCS : ∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i)
    (hAg : MemAgreeOn (fun q => Untagged q ∧ P q) s t)
    (hP_save : ∀ va, InRange (s₀.regs.SP_EL0 - 96#64) 96 va → P va) :
    AddState s₀ rPtr aPtr bPtr t :=
  ⟨hW, hSp.trans hSt.sp, (hCS 19 (by omega) (by omega)).trans hSt.x19,
   (hCS 20 (by omega) (by omega)).trans hSt.x20, (hCS 21 (by omega) (by omega)).trans hSt.x21,
   (hCS 29 (by omega) (by omega)).trans hSt.x29,
   addFrame_of_memAgree hSt.frame hAg (fun _ h => ⟨add_save_untagged hGe hLow h, hP_save _ h⟩),
   (hCS 27 (by omega) (by omega)).trans hSt.cs27⟩


/-! ## Block 0 Summary (`[0 .. 13)`): 672-Byte Frame Prologue & Call-0 Setup -/

private theorem add_b0_stpPre_off : LoadStore.StpPre.offset (⟨1, 116, 30, 31, 29⟩) = (0#64 - 96#64) := by decide
private theorem add_b0_str_off    : LoadStore.StrImmU.offset (⟨1, 2, 31, 28⟩) = 16#64 := by decide
private theorem add_b0_str_dbytes : IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrImmU.dsz (⟨1, 2, 31, 28⟩)) = 8 := by decide
private theorem add_b0_stp3_off   : LoadStore.StpOffset.offset (⟨1, 4, 25, 31, 26⟩) = 32#64 := by decide
private theorem add_b0_stp4_off   : LoadStore.StpOffset.offset (⟨1, 6, 23, 31, 24⟩) = 48#64 := by decide
private theorem add_b0_stp5_off   : LoadStore.StpOffset.offset (⟨1, 8, 21, 31, 22⟩) = 64#64 := by decide
private theorem add_b0_stp6_off   : LoadStore.StpOffset.offset (⟨1, 10, 19, 31, 20⟩) = 80#64 := by decide
private theorem add_sp_m96 (sp0 : BitVec 64) : sp0 + (0#64 - 96#64) = sp0 - 96#64 := by bv_omega

private theorem add_b0_mem (base sp0 : BitVec 64) (g0 : Vector (BitVec 64) 31)
    (fl : Option (BitVec 4)) (V0 : Bytes)
    (hGe : 672 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55) :
    (∀ q, ¬ InRange (sp0 - 96#64) 96 q → b0_V_7 base g0 sp0 fl V0 q = V0 q) ∧
    (∀ j < 16, b0_V_7 base g0 sp0 fl V0 (sp0 - 96#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 g0[29] g0[30]).extractLsb' (8 * j) 8)) ∧
    (∀ j < 8, b0_V_7 base g0 sp0 fl V0 (sp0 - 80#64 + BitVec.ofNat 64 j) =
      some (g0[28].extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b0_V_7 base g0 sp0 fl V0 (sp0 - 64#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 g0[26] g0[25]).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b0_V_7 base g0 sp0 fl V0 (sp0 - 48#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 g0[24] g0[23]).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b0_V_7 base g0 sp0 fl V0 (sp0 - 32#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 g0[22] g0[21]).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b0_V_7 base g0 sp0 fl V0 (sp0 - 16#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 g0[20] g0[19]).extractLsb' (8 * j) 8)) := by
  have hsp1 : b0_sp_1 base g0 sp0 fl V0 = sp0 - 96#64 := by
    unfold b0_sp_1; rw [add_b0_stpPre_off, add_sp_m96]
  have hg3_ne : ∀ {i : Nat} (hi : i < 31), i ≠ 29 → (b0_g_3 base g0 sp0 fl V0)[i] = g0[i] := by
    intro i hi hne; unfold b0_g_3; exact getElem_setIfInBounds_ne _ hi (by omega) _
  generalize hg3 : b0_g_3 base g0 sp0 fl V0 = g3
  rw [hg3] at hg3_ne
  have hlow96 : (sp0 - 96#64).toNat + 96 ≤ 2 ^ 55 := by rw [sp_sub_toNat (by omega)]; omega
  have hsub96 : ∀ {off len : Nat}, off + len ≤ 96 → ∀ q, InRange (sp0 - 96#64 + BitVec.ofNat 64 off) len q → InRange (sp0 - 96#64) 96 q :=
    fun {off len} ho _ h => inRange_sub ho h
  have hV7 : ∀ q, b0_V_7 base g0 sp0 fl V0 q =
      patch (patch (patch (patch (patch (patch V0
        (sp0 - 96#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 g0[29] g0[30]).extractLsb' (8 * j) 8))
        (sp0 - 96#64 + 16#64) 8 (fun j => g0[28].extractLsb' (8 * j) 8))
        (sp0 - 96#64 + 32#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 g0[26] g0[25]).extractLsb' (8 * j) 8))
        (sp0 - 96#64 + 48#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 g0[24] g0[23]).extractLsb' (8 * j) 8))
        (sp0 - 96#64 + 64#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 g0[22] g0[21]).extractLsb' (8 * j) 8))
        (sp0 - 96#64 + 80#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 g0[20] g0[19]).extractLsb' (8 * j) 8) q := by
    intro q
    unfold b0_V_7 b0_V_6 b0_V_5 b0_V_4 b0_V_2 b0_V_1
    simp only [hg3, hsp1, baseOf_sp, add_b0_stpPre_off, add_sp_m96, add_b0_str_off, add_b0_str_dbytes,
               add_b0_stp3_off, add_b0_stp4_off, add_b0_stp5_off, add_b0_stp6_off,
               fun g => storeData_64_onGpr g 29#5 (by decide), fun g => storeData_64_onGpr g 30#5 (by decide),
               fun g => storeData_64_onGpr g 26#5 (by decide),
               fun g => storeData_64_onGpr g 25#5 (by decide), fun g => storeData_64_onGpr g 24#5 (by decide),
               fun g => storeData_64_onGpr g 23#5 (by decide), fun g => storeData_64_onGpr g 22#5 (by decide),
               fun g => storeData_64_onGpr g 21#5 (by decide), fun g => storeData_64_onGpr g 20#5 (by decide),
               fun g => storeData_64_onGpr g 19#5 (by decide), stpLE_eq_pair16]
    have e26 : g3[(26#5).toNat] = g0[26] := hg3_ne (by decide) (by decide)
    have e25 : g3[(25#5).toNat] = g0[25] := hg3_ne (by decide) (by decide)
    have e24 : g3[(24#5).toNat] = g0[24] := hg3_ne (by decide) (by decide)
    have e23 : g3[(23#5).toNat] = g0[23] := hg3_ne (by decide) (by decide)
    have e22 : g3[(22#5).toNat] = g0[22] := hg3_ne (by decide) (by decide)
    have e21 : g3[(21#5).toNat] = g0[21] := hg3_ne (by decide) (by decide)
    have e20 : g3[(20#5).toNat] = g0[20] := hg3_ne (by decide) (by decide)
    have e19 : g3[(19#5).toNat] = g0[19] := hg3_ne (by decide) (by decide)
    simp only [e26, e25, e24, e23, e22, e21, e20, e19]; rfl
  have hD : ∀ {o1 l1 o2 l2 : Nat}, o1 + l1 ≤ 96 → o2 + l2 ≤ 96 → (o1 + l1 ≤ o2 ∨ o2 + l2 ≤ o1) →
      DisjointRange (sp0 - 96#64 + BitVec.ofNat 64 o1) l1 (sp0 - 96#64 + BitVec.ofNat 64 o2) l2 :=
    fun h1 h2 hsep => range_sub_disj hlow96 h1 h2 hsep
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq; rw [hV7 q]
    rw [patch_outside (fun h => hq (hsub96 (off := 80) (len := 16) (by omega) q h)),
        patch_outside (fun h => hq (hsub96 (off := 64) (len := 16) (by omega) q h)),
        patch_outside (fun h => hq (hsub96 (off := 48) (len := 16) (by omega) q h)),
        patch_outside (fun h => hq (hsub96 (off := 32) (len := 16) (by omega) q h)),
        patch_outside (fun h => hq (hsub96 (off := 16) (len := 8) (by omega) q h)),
        patch_outside (fun h => hq (inRange_sub (off := 0) (len := 16) (total := 96) (by omega) (by simpa using h)))]
  · intro j hj; rw [hV7]
    have hin : InRange (sp0 - 96#64 + BitVec.ofNat 64 0) 16 (sp0 - 96#64 + BitVec.ofNat 64 j) := ⟨j, hj, by rw [BitVec.add_zero]⟩
    rw [patch_outside (fun h => hD (o1 := 80) (l1 := 16) (o2 := 0) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 64) (l1 := 16) (o2 := 0) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 48) (l1 := 16) (o2 := 0) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 32) (l1 := 16) (o2 := 0) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 16) (l1 := 8)  (o2 := 0) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_inside hj (by decide)]
  · intro j hj; rw [← add_sp_m96_p16, hV7]
    have hin : InRange (sp0 - 96#64 + BitVec.ofNat 64 16) 8 (sp0 - 96#64 + 16#64 + BitVec.ofNat 64 j) := ⟨j, hj, rfl⟩
    rw [patch_outside (fun h => hD (o1 := 80) (l1 := 16) (o2 := 16) (l2 := 8) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 64) (l1 := 16) (o2 := 16) (l2 := 8) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 48) (l1 := 16) (o2 := 16) (l2 := 8) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 32) (l1 := 16) (o2 := 16) (l2 := 8) (by omega) (by omega) (by omega) _ h hin),
        patch_inside hj (by decide)]
  · intro j hj; rw [← add_sp_m96_p32, hV7]
    have hin : InRange (sp0 - 96#64 + BitVec.ofNat 64 32) 16 (sp0 - 96#64 + 32#64 + BitVec.ofNat 64 j) := ⟨j, hj, rfl⟩
    rw [patch_outside (fun h => hD (o1 := 80) (l1 := 16) (o2 := 32) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 64) (l1 := 16) (o2 := 32) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 48) (l1 := 16) (o2 := 32) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_inside hj (by decide)]
  · intro j hj; rw [← add_sp_m96_p48, hV7]
    have hin : InRange (sp0 - 96#64 + BitVec.ofNat 64 48) 16 (sp0 - 96#64 + 48#64 + BitVec.ofNat 64 j) := ⟨j, hj, rfl⟩
    rw [patch_outside (fun h => hD (o1 := 80) (l1 := 16) (o2 := 48) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 64) (l1 := 16) (o2 := 48) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_inside hj (by decide)]
  · intro j hj; rw [← add_sp_m96_p64, hV7]
    have hin : InRange (sp0 - 96#64 + BitVec.ofNat 64 64) 16 (sp0 - 96#64 + 64#64 + BitVec.ofNat 64 j) := ⟨j, hj, rfl⟩
    rw [patch_outside (fun h => hD (o1 := 80) (l1 := 16) (o2 := 64) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_inside hj (by decide)]
  · intro j hj; rw [← add_sp_m96_p80, hV7]
    rw [patch_inside hj (by decide)]

private theorem add_b0_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (s₀ : State)
    (hPre : GejAddPre E stacks pres dblStack cmovStack dblPre cmovPre rPtr aPtr bPtr s₀)
    (hg0 : gprAt s₀ 0 = rPtr) (hg1 : gprAt s₀ 1 = aPtr) (hg2 : gprAt s₀ 2 = bPtr) :
    Contract E (pcAt base 0) (pcAt base 13) (fun s => s = s₀)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 17 ∧
        gprAt t 1 = aPtr + 64#64 ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InRange (s₀.regs.SP_EL0 - 96#64) 96 q) s₀ t) := by
  intro s hAt heq; subst s
  let g0 := s₀.regs.gpr; let sp0 := s₀.regs.SP_EL0; let V0 := el0ReadByte? (seeReset s₀)
  have hSt0 : atState s₀ g0 sp0 none V0 s₀ := atState_of_walk (Walks.refl _)
  have hg0' : g0[0] = rPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hg0
  have hg1' : g0[1] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hg1
  have hg2' : g0[2] = bPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hg2
  have hsp1_eq : b0_sp_1 base g0 sp0 none V0 = sp0 - 96#64 := by
    unfold b0_sp_1; rw [add_b0_stpPre_off, add_sp_m96]
  have hsp8_eq : b0_sp_8 base g0 sp0 none V0 = sp0 - 672#64 := by
    unfold b0_sp_8; rw [subImm_sp_val (pcAt base 7) _ _ 31 576, hsp1_eq, add_sp_sub576]
  have hsp1_al : stackOK (b0_sp_1 base g0 sp0 none V0) 31#5 := fun _ => by rw [hsp1_eq]; exact hPre.sp96Align
  have hOk0 : Block0Ok E s₀ base g0 sp0 none V0 := by
    refine ⟨hPre.spAlign, ?_, ?_, ?_, ?_, hsp1_al, ?_, ?_, hsp1_al, ?_, ?_, hsp1_al, ?_, ?_, hsp1_al, ?_, ?_, hsp1_al⟩
    · rw [add_b0_stpPre_off, add_sp_m96]; exact hPre.wrSave29
    · rw [add_b0_stpPre_off, add_sp_m96]; exact hPre.alSave29
    · rw [baseOf_sp, add_b0_str_off, add_b0_str_dbytes, hsp1_eq, add_sp_m96_p16]; exact hPre.wrSave28
    · rw [baseOf_sp, add_b0_str_off, add_b0_str_dbytes, hsp1_eq, add_sp_m96_p16]; exact hPre.alSave28
    · rw [baseOf_sp, add_b0_stp3_off, hsp1_eq, add_sp_m96_p32]; exact hPre.wrSave26
    · rw [baseOf_sp, add_b0_stp3_off, hsp1_eq, add_sp_m96_p32]; exact hPre.alSave26
    · rw [baseOf_sp, add_b0_stp4_off, hsp1_eq, add_sp_m96_p48]; exact hPre.wrSave24
    · rw [baseOf_sp, add_b0_stp4_off, hsp1_eq, add_sp_m96_p48]; exact hPre.alSave24
    · rw [baseOf_sp, add_b0_stp5_off, hsp1_eq, add_sp_m96_p64]; exact hPre.wrSave22
    · rw [baseOf_sp, add_b0_stp5_off, hsp1_eq, add_sp_m96_p64]; exact hPre.alSave22
    · rw [baseOf_sp, add_b0_stp6_off, hsp1_eq, add_sp_m96_p80]; exact hPre.wrSave20
    · rw [baseOf_sp, add_b0_stp6_off, hsp1_eq, add_sp_m96_p80]; exact hPre.alSave20
  obtain ⟨n0, s1, r0, hAt1, hSt1⟩ := block0 E good det s₀ base g0 sp0 none V0 hCode hOk0 s₀ hAt hSt0
  dsimp only [atSnap, block0_out] at hSt1
  have hm := add_b0_mem base sp0 g0 none V0 hPre.spGe672 hPre.spLow
  have h3_29 : (b0_g_3 base g0 sp0 none V0)[29] = sp0 - 96#64 := by
    unfold b0_g_3; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 2) _ _ 29 0, hsp1_eq, add_sp_m96_add0]
  have h3_ne : ∀ {i : Nat} (hi : i < 31), i ≠ 29 → (b0_g_3 base g0 sp0 none V0)[i] = g0[i] := by
    intro i hi hne; unfold b0_g_3; exact getElem_setIfInBounds_ne _ hi (by omega) _
  have h9_20 : (b0_g_9 base g0 sp0 none V0)[20] = aPtr := by
    unfold b0_g_9; generalize hg3 : b0_g_3 base g0 sp0 none V0 = g3
    have h3_1 : g3[1] = aPtr := by rw [← hg3, h3_ne (by decide) (by decide), hg1']
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g3 1 20 (by decide)]; exact h3_1
  have h10_19 : (b0_g_10 base g0 sp0 none V0)[19] = rPtr := by
    unfold b0_g_10; generalize hg9 : b0_g_9 base g0 sp0 none V0 = g9
    have h9_0 : g9[0] = rPtr := by rw [← hg9]; unfold b0_g_9; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h3_ne (by decide) (by decide), hg0']
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g9 0 19 (by decide)]; exact h9_0
  have h11_0 : (b0_g_11 base g0 sp0 none V0)[0] = addSlot sp0 17 := by
    unfold b0_g_11; generalize hg10 : b0_g_10 base g0 sp0 none V0 = g10
    have h10_29 : g10[29] = sp0 - 96#64 := by
      rw [← hg10]; unfold b0_g_10; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b0_g_9; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h3_29]
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 10) _ g10 0 29 32 (by decide)]
    have h29' : g10[(29 : BitVec 5).toNat] = sp0 - 96#64 := h10_29
    rw [h29', add_fp_sub32]
  have h12_1 : (b0_g_12 base g0 sp0 none V0)[1] = aPtr + 64#64 := by
    unfold b0_g_12; generalize hg11 : b0_g_11 base g0 sp0 none V0 = g11
    have h11_1 : g11[1] = aPtr := by
      rw [← hg11]; unfold b0_g_11; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b0_g_10; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b0_g_9; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h3_ne (by decide) (by decide), hg1']
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 11) _ g11 1 1 64 (by decide)]
    have h1' : g11[(1 : BitVec 5).toNat] = aPtr := h11_1
    rw [h1', add_ptr_add64]
  have h13_21 : (b0_g_13 base g0 sp0 none V0)[21] = bPtr := by
    unfold b0_g_13; generalize hg12 : b0_g_12 base g0 sp0 none V0 = g12
    have h12_2 : g12[2] = bPtr := by
      rw [← hg12]; unfold b0_g_12; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b0_g_11; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b0_g_10; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b0_g_9; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h3_ne (by decide) (by decide), hg2']
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g12 2 21 (by decide)]; exact h12_2
  have hfrU : ∀ {off len : Nat}, off + len ≤ 96 → ∀ j < len, Untagged (sp0 - 96#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off len ho j hj
    exact add_save_untagged hPre.spGe672 hPre.spLow ⟨off + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  refine ⟨n0, s1, r0, hAt1, ⟨hSt1.1, hSt1.2.2.1.trans hsp8_eq, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · rw [gprAt_of_atState hSt1 (by decide)]; unfold b0_g_13; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_12; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_11; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h10_19]
  · rw [gprAt_of_atState hSt1 (by decide)]; unfold b0_g_13; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_12; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_11; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_10; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h9_20]
  · rw [gprAt_of_atState hSt1 (by decide)]; exact h13_21
  · rw [gprAt_of_atState hSt1 (by decide)]; unfold b0_g_13; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_12; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_11; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_10; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_9; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h3_29]
  · intro j hj; rw [el0ReadByte_of_atState hSt1 (add_save_untagged hPre.spGe672 hPre.spLow ⟨j, by omega, rfl⟩)]
    rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]; exact hm.2.1 j hj
  · intro j hj; rw [el0ReadByte_of_atState hSt1 (by rw [← add_sp_m96_p16]; exact hfrU (off := 16) (len := 8) (by omega) j hj)]
    rw [gprAt_eq_getElem (by decide)]; exact hm.2.2.1 j hj
  · intro j hj; rw [el0ReadByte_of_atState hSt1 (by rw [← add_sp_m96_p32]; exact hfrU (off := 32) (len := 16) (by omega) j hj)]
    rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]; exact hm.2.2.2.1 j hj
  · intro j hj; rw [el0ReadByte_of_atState hSt1 (by rw [← add_sp_m96_p48]; exact hfrU (off := 48) (len := 16) (by omega) j hj)]
    rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]; exact hm.2.2.2.2.1 j hj
  · intro j hj; rw [el0ReadByte_of_atState hSt1 (by rw [← add_sp_m96_p64]; exact hfrU (off := 64) (len := 16) (by omega) j hj)]
    rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]; exact hm.2.2.2.2.2.1 j hj
  · intro j hj; rw [el0ReadByte_of_atState hSt1 (by rw [← add_sp_m96_p80]; exact hfrU (off := 80) (len := 16) (by omega) j hj)]
    rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]; exact hm.2.2.2.2.2.2 j hj
  · rw [gprAt_of_atState hSt1 (by decide), gprAt_eq_getElem (by decide)]
    unfold b0_g_13; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_12; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_11; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_10; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_9; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h3_ne (by decide) (by decide)]
  · rw [gprAt_of_atState hSt1 (by decide)]; unfold b0_g_13; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_12; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h11_0]
  · rw [gprAt_of_atState hSt1 (by decide)]; unfold b0_g_13; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h12_1]
  · intro q ⟨hu, hq⟩; rw [el0ReadByte_of_atState hSt1 hu, hm.1 q hq]; dsimp only [V0]; rw [el0ReadByte_seeReset]


private theorem add_b1_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 14) (pcAt base 16) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 16 ∧ gprAt t 1 = bPtr + 64#64 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg21 : g[21] = bPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x21
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block1 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block1_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → i ≠ 1 → gprAt t i = gprAt s i := by
    intro i hi h0 h1
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b1_g_16; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b1_g_15; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b1_g_15 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 16 := by
    unfold b1_g_15
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 14) sp g 0 29 64 (by decide)]
    have hrn' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hg29
    rw [hrn', add_fp_sub64]
  have hv_1 : (b1_g_16 base g sp none V)[1] = bPtr + 64#64 := by
    unfold b1_g_16
    generalize hgPrev : b1_g_15 base g sp none V = gPrev
    have hsrc : gPrev[21] = g[21] := by
      rw [← hgPrev]
      unfold b1_g_15; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 15) sp gPrev 1 21 64 (by decide)]
    have hrn' : gPrev[(21 : BitVec 5).toNat] = bPtr := hsrc.trans hg21
    rw [hrn', add_ptr_add64]
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b1_g_16; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_1
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide)


private theorem add_b2_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 17) (pcAt base 20) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 15 ∧ gprAt t 1 = aPtr ∧ gprAt t 2 = addSlot s₀.regs.SP_EL0 16 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg20 : g[20] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x20
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block2 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block2_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → i ≠ 2 → i ≠ 1 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b2_g_20; rw [getElem_setIfInBounds_ne _ hi (by change 1 ≠ i; omega)]
    unfold b2_g_19; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b2_g_18; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b2_g_18 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 15 := by
    unfold b2_g_18
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 17) sp g 0 29 96 (by decide)]
    have hrn' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hg29
    rw [hrn', add_fp_sub96]
  have hv_1 : (b2_g_19 base g sp none V)[2] = addSlot s₀.regs.SP_EL0 16 := by
    unfold b2_g_19
    generalize hgPrev : b2_g_18 base g sp none V = gPrev
    have hsrc : gPrev[29] = g[29] := by
      rw [← hgPrev]
      unfold b2_g_18; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 18) sp gPrev 2 29 64 (by decide)]
    have hrn' : gPrev[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hsrc.trans hg29
    rw [hrn', add_fp_sub64]
  have hv_2 : (b2_g_20 base g sp none V)[1] = aPtr := by
    unfold b2_g_20
    generalize hgPrev : b2_g_19 base g sp none V = gPrev
    have hsrc : gPrev[20] = g[20] := by
      rw [← hgPrev]
      unfold b2_g_19; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b2_g_18; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val gPrev 20 1 (by decide)]
    exact hsrc.trans hg20
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b2_g_20; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b2_g_19; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_2
  · rw [gprAt_of_atState hT (by decide)]
    unfold b2_g_20; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_1
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide) (by decide)


private theorem add_b3_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 21) (pcAt base 24) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 14 ∧ gprAt t 1 = bPtr ∧ gprAt t 2 = addSlot s₀.regs.SP_EL0 17 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg21 : g[21] = bPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x21
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block3 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block3_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → i ≠ 2 → i ≠ 1 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b3_g_24; rw [getElem_setIfInBounds_ne _ hi (by change 1 ≠ i; omega)]
    unfold b3_g_23; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b3_g_22; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b3_g_22 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 14 := by
    unfold b3_g_22
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 21) sp g 0 29 128 (by decide)]
    have hrn' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hg29
    rw [hrn', add_fp_sub128]
  have hv_1 : (b3_g_23 base g sp none V)[2] = addSlot s₀.regs.SP_EL0 17 := by
    unfold b3_g_23
    generalize hgPrev : b3_g_22 base g sp none V = gPrev
    have hsrc : gPrev[29] = g[29] := by
      rw [← hgPrev]
      unfold b3_g_22; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 22) sp gPrev 2 29 32 (by decide)]
    have hrn' : gPrev[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hsrc.trans hg29
    rw [hrn', add_fp_sub32]
  have hv_2 : (b3_g_24 base g sp none V)[1] = bPtr := by
    unfold b3_g_24
    generalize hgPrev : b3_g_23 base g sp none V = gPrev
    have hsrc : gPrev[21] = g[21] := by
      rw [← hgPrev]
      unfold b3_g_23; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b3_g_22; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val gPrev 21 1 (by decide)]
    exact hsrc.trans hg21
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b3_g_24; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_23; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_2
  · rw [gprAt_of_atState hT (by decide)]
    unfold b3_g_24; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_1
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide) (by decide)


private theorem add_b4_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 25) (pcAt base 28) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 13 ∧ gprAt t 1 = aPtr + 32#64 ∧ gprAt t 2 = bPtr + 64#64 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg20 : g[20] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x20
  have hg21 : g[21] = bPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x21
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block4 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block4_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b4_g_28; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b4_g_27; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b4_g_26; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b4_g_26 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 13 := by
    unfold b4_g_26
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 25) sp g 0 29 160 (by decide)]
    have hrn' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hg29
    rw [hrn', add_fp_sub160]
  have hv_1 : (b4_g_27 base g sp none V)[1] = aPtr + 32#64 := by
    unfold b4_g_27
    generalize hgPrev : b4_g_26 base g sp none V = gPrev
    have hsrc : gPrev[20] = g[20] := by
      rw [← hgPrev]
      unfold b4_g_26; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 26) sp gPrev 1 20 32 (by decide)]
    have hrn' : gPrev[(20 : BitVec 5).toNat] = aPtr := hsrc.trans hg20
    rw [hrn', add_ptr_add32]
  have hv_2 : (b4_g_28 base g sp none V)[2] = bPtr + 64#64 := by
    unfold b4_g_28
    generalize hgPrev : b4_g_27 base g sp none V = gPrev
    have hsrc : gPrev[21] = g[21] := by
      rw [← hgPrev]
      unfold b4_g_27; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b4_g_26; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 27) sp gPrev 2 21 64 (by decide)]
    have hrn' : gPrev[(21 : BitVec 5).toNat] = bPtr := hsrc.trans hg21
    rw [hrn', add_ptr_add64]
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b4_g_28; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b4_g_27; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · rw [gprAt_of_atState hT (by decide)]
    unfold b4_g_28; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_1
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_2
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide) (by decide)


private theorem add_b5_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 29) (pcAt base 32) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 13 ∧ gprAt t 1 = addSlot s₀.regs.SP_EL0 13 ∧ gprAt t 2 = addSlot s₀.regs.SP_EL0 16 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block5 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block5_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b5_g_32; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b5_g_31; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b5_g_30; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b5_g_30 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 13 := by
    unfold b5_g_30
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 29) sp g 0 29 160 (by decide)]
    have hrn' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hg29
    rw [hrn', add_fp_sub160]
  have hv_1 : (b5_g_31 base g sp none V)[1] = addSlot s₀.regs.SP_EL0 13 := by
    unfold b5_g_31
    generalize hgPrev : b5_g_30 base g sp none V = gPrev
    have hsrc : gPrev[29] = g[29] := by
      rw [← hgPrev]
      unfold b5_g_30; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 30) sp gPrev 1 29 160 (by decide)]
    have hrn' : gPrev[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hsrc.trans hg29
    rw [hrn', add_fp_sub160]
  have hv_2 : (b5_g_32 base g sp none V)[2] = addSlot s₀.regs.SP_EL0 16 := by
    unfold b5_g_32
    generalize hgPrev : b5_g_31 base g sp none V = gPrev
    have hsrc : gPrev[29] = g[29] := by
      rw [← hgPrev]
      unfold b5_g_31; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b5_g_30; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 31) sp gPrev 2 29 64 (by decide)]
    have hrn' : gPrev[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hsrc.trans hg29
    rw [hrn', add_fp_sub64]
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b5_g_32; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b5_g_31; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · rw [gprAt_of_atState hT (by decide)]
    unfold b5_g_32; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_1
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_2
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide) (by decide)


private theorem add_b6_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 33) (pcAt base 36) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 12 ∧ gprAt t 1 = bPtr + 32#64 ∧ gprAt t 2 = aPtr + 64#64 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg20 : g[20] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x20
  have hg21 : g[21] = bPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x21
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block6 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block6_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b6_g_36; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b6_g_35; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b6_g_34; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b6_g_34 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 12 := by
    unfold b6_g_34
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 33) sp g 0 29 192 (by decide)]
    have hrn' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hg29
    rw [hrn', add_fp_sub192]
  have hv_1 : (b6_g_35 base g sp none V)[1] = bPtr + 32#64 := by
    unfold b6_g_35
    generalize hgPrev : b6_g_34 base g sp none V = gPrev
    have hsrc : gPrev[21] = g[21] := by
      rw [← hgPrev]
      unfold b6_g_34; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 34) sp gPrev 1 21 32 (by decide)]
    have hrn' : gPrev[(21 : BitVec 5).toNat] = bPtr := hsrc.trans hg21
    rw [hrn', add_ptr_add32]
  have hv_2 : (b6_g_36 base g sp none V)[2] = aPtr + 64#64 := by
    unfold b6_g_36
    generalize hgPrev : b6_g_35 base g sp none V = gPrev
    have hsrc : gPrev[20] = g[20] := by
      rw [← hgPrev]
      unfold b6_g_35; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b6_g_34; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 35) sp gPrev 2 20 64 (by decide)]
    have hrn' : gPrev[(20 : BitVec 5).toNat] = aPtr := hsrc.trans hg20
    rw [hrn', add_ptr_add64]
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b6_g_36; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b6_g_35; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · rw [gprAt_of_atState hT (by decide)]
    unfold b6_g_36; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_1
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_2
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide) (by decide)


private theorem add_b7_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 37) (pcAt base 40) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 12 ∧ gprAt t 1 = addSlot s₀.regs.SP_EL0 12 ∧ gprAt t 2 = addSlot s₀.regs.SP_EL0 17 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block7 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block7_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b7_g_40; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b7_g_39; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b7_g_38; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b7_g_38 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 12 := by
    unfold b7_g_38
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 37) sp g 0 29 192 (by decide)]
    have hrn' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hg29
    rw [hrn', add_fp_sub192]
  have hv_1 : (b7_g_39 base g sp none V)[1] = addSlot s₀.regs.SP_EL0 12 := by
    unfold b7_g_39
    generalize hgPrev : b7_g_38 base g sp none V = gPrev
    have hsrc : gPrev[29] = g[29] := by
      rw [← hgPrev]
      unfold b7_g_38; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 38) sp gPrev 1 29 192 (by decide)]
    have hrn' : gPrev[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hsrc.trans hg29
    rw [hrn', add_fp_sub192]
  have hv_2 : (b7_g_40 base g sp none V)[2] = addSlot s₀.regs.SP_EL0 17 := by
    unfold b7_g_40
    generalize hgPrev : b7_g_39 base g sp none V = gPrev
    have hsrc : gPrev[29] = g[29] := by
      rw [← hgPrev]
      unfold b7_g_39; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b7_g_38; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 39) sp gPrev 2 29 32 (by decide)]
    have hrn' : gPrev[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hsrc.trans hg29
    rw [hrn', add_fp_sub32]
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b7_g_40; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b7_g_39; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · rw [gprAt_of_atState hT (by decide)]
    unfold b7_g_40; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_1
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_2
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide) (by decide)


private theorem add_b8_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 41) (pcAt base 44) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 11 ∧ gprAt t 1 = addSlot s₀.regs.SP_EL0 14 ∧ gprAt t 2 = addSlot s₀.regs.SP_EL0 15 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block8 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block8_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b8_g_44; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b8_g_43; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b8_g_42; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b8_g_42 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 11 := by
    unfold b8_g_42
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 41) sp g 0 29 224 (by decide)]
    have hrn' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hg29
    rw [hrn', add_fp_sub224]
  have hv_1 : (b8_g_43 base g sp none V)[1] = addSlot s₀.regs.SP_EL0 14 := by
    unfold b8_g_43
    generalize hgPrev : b8_g_42 base g sp none V = gPrev
    have hsrc : gPrev[29] = g[29] := by
      rw [← hgPrev]
      unfold b8_g_42; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 42) sp gPrev 1 29 128 (by decide)]
    have hrn' : gPrev[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hsrc.trans hg29
    rw [hrn', add_fp_sub128]
  have hv_2 : (b8_g_44 base g sp none V)[2] = addSlot s₀.regs.SP_EL0 15 := by
    unfold b8_g_44
    generalize hgPrev : b8_g_43 base g sp none V = gPrev
    have hsrc : gPrev[29] = g[29] := by
      rw [← hgPrev]
      unfold b8_g_43; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b8_g_42; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 43) sp gPrev 2 29 96 (by decide)]
    have hrn' : gPrev[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hsrc.trans hg29
    rw [hrn', add_fp_sub96]
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b8_g_44; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b8_g_43; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · rw [gprAt_of_atState hT (by decide)]
    unfold b8_g_44; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_1
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_2
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide) (by decide)


private theorem add_b9_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 45) (pcAt base 48) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 10 ∧ gprAt t 1 = addSlot s₀.regs.SP_EL0 12 ∧ gprAt t 2 = addSlot s₀.regs.SP_EL0 13 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block9 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block9_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b9_g_48; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b9_g_47; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b9_g_46; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b9_g_46 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 10 := by
    unfold b9_g_46
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 45) sp g 0 29 256 (by decide)]
    have hrn' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hg29
    rw [hrn', add_fp_sub256]
  have hv_1 : (b9_g_47 base g sp none V)[1] = addSlot s₀.regs.SP_EL0 12 := by
    unfold b9_g_47
    generalize hgPrev : b9_g_46 base g sp none V = gPrev
    have hsrc : gPrev[29] = g[29] := by
      rw [← hgPrev]
      unfold b9_g_46; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 46) sp gPrev 1 29 192 (by decide)]
    have hrn' : gPrev[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hsrc.trans hg29
    rw [hrn', add_fp_sub192]
  have hv_2 : (b9_g_48 base g sp none V)[2] = addSlot s₀.regs.SP_EL0 13 := by
    unfold b9_g_48
    generalize hgPrev : b9_g_47 base g sp none V = gPrev
    have hsrc : gPrev[29] = g[29] := by
      rw [← hgPrev]
      unfold b9_g_47; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b9_g_46; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 47) sp gPrev 2 29 160 (by decide)]
    have hrn' : gPrev[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hsrc.trans hg29
    rw [hrn', add_fp_sub160]
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b9_g_48; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b9_g_47; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · rw [gprAt_of_atState hT (by decide)]
    unfold b9_g_48; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_1
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_2
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide) (by decide)


private theorem add_b10_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 49) (pcAt base 50) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = aPtr + 64#64 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg20 : g[20] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x20
  obtain ⟨n, t, r, hAt', hT⟩ := block10 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block10_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → gprAt t i = gprAt s i := by
    intro i hi h0
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b10_g_50; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b10_g_50 base g sp none V)[0] = aPtr + 64#64 := by
    unfold b10_g_50
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 49) sp g 0 20 64 (by decide)]
    have hrn' : g[(20 : BitVec 5).toNat] = aPtr := hg20
    rw [hrn', add_ptr_add64]
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide)) (hUnt 20 (by decide) (by decide)) (hUnt 21 (by decide) (by decide)) (hUnt 27 (by decide) (by decide)) (hUnt 29 (by decide) (by decide)) hAg, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_0
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide)


private theorem add_b11_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr x0In : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) (h0In : gprAt s 0 = x0In) :
    Contract E (pcAt base 51) (pcAt base 53) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = bPtr + 64#64 ∧ gprAt t 23 = x0In ∧ (∀ i, (i = 22 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg21 : g[21] = bPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x21
  have hg0  : g[0]  = x0In := by rw [← gprAt_eq_getElem (by decide)]; exact h0In
  obtain ⟨n, t, r, hAt', hT⟩ := block11 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block11_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 23 → i ≠ 0 → gprAt t i = gprAt s i := by
    intro i hi h0 h1
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b11_g_53; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b11_g_52; rw [getElem_setIfInBounds_ne _ hi (by change 23 ≠ i; omega)]
  have hv_0 : (b11_g_52 base g sp none V)[23] = x0In := by
    unfold b11_g_52
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g 0 23 (by decide)]
    exact hg0
  have hv_1 : (b11_g_53 base g sp none V)[0] = bPtr + 64#64 := by
    unfold b11_g_53
    generalize hgPrev : b11_g_52 base g sp none V = gPrev
    have hsrc : gPrev[21] = g[21] := by
      rw [← hgPrev]
      unfold b11_g_52; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 52) sp gPrev 0 21 64 (by decide)]
    have hrn' : gPrev[(21 : BitVec 5).toNat] = bPtr := hsrc.trans hg21
    rw [hrn', add_ptr_add64]
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_1
  · rw [gprAt_of_atState hT (by decide)]
    unfold b11_g_53; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide)


private theorem add_b12_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr x0In : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) (h0In : gprAt s 0 = x0In) :
    Contract E (pcAt base 54) (pcAt base 56) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 11 ∧ gprAt t 22 = x0In ∧ (∀ i, (i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  have hg0  : g[0]  = x0In := by rw [← gprAt_eq_getElem (by decide)]; exact h0In
  obtain ⟨n, t, r, hAt', hT⟩ := block12 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block12_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 22 → i ≠ 0 → gprAt t i = gprAt s i := by
    intro i hi h0 h1
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b12_g_56; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b12_g_55; rw [getElem_setIfInBounds_ne _ hi (by change 22 ≠ i; omega)]
  have hv_0 : (b12_g_55 base g sp none V)[22] = x0In := by
    unfold b12_g_55
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g 0 22 (by decide)]
    exact hg0
  have hv_1 : (b12_g_56 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 11 := by
    unfold b12_g_56
    generalize hgPrev : b12_g_55 base g sp none V = gPrev
    have hsrc : gPrev[29] = g[29] := by
      rw [← hgPrev]
      unfold b12_g_55; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 55) sp gPrev 0 29 224 (by decide)]
    have hrn' : gPrev[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hsrc.trans hg29
    rw [hrn', add_fp_sub224]
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_1
  · rw [gprAt_of_atState hT (by decide)]
    unfold b12_g_56; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact hUnt 23 (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide)


private theorem add_b13_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr x0In : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) (h0In : gprAt s 0 = x0In) :
    Contract E (pcAt base 57) (pcAt base 59) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 10 ∧ gprAt t 24 = x0In ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  have hg0  : g[0]  = x0In := by rw [← gprAt_eq_getElem (by decide)]; exact h0In
  obtain ⟨n, t, r, hAt', hT⟩ := block13 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block13_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 24 → i ≠ 0 → gprAt t i = gprAt s i := by
    intro i hi h0 h1
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b13_g_59; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b13_g_58; rw [getElem_setIfInBounds_ne _ hi (by change 24 ≠ i; omega)]
  have hv_0 : (b13_g_58 base g sp none V)[24] = x0In := by
    unfold b13_g_58
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g 0 24 (by decide)]
    exact hg0
  have hv_1 : (b13_g_59 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 10 := by
    unfold b13_g_59
    generalize hgPrev : b13_g_58 base g sp none V = gPrev
    have hsrc : gPrev[29] = g[29] := by
      rw [← hgPrev]
      unfold b13_g_58; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 58) sp gPrev 0 29 256 (by decide)]
    have hrn' : gPrev[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hsrc.trans hg29
    rw [hrn', add_fp_sub256]
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_1
  · rw [gprAt_of_atState hT (by decide)]
    unfold b13_g_59; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide)


private theorem add_b14_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr x0In : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) (h0In : gprAt s 0 = x0In) :
    Contract E (pcAt base 60) (pcAt base 63) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 9 ∧ gprAt t 1 = addSlot s₀.regs.SP_EL0 11 ∧ gprAt t 25 = x0In ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  have hg0  : g[0]  = x0In := by rw [← gprAt_eq_getElem (by decide)]; exact h0In
  obtain ⟨n, t, r, hAt', hT⟩ := block14 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block14_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 25 → i ≠ 0 → i ≠ 1 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b14_g_63; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b14_g_62; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b14_g_61; rw [getElem_setIfInBounds_ne _ hi (by change 25 ≠ i; omega)]
  have hv_0 : (b14_g_61 base g sp none V)[25] = x0In := by
    unfold b14_g_61
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g 0 25 (by decide)]
    exact hg0
  have hv_1 : (b14_g_62 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 9 := by
    unfold b14_g_62
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 61) sp _ 0 288]
    dsimp only [sp]; rw [hSt.sp, add_sp_add288]
  have hv_2 : (b14_g_63 base g sp none V)[1] = addSlot s₀.regs.SP_EL0 11 := by
    unfold b14_g_63
    generalize hgPrev : b14_g_62 base g sp none V = gPrev
    have hsrc : gPrev[29] = g[29] := by
      rw [← hgPrev]
      unfold b14_g_62; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b14_g_61; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 62) sp gPrev 1 29 224 (by decide)]
    have hrn' : gPrev[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hsrc.trans hg29
    rw [hrn', add_fp_sub224]
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b14_g_63; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_1
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_2
  · rw [gprAt_of_atState hT (by decide)]
    unfold b14_g_63; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b14_g_62; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide) (by decide)


private theorem add_b15_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 64) (pcAt base 67) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 8 ∧ gprAt t 1 = addSlot s₀.regs.SP_EL0 11 ∧ gprAt t 2 = addSlot s₀.regs.SP_EL0 9 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block15 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block15_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b15_g_67; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b15_g_66; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b15_g_65; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b15_g_65 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 8 := by
    unfold b15_g_65
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 64) sp _ 0 256]
    dsimp only [sp]; rw [hSt.sp, add_sp_add256]
  have hv_1 : (b15_g_66 base g sp none V)[1] = addSlot s₀.regs.SP_EL0 11 := by
    unfold b15_g_66
    generalize hgPrev : b15_g_65 base g sp none V = gPrev
    have hsrc : gPrev[29] = g[29] := by
      rw [← hgPrev]
      unfold b15_g_65; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 65) sp gPrev 1 29 224 (by decide)]
    have hrn' : gPrev[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hsrc.trans hg29
    rw [hrn', add_fp_sub224]
  have hv_2 : (b15_g_67 base g sp none V)[2] = addSlot s₀.regs.SP_EL0 9 := by
    unfold b15_g_67
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 66) sp _ 2 288]
    dsimp only [sp]; rw [hSt.sp, add_sp_add288]
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b15_g_67; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b15_g_66; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · rw [gprAt_of_atState hT (by decide)]
    unfold b15_g_67; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_1
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_2
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide) (by decide)


private theorem add_b16_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 68) (pcAt base 71) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 7 ∧ gprAt t 1 = addSlot s₀.regs.SP_EL0 15 ∧ gprAt t 2 = addSlot s₀.regs.SP_EL0 9 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block16 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block16_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b16_g_71; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b16_g_70; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b16_g_69; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b16_g_69 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 7 := by
    unfold b16_g_69
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 68) sp _ 0 224]
    dsimp only [sp]; rw [hSt.sp, add_sp_add224]
  have hv_1 : (b16_g_70 base g sp none V)[1] = addSlot s₀.regs.SP_EL0 15 := by
    unfold b16_g_70
    generalize hgPrev : b16_g_69 base g sp none V = gPrev
    have hsrc : gPrev[29] = g[29] := by
      rw [← hgPrev]
      unfold b16_g_69; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 69) sp gPrev 1 29 96 (by decide)]
    have hrn' : gPrev[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hsrc.trans hg29
    rw [hrn', add_fp_sub96]
  have hv_2 : (b16_g_71 base g sp none V)[2] = addSlot s₀.regs.SP_EL0 9 := by
    unfold b16_g_71
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 70) sp _ 2 288]
    dsimp only [sp]; rw [hSt.sp, add_sp_add288]
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b16_g_71; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b16_g_70; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · rw [gprAt_of_atState hT (by decide)]
    unfold b16_g_71; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_1
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_2
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide) (by decide)


private theorem add_b17_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 72) (pcAt base 75) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 3 ∧ gprAt t 1 = addSlot s₀.regs.SP_EL0 10 ∧ gprAt t 26 = addSlot s₀.regs.SP_EL0 3 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block17 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block17_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 26 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b17_g_75; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b17_g_74; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b17_g_73; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b17_g_73 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 3 := by
    unfold b17_g_73
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 72) sp _ 0 96]
    dsimp only [sp]; rw [hSt.sp, add_sp_add96]
  have hv_1 : (b17_g_74 base g sp none V)[1] = addSlot s₀.regs.SP_EL0 10 := by
    unfold b17_g_74
    generalize hgPrev : b17_g_73 base g sp none V = gPrev
    have hsrc : gPrev[29] = g[29] := by
      rw [← hgPrev]
      unfold b17_g_73; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 73) sp gPrev 1 29 256 (by decide)]
    have hrn' : gPrev[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hsrc.trans hg29
    rw [hrn', add_fp_sub256]
  have hv_2 : (b17_g_75 base g sp none V)[26] = addSlot s₀.regs.SP_EL0 3 := by
    unfold b17_g_75
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 74) sp _ 26 96]
    dsimp only [sp]; rw [hSt.sp, add_sp_add96]
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b17_g_75; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b17_g_74; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · rw [gprAt_of_atState hT (by decide)]
    unfold b17_g_75; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_1
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_2
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide) (by decide)


private theorem add_b18_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 76) (pcAt base 79) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 3 ∧ gprAt t 1 = addSlot s₀.regs.SP_EL0 3 ∧ gprAt t 2 = addSlot s₀.regs.SP_EL0 8 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  obtain ⟨n, t, r, hAt', hT⟩ := block18 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block18_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b18_g_79; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b18_g_78; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b18_g_77; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b18_g_77 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 3 := by
    unfold b18_g_77
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 76) sp _ 0 96]
    dsimp only [sp]; rw [hSt.sp, add_sp_add96]
  have hv_1 : (b18_g_78 base g sp none V)[1] = addSlot s₀.regs.SP_EL0 3 := by
    unfold b18_g_78
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 77) sp _ 1 96]
    dsimp only [sp]; rw [hSt.sp, add_sp_add96]
  have hv_2 : (b18_g_79 base g sp none V)[2] = addSlot s₀.regs.SP_EL0 8 := by
    unfold b18_g_79
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 78) sp _ 2 256]
    dsimp only [sp]; rw [hSt.sp, add_sp_add256]
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b18_g_79; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b18_g_78; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · rw [gprAt_of_atState hT (by decide)]
    unfold b18_g_79; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_1
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_2
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide) (by decide)


private theorem add_b19_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 80) (pcAt base 83) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 3 ∧ gprAt t 1 = addSlot s₀.regs.SP_EL0 3 ∧ gprAt t 2 = addSlot s₀.regs.SP_EL0 7 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  obtain ⟨n, t, r, hAt', hT⟩ := block19 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block19_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b19_g_83; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b19_g_82; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b19_g_81; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b19_g_81 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 3 := by
    unfold b19_g_81
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 80) sp _ 0 96]
    dsimp only [sp]; rw [hSt.sp, add_sp_add96]
  have hv_1 : (b19_g_82 base g sp none V)[1] = addSlot s₀.regs.SP_EL0 3 := by
    unfold b19_g_82
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 81) sp _ 1 96]
    dsimp only [sp]; rw [hSt.sp, add_sp_add96]
  have hv_2 : (b19_g_83 base g sp none V)[2] = addSlot s₀.regs.SP_EL0 7 := by
    unfold b19_g_83
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 82) sp _ 2 224]
    dsimp only [sp]; rw [hSt.sp, add_sp_add224]
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b19_g_83; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b19_g_82; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · rw [gprAt_of_atState hT (by decide)]
    unfold b19_g_83; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_1
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_2
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide) (by decide)


private theorem add_b20_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 84) (pcAt base 87) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 3 ∧ gprAt t 1 = addSlot s₀.regs.SP_EL0 3 ∧ gprAt t 2 = addSlot s₀.regs.SP_EL0 7 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  obtain ⟨n, t, r, hAt', hT⟩ := block20 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block20_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b20_g_87; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b20_g_86; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b20_g_85; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b20_g_85 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 3 := by
    unfold b20_g_85
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 84) sp _ 0 96]
    dsimp only [sp]; rw [hSt.sp, add_sp_add96]
  have hv_1 : (b20_g_86 base g sp none V)[1] = addSlot s₀.regs.SP_EL0 3 := by
    unfold b20_g_86
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 85) sp _ 1 96]
    dsimp only [sp]; rw [hSt.sp, add_sp_add96]
  have hv_2 : (b20_g_87 base g sp none V)[2] = addSlot s₀.regs.SP_EL0 7 := by
    unfold b20_g_87
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 86) sp _ 2 224]
    dsimp only [sp]; rw [hSt.sp, add_sp_add224]
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b20_g_87; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b20_g_86; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · rw [gprAt_of_atState hT (by decide)]
    unfold b20_g_87; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_1
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_2
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide) (by decide)


private theorem add_b21_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 88) (pcAt base 91) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 6 ∧ gprAt t 1 = addSlot s₀.regs.SP_EL0 7 ∧ gprAt t 2 = addSlot s₀.regs.SP_EL0 3 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  obtain ⟨n, t, r, hAt', hT⟩ := block21 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block21_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b21_g_91; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b21_g_90; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b21_g_89; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b21_g_89 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 6 := by
    unfold b21_g_89
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 88) sp _ 0 192]
    dsimp only [sp]; rw [hSt.sp, add_sp_add192]
  have hv_1 : (b21_g_90 base g sp none V)[1] = addSlot s₀.regs.SP_EL0 7 := by
    unfold b21_g_90
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 89) sp _ 1 224]
    dsimp only [sp]; rw [hSt.sp, add_sp_add224]
  have hv_2 : (b21_g_91 base g sp none V)[2] = addSlot s₀.regs.SP_EL0 3 := by
    unfold b21_g_91
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 90) sp _ 2 96]
    dsimp only [sp]; rw [hSt.sp, add_sp_add96]
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b21_g_91; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b21_g_90; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · rw [gprAt_of_atState hT (by decide)]
    unfold b21_g_91; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_1
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_2
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide) (by decide)


private theorem add_b22_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) (h26In : gprAt s 26 = addSlot s₀.regs.SP_EL0 3) :
    Contract E (pcAt base 92) (pcAt base 95) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 4 ∧ gprAt t 1 = addSlot s₀.regs.SP_EL0 10 ∧ gprAt t 2 = addSlot s₀.regs.SP_EL0 6 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  have hg26 : g[26] = addSlot s₀.regs.SP_EL0 3 := by rw [← gprAt_eq_getElem (by decide)]; exact h26In
  obtain ⟨n, t, r, hAt', hT⟩ := block22 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block22_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b22_g_95; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b22_g_94; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b22_g_93; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b22_g_93 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 4 := by
    unfold b22_g_93
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 92) sp g 0 26 32 (by decide)]
    have hrn' : g[(26 : BitVec 5).toNat] = addSlot s₀.regs.SP_EL0 3 := hg26
    rw [hrn', add_x26_add32]
  have hv_1 : (b22_g_94 base g sp none V)[1] = addSlot s₀.regs.SP_EL0 10 := by
    unfold b22_g_94
    generalize hgPrev : b22_g_93 base g sp none V = gPrev
    have hsrc : gPrev[29] = g[29] := by
      rw [← hgPrev]
      unfold b22_g_93; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 93) sp gPrev 1 29 256 (by decide)]
    have hrn' : gPrev[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hsrc.trans hg29
    rw [hrn', add_fp_sub256]
  have hv_2 : (b22_g_95 base g sp none V)[2] = addSlot s₀.regs.SP_EL0 6 := by
    unfold b22_g_95
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 94) sp _ 2 192]
    dsimp only [sp]; rw [hSt.sp, add_sp_add192]
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b22_g_95; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b22_g_94; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · rw [gprAt_of_atState hT (by decide)]
    unfold b22_g_95; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_1
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_2
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide) (by decide)


private theorem add_b23_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 96) (pcAt base 99) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 6 ∧ gprAt t 1 = addSlot s₀.regs.SP_EL0 13 ∧ gprAt t 2 = addSlot s₀.regs.SP_EL0 8 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block23 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block23_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b23_g_99; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b23_g_98; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b23_g_97; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b23_g_97 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 6 := by
    unfold b23_g_97
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 96) sp _ 0 192]
    dsimp only [sp]; rw [hSt.sp, add_sp_add192]
  have hv_1 : (b23_g_98 base g sp none V)[1] = addSlot s₀.regs.SP_EL0 13 := by
    unfold b23_g_98
    generalize hgPrev : b23_g_97 base g sp none V = gPrev
    have hsrc : gPrev[29] = g[29] := by
      rw [← hgPrev]
      unfold b23_g_97; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 97) sp gPrev 1 29 160 (by decide)]
    have hrn' : gPrev[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hsrc.trans hg29
    rw [hrn', add_fp_sub160]
  have hv_2 : (b23_g_99 base g sp none V)[2] = addSlot s₀.regs.SP_EL0 8 := by
    unfold b23_g_99
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 98) sp _ 2 256]
    dsimp only [sp]; rw [hSt.sp, add_sp_add256]
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b23_g_99; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b23_g_98; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · rw [gprAt_of_atState hT (by decide)]
    unfold b23_g_99; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_1
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_2
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide) (by decide)


private theorem add_b24_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) (h26In : gprAt s 26 = addSlot s₀.regs.SP_EL0 3) :
    Contract E (pcAt base 100) (pcAt base 103) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 4 ∧ gprAt t 1 = addSlot s₀.regs.SP_EL0 4 ∧ gprAt t 2 = addSlot s₀.regs.SP_EL0 6 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg26 : g[26] = addSlot s₀.regs.SP_EL0 3 := by rw [← gprAt_eq_getElem (by decide)]; exact h26In
  obtain ⟨n, t, r, hAt', hT⟩ := block24 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block24_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b24_g_103; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b24_g_102; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b24_g_101; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b24_g_101 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 4 := by
    unfold b24_g_101
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 100) sp g 0 26 32 (by decide)]
    have hrn' : g[(26 : BitVec 5).toNat] = addSlot s₀.regs.SP_EL0 3 := hg26
    rw [hrn', add_x26_add32]
  have hv_1 : (b24_g_102 base g sp none V)[1] = addSlot s₀.regs.SP_EL0 4 := by
    unfold b24_g_102
    generalize hgPrev : b24_g_101 base g sp none V = gPrev
    have hsrc : gPrev[26] = g[26] := by
      rw [← hgPrev]
      unfold b24_g_101; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 101) sp gPrev 1 26 32 (by decide)]
    have hrn' : gPrev[(26 : BitVec 5).toNat] = addSlot s₀.regs.SP_EL0 3 := hsrc.trans hg26
    rw [hrn', add_x26_add32]
  have hv_2 : (b24_g_103 base g sp none V)[2] = addSlot s₀.regs.SP_EL0 6 := by
    unfold b24_g_103
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 102) sp _ 2 192]
    dsimp only [sp]; rw [hSt.sp, add_sp_add192]
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b24_g_103; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b24_g_102; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · rw [gprAt_of_atState hT (by decide)]
    unfold b24_g_103; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_1
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_2
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide) (by decide)


private theorem add_b25_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 104) (pcAt base 107) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 6 ∧ gprAt t 1 = aPtr + 64#64 ∧ gprAt t 2 = bPtr + 64#64 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg20 : g[20] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x20
  have hg21 : g[21] = bPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x21
  obtain ⟨n, t, r, hAt', hT⟩ := block25 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block25_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b25_g_107; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b25_g_106; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b25_g_105; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b25_g_105 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 6 := by
    unfold b25_g_105
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 104) sp _ 0 192]
    dsimp only [sp]; rw [hSt.sp, add_sp_add192]
  have hv_1 : (b25_g_106 base g sp none V)[1] = aPtr + 64#64 := by
    unfold b25_g_106
    generalize hgPrev : b25_g_105 base g sp none V = gPrev
    have hsrc : gPrev[20] = g[20] := by
      rw [← hgPrev]
      unfold b25_g_105; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 105) sp gPrev 1 20 64 (by decide)]
    have hrn' : gPrev[(20 : BitVec 5).toNat] = aPtr := hsrc.trans hg20
    rw [hrn', add_ptr_add64]
  have hv_2 : (b25_g_107 base g sp none V)[2] = bPtr + 64#64 := by
    unfold b25_g_107
    generalize hgPrev : b25_g_106 base g sp none V = gPrev
    have hsrc : gPrev[21] = g[21] := by
      rw [← hgPrev]
      unfold b25_g_106; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b25_g_105; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 106) sp gPrev 2 21 64 (by decide)]
    have hrn' : gPrev[(21 : BitVec 5).toNat] = bPtr := hsrc.trans hg21
    rw [hrn', add_ptr_add64]
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b25_g_107; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_106; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · rw [gprAt_of_atState hT (by decide)]
    unfold b25_g_107; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_1
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_2
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide) (by decide)


private theorem add_b26_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) (h26In : gprAt s 26 = addSlot s₀.regs.SP_EL0 3) :
    Contract E (pcAt base 108) (pcAt base 111) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 5 ∧ gprAt t 1 = addSlot s₀.regs.SP_EL0 6 ∧ gprAt t 2 = addSlot s₀.regs.SP_EL0 11 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  have hg26 : g[26] = addSlot s₀.regs.SP_EL0 3 := by rw [← gprAt_eq_getElem (by decide)]; exact h26In
  obtain ⟨n, t, r, hAt', hT⟩ := block26 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block26_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b26_g_111; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b26_g_110; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b26_g_109; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b26_g_109 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 5 := by
    unfold b26_g_109
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 108) sp g 0 26 64 (by decide)]
    have hrn' : g[(26 : BitVec 5).toNat] = addSlot s₀.regs.SP_EL0 3 := hg26
    rw [hrn', add_x26_add64]
  have hv_1 : (b26_g_110 base g sp none V)[1] = addSlot s₀.regs.SP_EL0 6 := by
    unfold b26_g_110
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 109) sp _ 1 192]
    dsimp only [sp]; rw [hSt.sp, add_sp_add192]
  have hv_2 : (b26_g_111 base g sp none V)[2] = addSlot s₀.regs.SP_EL0 11 := by
    unfold b26_g_111
    generalize hgPrev : b26_g_110 base g sp none V = gPrev
    have hsrc : gPrev[29] = g[29] := by
      rw [← hgPrev]
      unfold b26_g_110; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b26_g_109; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 110) sp gPrev 2 29 224 (by decide)]
    have hrn' : gPrev[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hsrc.trans hg29
    rw [hrn', add_fp_sub224]
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b26_g_111; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b26_g_110; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · rw [gprAt_of_atState hT (by decide)]
    unfold b26_g_111; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_1
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_2
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide) (by decide)


private theorem add_b27_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 112) (pcAt base 114) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 0 ∧ gprAt t 1 = aPtr ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg20 : g[20] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x20
  obtain ⟨n, t, r, hAt', hT⟩ := block27 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block27_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → i ≠ 1 → gprAt t i = gprAt s i := by
    intro i hi h0 h1
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b27_g_114; rw [getElem_setIfInBounds_ne _ hi (by change 1 ≠ i; omega)]
    unfold b27_g_113; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b27_g_113 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 0 := by
    unfold b27_g_113
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 112) sp _ 0 0]
    dsimp only [sp]; rw [hSt.sp, add_sp_add0]
  have hv_1 : (b27_g_114 base g sp none V)[1] = aPtr := by
    unfold b27_g_114
    generalize hgPrev : b27_g_113 base g sp none V = gPrev
    have hsrc : gPrev[20] = g[20] := by
      rw [← hgPrev]
      unfold b27_g_113; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val gPrev 20 1 (by decide)]
    exact hsrc.trans hg20
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b27_g_114; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_1
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide)


/-! ## Block 28 Summary (`[115 .. 123)`): Compute `is_dbl` & Setup Call 28 (`cmov dbl`) -/

private theorem add_b28_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr a_inf b_inf h_zero r_zero : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s)
    (h22 : gprAt s 22 = b_inf) (h23 : gprAt s 23 = a_inf)
    (h24 : gprAt s 24 = h_zero) (h25 : gprAt s 25 = r_zero) :
    Contract E (pcAt base 115) (pcAt base 123) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 3 ∧
        gprAt t 1 = addSlot s₀.regs.SP_EL0 0 ∧
        gprAt t 2 = h_zero &&& r_zero &&& (1#64 - a_inf) &&& (1#64 - b_inf) ∧
        gprAt t 22 = b_inf ∧ gprAt t 23 = a_inf ∧
        MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg22 : g[22] = b_inf := by rw [← gprAt_eq_getElem (by decide)]; exact h22
  have hg23 : g[23] = a_inf := by rw [← gprAt_eq_getElem (by decide)]; exact h23
  have hg24 : g[24] = h_zero := by rw [← gprAt_eq_getElem (by decide)]; exact h24
  have hg25 : g[25] = r_zero := by rw [← gprAt_eq_getElem (by decide)]; exact h25
  obtain ⟨n, t, r, hAt', hT⟩ := block28 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block28_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i := by
    intro i hi hlo hhi
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b28_g_123; rw [getElem_setIfInBounds_ne _ hi (by change 2 ≠ i; omega)]
    unfold b28_g_122; rw [getElem_setIfInBounds_ne _ hi (by change 8 ≠ i; omega)]
    unfold b28_g_121; rw [getElem_setIfInBounds_ne _ hi (by change 9 ≠ i; omega)]
    unfold b28_g_120; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b28_g_119; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b28_g_118; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b28_g_117; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b28_g_116; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have h116_8 : (b28_g_116 base g sp none V)[8] = 1#64 := by
    unfold b28_g_116; rw [getElem_setIfInBounds_eq _ (by decide), movz_1_val]
  have h117_0 : (b28_g_117 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 3 := by
    unfold b28_g_117; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 116) sp _ 0 96]
    dsimp only [sp]; rw [hSt.sp, add_sp_add96]
  have h118_1 : (b28_g_118 base g sp none V)[1] = addSlot s₀.regs.SP_EL0 0 := by
    unfold b28_g_118; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 117) sp _ 1 0]
    dsimp only [sp]; rw [hSt.sp, add_sp_add0]
  have h118_8 : (b28_g_118 base g sp none V)[8] = 1#64 := by
    unfold b28_g_118; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b28_g_117; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h116_8]
  have h119_9 : (b28_g_119 base g sp none V)[9] = 1#64 - a_inf := by
    unfold b28_g_119; generalize hg118 : b28_g_118 base g sp none V = g118; rw [hg118] at h118_8
    have h23' : g118[23] = a_inf := by
      rw [← hg118]; unfold b28_g_118; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b28_g_117; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b28_g_116; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg23]
    rw [getElem_setIfInBounds_eq _ (by decide), subShift_val g118 23 8 9 (by decide) (by decide)]
    have e8 : g118[(8 : BitVec 5).toNat] = 1#64 := h118_8
    have e23 : g118[(23 : BitVec 5).toNat] = a_inf := h23'
    rw [e8, e23]
  have h120_8 : (b28_g_120 base g sp none V)[8] = 1#64 - b_inf := by
    unfold b28_g_120; generalize hg119 : b28_g_119 base g sp none V = g119
    have h8' : g119[8] = 1#64 := by rw [← hg119]; unfold b28_g_119; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h118_8]
    have h22' : g119[22] = b_inf := by
      rw [← hg119]; unfold b28_g_119; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b28_g_118; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b28_g_117; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b28_g_116; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg22]
    rw [getElem_setIfInBounds_eq _ (by decide), subShift_val g119 22 8 8 (by decide) (by decide)]
    have e8 : g119[(8 : BitVec 5).toNat] = 1#64 := h8'
    have e22 : g119[(22 : BitVec 5).toNat] = b_inf := h22'
    rw [e8, e22]
  have h121_9 : (b28_g_121 base g sp none V)[9] = h_zero &&& (1#64 - a_inf) := by
    unfold b28_g_121; generalize hg120 : b28_g_120 base g sp none V = g120
    have h9' : g120[9] = 1#64 - a_inf := by rw [← hg120]; unfold b28_g_120; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h119_9]
    have h24' : g120[24] = h_zero := by
      rw [← hg120]; unfold b28_g_120; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b28_g_119; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b28_g_118; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b28_g_117; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b28_g_116; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg24]
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), and_val g120 9 24 9 (by decide) (by decide)]
    have e9 : g120[(9 : BitVec 5).toNat] = 1#64 - a_inf := h9'
    have e24 : g120[(24 : BitVec 5).toNat] = h_zero := h24'
    rw [e9, e24]
  have h122_8 : (b28_g_122 base g sp none V)[8] = (1#64 - b_inf) &&& r_zero := by
    unfold b28_g_122; generalize hg121 : b28_g_121 base g sp none V = g121
    have h8' : g121[8] = 1#64 - b_inf := by rw [← hg121]; unfold b28_g_121; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h120_8]
    have h25' : g121[25] = r_zero := by
      rw [← hg121]; unfold b28_g_121; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b28_g_120; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b28_g_119; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b28_g_118; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b28_g_117; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b28_g_116; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg25]
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), and_val g121 25 8 8 (by decide) (by decide)]
    have e8 : g121[(8 : BitVec 5).toNat] = 1#64 - b_inf := h8'
    have e25 : g121[(25 : BitVec 5).toNat] = r_zero := h25'
    rw [e8, e25]
  have h123_2 : (b28_g_123 base g sp none V)[2] = h_zero &&& r_zero &&& (1#64 - a_inf) &&& (1#64 - b_inf) := by
    unfold b28_g_123; generalize hg122 : b28_g_122 base g sp none V = g122; rw [hg122] at h122_8
    have h9' : g122[9] = h_zero &&& (1#64 - a_inf) := by rw [← hg122]; unfold b28_g_122; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h121_9]
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), and_val g122 8 9 2 (by decide) (by decide)]
    have e8 : g122[(8 : BitVec 5).toNat] = (1#64 - b_inf) &&& r_zero := h122_8
    have e9 : g122[(9 : BitVec 5).toNat] = h_zero &&& (1#64 - a_inf) := h9'
    rw [e8, e9, is_dbl_reassoc]
  refine ⟨n, t, r, hAt',
    addState_step_reg hSt hGe hLow hT.1 hT.2.2.1
      (hUnt 19 (by decide) (by omega) (by omega)) (hUnt 20 (by decide) (by omega) (by omega))
      (hUnt 21 (by decide) (by omega) (by omega)) (hUnt 27 (by decide) (by omega) (by omega))
      (hUnt 29 (by decide) (by omega) (by omega)) hAg,
    ?_, ?_, ?_, (hUnt 22 (by decide) (by omega) (by omega)).trans h22,
    (hUnt 23 (by decide) (by omega) (by omega)).trans h23, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b28_g_123; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b28_g_122; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b28_g_121; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b28_g_120; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b28_g_119; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b28_g_118; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h117_0]
  · rw [gprAt_of_atState hT (by decide)]
    unfold b28_g_123; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b28_g_122; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b28_g_121; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b28_g_120; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b28_g_119; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h118_1]
  · rw [gprAt_of_atState hT (by decide)]; exact h123_2


private theorem add_b29_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr x23In : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) (h23In : gprAt s 23 = x23In) :
    Contract E (pcAt base 124) (pcAt base 127) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 3 ∧ gprAt t 1 = bPtr ∧ gprAt t 2 = x23In ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg21 : g[21] = bPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x21
  have hg23 : g[23] = x23In := by rw [← gprAt_eq_getElem (by decide)]; exact h23In
  obtain ⟨n, t, r, hAt', hT⟩ := block29 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block29_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b29_g_127; rw [getElem_setIfInBounds_ne _ hi (by change 2 ≠ i; omega)]
    unfold b29_g_126; rw [getElem_setIfInBounds_ne _ hi (by change 1 ≠ i; omega)]
    unfold b29_g_125; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b29_g_125 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 3 := by
    unfold b29_g_125
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 124) sp _ 0 96]
    dsimp only [sp]; rw [hSt.sp, add_sp_add96]
  have hv_1 : (b29_g_126 base g sp none V)[1] = bPtr := by
    unfold b29_g_126
    generalize hgPrev : b29_g_125 base g sp none V = gPrev
    have hsrc : gPrev[21] = g[21] := by
      rw [← hgPrev]
      unfold b29_g_125; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val gPrev 21 1 (by decide)]
    exact hsrc.trans hg21
  have hv_2 : (b29_g_127 base g sp none V)[2] = x23In := by
    unfold b29_g_127
    generalize hgPrev : b29_g_126 base g sp none V = gPrev
    have hsrc : gPrev[23] = g[23] := by
      rw [← hgPrev]
      unfold b29_g_126; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b29_g_125; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val gPrev 23 2 (by decide)]
    exact hsrc.trans hg23
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b29_g_127; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b29_g_126; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · rw [gprAt_of_atState hT (by decide)]
    unfold b29_g_127; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_1
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_2
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide) (by decide)


private theorem add_b30_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr x22In : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddState s₀ rPtr aPtr bPtr s) (h22In : gprAt s 22 = x22In) :
    Contract E (pcAt base 128) (pcAt base 131) (fun s' => s' = s)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addSlot s₀.regs.SP_EL0 3 ∧ gprAt t 1 = aPtr ∧ gprAt t 2 = x22In ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg20 : g[20] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x20
  have hg22 : g[22] = x22In := by rw [← gprAt_eq_getElem (by decide)]; exact h22In
  obtain ⟨n, t, r, hAt', hT⟩ := block30 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block30_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ i (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b30_g_131; rw [getElem_setIfInBounds_ne _ hi (by change 2 ≠ i; omega)]
    unfold b30_g_130; rw [getElem_setIfInBounds_ne _ hi (by change 1 ≠ i; omega)]
    unfold b30_g_129; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have hv_0 : (b30_g_129 base g sp none V)[0] = addSlot s₀.regs.SP_EL0 3 := by
    unfold b30_g_129
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 128) sp _ 0 96]
    dsimp only [sp]; rw [hSt.sp, add_sp_add96]
  have hv_1 : (b30_g_130 base g sp none V)[1] = aPtr := by
    unfold b30_g_130
    generalize hgPrev : b30_g_129 base g sp none V = gPrev
    have hsrc : gPrev[20] = g[20] := by
      rw [← hgPrev]
      unfold b30_g_129; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val gPrev 20 1 (by decide)]
    exact hsrc.trans hg20
  have hv_2 : (b30_g_131 base g sp none V)[2] = x22In := by
    unfold b30_g_131
    generalize hgPrev : b30_g_130 base g sp none V = gPrev
    have hsrc : gPrev[22] = g[22] := by
      rw [← hgPrev]
      unfold b30_g_130; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b30_g_129; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val gPrev 22 2 (by decide)]
    exact hsrc.trans hg22
  refine ⟨n, t, r, hAt', addState_step_reg hSt hGe hLow hT.1 hT.2.2.1 (hUnt 19 (by decide) (by decide) (by decide) (by decide)) (hUnt 20 (by decide) (by decide) (by decide) (by decide)) (hUnt 21 (by decide) (by decide) (by decide) (by decide)) (hUnt 27 (by decide) (by decide) (by decide) (by decide)) (hUnt 29 (by decide) (by decide) (by decide) (by decide)) hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b30_g_131; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b30_g_130; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_0
  · rw [gprAt_of_atState hT (by decide)]
    unfold b30_g_131; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact hv_1
  · rw [gprAt_of_atState hT (by decide)]
    exact hv_2
  · intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact hUnt 22 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 23 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 24 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 25 (by decide) (by decide) (by decide) (by decide)
    · exact hUnt 26 (by decide) (by decide) (by decide) (by decide)


/-! ## Block 31 + RET Summary (`[132 .. 151)` + `ret` at 151): 96-Byte Copy & Epilogue -/

private theorem add_b31_ldp132 : LoadStore.LdpOffset.offset (⟨1, 20, 9, 31, 8⟩)  = 160#64 := by decide
private theorem add_b31_ldp134 : LoadStore.LdpOffset.offset (⟨1, 22, 10, 31, 8⟩) = 176#64 := by decide
private theorem add_b31_ldp136 : LoadStore.LdpOffset.offset (⟨1, 16, 8, 31, 9⟩)  = 128#64 := by decide
private theorem add_b31_ldp138 : LoadStore.LdpOffset.offset (⟨1, 18, 8, 31, 10⟩) = 144#64 := by decide
private theorem add_b31_ldp140 : LoadStore.LdpOffset.offset (⟨1, 12, 8, 31, 9⟩)  = 96#64  := by decide
private theorem add_b31_ldp142 : LoadStore.LdpOffset.offset (⟨1, 14, 8, 31, 10⟩) = 112#64 := by decide
private theorem add_b31_stp133 : LoadStore.StpOffset.offset (⟨1, 8, 9, 19, 8⟩)   = 64#64  := by decide
private theorem add_b31_stp135 : LoadStore.StpOffset.offset (⟨1, 10, 10, 19, 8⟩) = 80#64  := by decide
private theorem add_b31_stp137 : LoadStore.StpOffset.offset (⟨1, 4, 8, 19, 9⟩)   = 32#64  := by decide
private theorem add_b31_stp139 : LoadStore.StpOffset.offset (⟨1, 6, 8, 19, 10⟩)  = 48#64  := by decide
private theorem add_b31_stp141 : LoadStore.StpOffset.offset (⟨1, 0, 8, 19, 9⟩)   = 0#64   := by decide
private theorem add_b31_stp143 : LoadStore.StpOffset.offset (⟨1, 2, 8, 19, 10⟩)  = 16#64  := by decide
private theorem add_b31_ldp145 : LoadStore.LdpOffset.offset (⟨1, 10, 19, 31, 20⟩) = 80#64 := by decide
private theorem add_b31_ldr146 : LoadStore.LdrImmU.offset   (⟨1, 2, 31, 28⟩)      = 16#64 := by decide
private theorem add_b31_ldr146_db : IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 2, 31, 28⟩)) = 8 := by decide
private theorem add_b31_ldp147 : LoadStore.LdpOffset.offset (⟨1, 8, 21, 31, 22⟩)  = 64#64 := by decide
private theorem add_b31_ldp148 : LoadStore.LdpOffset.offset (⟨1, 6, 23, 31, 24⟩)  = 48#64 := by decide
private theorem add_b31_ldp149 : LoadStore.LdpOffset.offset (⟨1, 4, 25, 31, 26⟩)  = 32#64 := by decide
private theorem add_b31_ldp150 : LoadStore.LdpPost.offset   (⟨1, 12, 30, 31, 29⟩) = 96#64 := by decide

private theorem add_b31_regs (base sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 : BitVec 64)
    (d146 : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 2, 31, 28⟩)) * 8))
    (lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 rPtr : BitVec 64)
    (hg19 : g[19] = rPtr) :
    (b31_g_133 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[19] = rPtr ∧
    (b31_g_133 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[8] = lo132 ∧
    (b31_g_133 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[9] = hi132 ∧
    (b31_g_135 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[19] = rPtr ∧
    (b31_g_135 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[8] = lo134 ∧
    (b31_g_135 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[10] = hi134 ∧
    (b31_g_137 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[19] = rPtr ∧
    (b31_g_137 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[9] = lo136 ∧
    (b31_g_137 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[8] = hi136 ∧
    (b31_g_139 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[19] = rPtr ∧
    (b31_g_139 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[10] = lo138 ∧
    (b31_g_139 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[8] = hi138 ∧
    (b31_g_141 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[19] = rPtr ∧
    (b31_g_141 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[9] = lo140 ∧
    (b31_g_141 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[8] = hi140 ∧
    (b31_g_143 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[19] = rPtr ∧
    (b31_g_143 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[10] = lo142 ∧
    (b31_g_143 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[8] = hi142 ∧
    (b31_g_151 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[19] = hi145 ∧
    (b31_g_151 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[20] = lo145 ∧
    (b31_g_151 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[21] = hi147 ∧
    (b31_g_151 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[22] = lo147 ∧
    (b31_g_151 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[23] = hi148 ∧
    (b31_g_151 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[24] = lo148 ∧
    (b31_g_151 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[25] = hi149 ∧
    (b31_g_151 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[26] = lo149 ∧
    (b31_g_151 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[27] = g[27] ∧
    (b31_g_151 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[28] = d146.cast (by decide) ∧
    (b31_g_151 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[29] = lo150 ∧
    (b31_g_151 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[30] = hi150 := by
  have h133_19 : (b31_g_133 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[19] = rPtr := by
    unfold b31_g_133; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), hg19]
  have h135_19 : (b31_g_135 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[19] = rPtr := by
    unfold b31_g_135; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h133_19]
  have h137_19 : (b31_g_137 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[19] = rPtr := by
    unfold b31_g_137; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h135_19]
  have h139_19 : (b31_g_139 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[19] = rPtr := by
    unfold b31_g_139; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h137_19]
  have h141_19 : (b31_g_141 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[19] = rPtr := by
    unfold b31_g_141; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h139_19]
  have h143_19 : (b31_g_143 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[19] = rPtr := by
    unfold b31_g_143; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h141_19]
  refine ⟨h133_19, ?_, ?_, h135_19, ?_, ?_, h137_19, ?_, ?_, h139_19, ?_, ?_, h141_19, ?_, ?_, h143_19, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold b31_g_133; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b31_g_133; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b31_g_135; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b31_g_135; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b31_g_137; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b31_g_137; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b31_g_139; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b31_g_139; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b31_g_141; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b31_g_141; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b31_g_143; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b31_g_143; rw [getElem_setIfInBounds_eq _ (by decide)]
  -- x19..x30 at b31_g_151
  · unfold b31_g_151; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_150; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_149; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_148; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_147; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_146; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b31_g_151; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_150; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_149; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_148; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_147; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_146; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b31_g_151; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_150; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_149; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_148; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b31_g_151; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_150; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_149; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_148; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b31_g_151; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_150; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_149; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b31_g_151; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_150; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_149; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b31_g_151; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_150; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b31_g_151; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_150; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b31_g_151; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_150; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_149; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_148; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_147; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_146; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_143; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_141; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_139; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_137; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_135; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_133; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
  · unfold b31_g_151; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_150; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_149; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_148; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b31_g_147; rw [getElem_setIfInBounds_eq _ (by decide)]
    exact loadVal_64_id (d146.cast (by decide))
  · unfold b31_g_151; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b31_g_151; rw [getElem_setIfInBounds_eq _ (by decide)]

private theorem add_b31_mem (base sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 : BitVec 64)
    (d146 : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 2, 31, 28⟩)) * 8))
    (lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 rPtr : BitVec 64)
    (hg19 : g[19] = rPtr) (hrLow : rPtr.toNat + 96 ≤ 2 ^ 55) :
    (∀ q, ¬ InRange rPtr 96 q →
      b31_V_144 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 q = V q) ∧
    (∀ j < 16, b31_V_144 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 (rPtr + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo140 hi140).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b31_V_144 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 (rPtr + 16#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo142 hi142).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b31_V_144 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 (rPtr + 32#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo136 hi136).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b31_V_144 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 (rPtr + 48#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo138 hi138).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b31_V_144 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 (rPtr + 64#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo132 hi132).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b31_V_144 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 (rPtr + 80#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo134 hi134).extractLsb' (8 * j) 8)) := by
  have hr := add_b31_regs base sp g fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 rPtr hg19
  generalize hg133 : b31_g_133 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 = g133
  generalize hg135 : b31_g_135 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 = g135
  generalize hg137 : b31_g_137 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 = g137
  generalize hg139 : b31_g_139 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 = g139
  generalize hg141 : b31_g_141 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 = g141
  generalize hg143 : b31_g_143 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 = g143
  rw [hg133, hg135, hg137, hg139, hg141, hg143] at hr
  have hb133 : baseOf g133 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.1
  have hb135 : baseOf g135 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.1
  have hb137 : baseOf g137 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.1
  have hb139 : baseOf g139 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.1
  have hb141 : baseOf g141 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb143 : baseOf g143 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsubR : ∀ {k : Nat}, k < 6 → ∀ q, InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 q → InRange rPtr 96 q :=
    fun {k} hk _ h => inRange_sub (off := 16 * k) (len := 16) (total := 96) (by omega) h
  have hDisjR : ∀ {k1 k2 : Nat}, k1 < 6 → k2 < 6 → k1 ≠ k2 →
      DisjointRange (rPtr + BitVec.ofNat 64 (16 * k1)) 16 (rPtr + BitVec.ofNat 64 (16 * k2)) 16 :=
    fun {k1 k2} h1 h2 hne => range_sub_disj hrLow (off1 := 16 * k1) (len1 := 16) (off2 := 16 * k2) (len2 := 16) (by omega) (by omega) (by omega)
  have h144 : ∀ q, b31_V_144 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 q =
      patch (patch (patch (patch (patch (patch V
        (rPtr + 64#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo132 hi132).extractLsb' (8 * j) 8))
        (rPtr + 80#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo134 hi134).extractLsb' (8 * j) 8))
        (rPtr + 32#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo136 hi136).extractLsb' (8 * j) 8))
        (rPtr + 48#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo138 hi138).extractLsb' (8 * j) 8))
        (rPtr + 0#64)  16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo140 hi140).extractLsb' (8 * j) 8))
        (rPtr + 16#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo142 hi142).extractLsb' (8 * j) 8) q := by
    intro q
    unfold b31_V_144 b31_V_142 b31_V_140 b31_V_138 b31_V_136 b31_V_134
    simp only [hg143, hg141, hg139, hg137, hg135, hg133, hb143, hb141, hb139, hb137, hb135, hb133,
               add_b31_stp143, add_b31_stp141, add_b31_stp139, add_b31_stp137, add_b31_stp135, add_b31_stp133,
               fun g => storeData_64_onGpr g 8#5 (by decide),
               fun g => storeData_64_onGpr g 9#5 (by decide),
               fun g => storeData_64_onGpr g 10#5 (by decide), stpLE_eq_pair16]
    have e133_8  : g133[(8#5).toNat]  = lo132 := hr.2.1
    have e133_9  : g133[(9#5).toNat]  = hi132 := hr.2.2.1
    have e135_8  : g135[(8#5).toNat]  = lo134 := hr.2.2.2.2.1
    have e135_10 : g135[(10#5).toNat] = hi134 := hr.2.2.2.2.2.1
    have e137_9  : g137[(9#5).toNat]  = lo136 := hr.2.2.2.2.2.2.2.1
    have e137_8  : g137[(8#5).toNat]  = hi136 := hr.2.2.2.2.2.2.2.2.1
    have e139_10 : g139[(10#5).toNat] = lo138 := hr.2.2.2.2.2.2.2.2.2.2.1
    have e139_8  : g139[(8#5).toNat]  = hi138 := hr.2.2.2.2.2.2.2.2.2.2.2.1
    have e141_9  : g141[(9#5).toNat]  = lo140 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e141_8  : g141[(8#5).toNat]  = hi140 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e143_10 : g143[(10#5).toNat] = lo142 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e143_8  : g143[(8#5).toNat]  = hi142 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [e133_8, e133_9, e135_8, e135_10, e137_9, e137_8, e139_10, e139_8, e141_9, e141_8, e143_10, e143_8]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq; rw [h144 q]
    rw [patch_outside (fun h => hq (hsubR (k := 1) (by omega) q h)),
        patch_outside (fun h => hq (hsubR (k := 0) (by omega) q h)),
        patch_outside (fun h => hq (hsubR (k := 3) (by omega) q h)),
        patch_outside (fun h => hq (hsubR (k := 2) (by omega) q h)),
        patch_outside (fun h => hq (hsubR (k := 5) (by omega) q h)),
        patch_outside (fun h => hq (hsubR (k := 4) (by omega) q h))]
  · intro j hj; rw [h144]
    have hq1 : ¬ InRange (rPtr + 16#64) 16 (rPtr + BitVec.ofNat 64 j) :=
      fun h => hDisjR (k1 := 1) (k2 := 0) (by omega) (by omega) (by omega) _ h ⟨j, hj, by rw [Nat.mul_zero, BitVec.add_zero]⟩
    rw [patch_outside hq1, BitVec.add_zero, patch_inside hj (by decide)]
  · intro j hj; rw [h144]; rw [patch_inside hj (by decide)]
  · intro j hj; rw [h144]
    have hq : ∀ {k}, k < 6 → k ≠ 2 → ¬ InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 (rPtr + 32#64 + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisjR hk (by omega) hne _ h ⟨j, hj, rfl⟩
    rw [patch_outside (hq (k := 1) (by omega) (by omega)), patch_outside (hq (k := 0) (by omega) (by omega)),
        patch_outside (hq (k := 3) (by omega) (by omega)), patch_inside hj (by decide)]
  · intro j hj; rw [h144]
    have hq : ∀ {k}, k < 6 → k ≠ 3 → ¬ InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 (rPtr + 48#64 + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisjR hk (by omega) hne _ h ⟨j, hj, rfl⟩
    rw [patch_outside (hq (k := 1) (by omega) (by omega)), patch_outside (hq (k := 0) (by omega) (by omega)),
        patch_inside hj (by decide)]
  · intro j hj; rw [h144]
    have hq : ∀ {k}, k < 6 → k ≠ 4 → ¬ InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 (rPtr + 64#64 + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisjR hk (by omega) hne _ h ⟨j, hj, rfl⟩
    rw [patch_outside (hq (k := 1) (by omega) (by omega)), patch_outside (hq (k := 0) (by omega) (by omega)),
        patch_outside (hq (k := 3) (by omega) (by omega)), patch_outside (hq (k := 2) (by omega) (by omega)),
        patch_outside (hq (k := 5) (by omega) (by omega)), patch_inside hj (by decide)]
  · intro j hj; rw [h144]
    have hq : ∀ {k}, k < 6 → k ≠ 5 → ¬ InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 (rPtr + 80#64 + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisjR hk (by omega) hne _ h ⟨j, hj, rfl⟩
    rw [patch_outside (hq (k := 1) (by omega) (by omega)), patch_outside (hq (k := 0) (by omega) (by omega)),
        patch_outside (hq (k := 3) (by omega) (by omega)), patch_outside (hq (k := 2) (by omega) (by omega)),
        patch_inside hj (by decide)]

private theorem add_b31_out (base sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 : BitVec 64)
    (d146 : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 2, 31, 28⟩)) * 8))
    (lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 rPtr : BitVec 64)
    (hg19 : g[19] = rPtr) :
    (∀ q, ¬ InRange rPtr 96 q → b31_V_134 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 q = V q) ∧
    (∀ q, ¬ InRange rPtr 96 q → b31_V_136 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 q = V q) ∧
    (∀ q, ¬ InRange rPtr 96 q → b31_V_138 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 q = V q) ∧
    (∀ q, ¬ InRange rPtr 96 q → b31_V_140 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 q = V q) ∧
    (∀ q, ¬ InRange rPtr 96 q → b31_V_142 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 q = V q) := by
  have hr := add_b31_regs base sp g fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 rPtr hg19
  have hsubR : ∀ {k : Nat}, k < 6 → ∀ q, InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 q → InRange rPtr 96 q :=
    fun {k} hk _ h => inRange_sub (off := 16 * k) (len := 16) (total := 96) (by omega) h
  have h134 : ∀ q, ¬ InRange rPtr 96 q → b31_V_134 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 q = V q := by
    intro q hq; unfold b31_V_134
    have e : (b31_g_133 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[(19#5).toNat] = rPtr := hr.1
    rw [baseOf_gpr _ _ 19#5 (by decide), e, add_b31_stp133]; exact patch_outside (fun h => hq (hsubR (k := 4) (by omega) q h))
  have h136 : ∀ q, ¬ InRange rPtr 96 q → b31_V_136 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 q = V q := by
    intro q hq; unfold b31_V_136
    have e : (b31_g_135 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[(19#5).toNat] = rPtr := hr.2.2.2.1
    rw [baseOf_gpr _ _ 19#5 (by decide), e, add_b31_stp135, patch_outside (fun h => hq (hsubR (k := 5) (by omega) q h))]; exact h134 q hq
  have h138 : ∀ q, ¬ InRange rPtr 96 q → b31_V_138 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 q = V q := by
    intro q hq; unfold b31_V_138
    have e : (b31_g_137 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[(19#5).toNat] = rPtr := hr.2.2.2.2.2.2.1
    rw [baseOf_gpr _ _ 19#5 (by decide), e, add_b31_stp137, patch_outside (fun h => hq (hsubR (k := 2) (by omega) q h))]; exact h136 q hq
  have h140 : ∀ q, ¬ InRange rPtr 96 q → b31_V_140 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 q = V q := by
    intro q hq; unfold b31_V_140
    have e : (b31_g_139 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[(19#5).toNat] = rPtr := hr.2.2.2.2.2.2.2.2.2.1
    rw [baseOf_gpr _ _ 19#5 (by decide), e, add_b31_stp139, patch_outside (fun h => hq (hsubR (k := 3) (by omega) q h))]; exact h138 q hq
  have h142 : ∀ q, ¬ InRange rPtr 96 q → b31_V_142 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150 q = V q := by
    intro q hq; unfold b31_V_142
    have e : (b31_g_141 base g sp fl V lo132 hi132 lo134 hi134 lo136 hi136 lo138 hi138 lo140 hi140 lo142 hi142 lo145 hi145 d146 lo147 hi147 lo148 hi148 lo149 hi149 lo150 hi150)[(19#5).toNat] = rPtr := hr.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [baseOf_gpr _ _ 19#5 (by decide), e, add_b31_stp141, patch_outside (fun h => hq (hsubR (k := 0) (by omega) q h))]; exact h140 q hq
  exact ⟨h134, h136, h138, h140, h142⟩

set_option maxHeartbeats 4000000 in
private theorem add_b31_ret_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr retPC : BitVec 64} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (hRetCode : E.code (pcAt base 151) 0xd65f03c0#32) (s₀ s : State) (res : GejVal)
    (hPre : GejAddPre E stacks pres dblStack cmovStack dblPre cmovPre rPtr aPtr bPtr s₀)
    (hg30 : gprAt s₀ 30 = retPC)
    (hSt : AddState s₀ rPtr aPtr bPtr s)
    (hRes : GejMemAt s (addSlot s₀.regs.SP_EL0 3) res) :
    Contract E (pcAt base 132) retPC (fun s' => s' = s)
      (fun t =>
        GejMemAt t rPtr res ∧
        CalleeSavedEq s₀ t ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InRange rPtr 96 q) s t) := by
  intro s' hAt heq; subst s'
  let g0 := s₀.regs.gpr; let sp0 := s₀.regs.SP_EL0
  let g := s.regs.gpr; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g (sp0 - 672#64) none V s := by rw [← hSt.sp]; exact atState_of_walk hSt.walk
  have hg19 : g[19] = rPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x19
  have hspGe : 672 ≤ sp0.toNat := hPre.spGe672
  have hspLow : sp0.toNat ≤ 2 ^ 55 := hPre.spLow
  have hsub672 : (sp0 - 672#64).toNat = sp0.toNat - 672 := sp_sub_toNat hspGe
  have hsub96  : (sp0 - 96#64).toNat = sp0.toNat - 96 := sp_sub_toNat (by omega)
  let d28 : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 2, 31, 28⟩)) * 8) :=
    g0[28].cast (by decide)
  have hr := add_b31_regs base (sp0 - 672#64) g none V
    res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3
    g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30] rPtr hg19
  have hm := add_b31_mem base (sp0 - 672#64) g none V
    res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3
    g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30] rPtr hg19 hPre.rLow
  have hb133 : baseOf (b31_g_133 base g (sp0 - 672#64) none V res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30]) (sp0 - 672#64) 19#5 = rPtr := by
    rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.1
  have hb135 : baseOf (b31_g_135 base g (sp0 - 672#64) none V res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30]) (sp0 - 672#64) 19#5 = rPtr := by
    rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.1
  have hb137 : baseOf (b31_g_137 base g (sp0 - 672#64) none V res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30]) (sp0 - 672#64) 19#5 = rPtr := by
    rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.1
  have hb139 : baseOf (b31_g_139 base g (sp0 - 672#64) none V res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30]) (sp0 - 672#64) 19#5 = rPtr := by
    rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.1
  have hb141 : baseOf (b31_g_141 base g (sp0 - 672#64) none V res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30]) (sp0 - 672#64) 19#5 = rPtr := by
    rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb143 : baseOf (b31_g_143 base g (sp0 - 672#64) none V res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30]) (sp0 - 672#64) 19#5 = rPtr := by
    rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsubR : ∀ {k : Nat}, k < 6 → ∀ q, InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 q → InRange rPtr 96 q :=
    fun {k} hk _ h => inRange_sub (off := 16 * k) (len := 16) (total := 96) (by omega) h
  have hout := add_b31_out base (sp0 - 672#64) g none V
    res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3
    g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30] rPtr hg19
  have hV134_out := hout.1
  have hV136_out := hout.2.1
  have hV138_out := hout.2.2.1
  have hV140_out := hout.2.2.2.1
  have hV142_out := hout.2.2.2.2
  have hsp145 : b31_sp_145 base g (sp0 - 672#64) none V res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30] = sp0 - 96#64 := by
    unfold b31_sp_145; rw [addImm_sp_val (pcAt base 144) (sp0 - 672#64) _ 31 576, add_sp_add576]
  have hxP := pair16_of_feMemAt hRes.1
  have hyP := pair16_of_feMemAt hRes.2.1
  have hzP := pair16_of_feMemAt hRes.2.2
  have hNormAt : ∀ (off len : Nat), off + len ≤ 672 → ∀ j < len,
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (sp0 - 672#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off len ho j hj; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hPre.frameNormal (off + j) (by omega)
  have hLowAt : ∀ (off len : Nat), off + len ≤ 672 → (sp0 - 672#64 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 55 := by
    intro off len ho; rw [BitVec.toNat_add, BitVec.toNat_ofNat, hsub672, Nat.mod_eq_of_lt (by omega)]; omega
  have hNotR_fr : ∀ (off len : Nat), off + len ≤ 672 → ∀ j < len,
      ¬ InRange rPtr 96 (sp0 - 672#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off len ho j hj hr'
    exact hPre.rDisjFrame _ hr' ⟨off + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  have hNorm96 : ∀ (off len : Nat), off + len ≤ 96 → ∀ j < len,
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (sp0 - 96#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off len ho j hj
    have := hNormAt (576 + off) len (by omega) j hj
    rwa [add_s672_p576] at this
  have hLow96 : ∀ (off len : Nat), off + len ≤ 96 → (sp0 - 96#64 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 55 := by
    intro off len ho; rw [BitVec.toNat_add, BitVec.toNat_ofNat, hsub96, Nat.mod_eq_of_lt (by omega)]; omega
  have hNotR_96 : ∀ (off len : Nat), off + len ≤ 96 → ∀ j < len,
      ¬ InRange rPtr 96 (sp0 - 96#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off len ho j hj hr'
    exact hPre.rDisjFrame _ hr' (add_save_inFrame sp0 ⟨off + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩)
  have hsp672_al : stackOK (sp0 - 672#64) 31#5 := fun _ => hPre.sp672Align
  have hsp96_al  : stackOK (sp0 - 96#64) 31#5  := fun _ => hPre.sp96Align
  have hOk31 : Block31Ok E s₀ base g (sp0 - 672#64) none V
      res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3
      g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30] := by
    refine ⟨?_, hsp672_al, ?_, ?_, ?_, hsp672_al, ?_, ?_, ?_, hsp672_al, ?_, ?_,
            ?_, hsp672_al, ?_, ?_, ?_, hsp672_al, ?_, ?_, ?_, hsp672_al, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [baseOf_sp, add_b31_ldp132]
      refine ⟨fun j hj => ?_, hNormAt 160 16 (by omega), hLowAt 160 16 (by omega)⟩
      dsimp only [V]; rw [el0ReadByte_seeReset, ← add_slot5_0]; exact hzP.1 j hj
    · rw [hb133, add_b31_stp133]; exact hPre.rWr 4 (by omega)
    · rw [hb133, add_b31_stp133]; exact hPre.rAl 4 (by omega)
    · rw [baseOf_sp, add_b31_ldp134]
      refine ⟨fun j hj => ?_, hNormAt 176 16 (by omega), hLowAt 176 16 (by omega)⟩
      rw [hV134_out _ (hNotR_fr 176 16 (by omega) j hj)]; dsimp only [V]; rw [el0ReadByte_seeReset, ← add_slot5_16]; exact hzP.2 j hj
    · rw [hb135, add_b31_stp135]; exact hPre.rWr 5 (by omega)
    · rw [hb135, add_b31_stp135]; exact hPre.rAl 5 (by omega)
    · rw [baseOf_sp, add_b31_ldp136]
      refine ⟨fun j hj => ?_, hNormAt 128 16 (by omega), hLowAt 128 16 (by omega)⟩
      rw [hV136_out _ (hNotR_fr 128 16 (by omega) j hj)]; dsimp only [V]; rw [el0ReadByte_seeReset, ← add_slot4_0]; exact hyP.1 j hj
    · rw [hb137, add_b31_stp137]; exact hPre.rWr 2 (by omega)
    · rw [hb137, add_b31_stp137]; exact hPre.rAl 2 (by omega)
    · rw [baseOf_sp, add_b31_ldp138]
      refine ⟨fun j hj => ?_, hNormAt 144 16 (by omega), hLowAt 144 16 (by omega)⟩
      rw [hV138_out _ (hNotR_fr 144 16 (by omega) j hj)]; dsimp only [V]; rw [el0ReadByte_seeReset, ← add_slot4_16]; exact hyP.2 j hj
    · rw [hb139, add_b31_stp139]; exact hPre.rWr 3 (by omega)
    · rw [hb139, add_b31_stp139]; exact hPre.rAl 3 (by omega)
    · rw [baseOf_sp, add_b31_ldp140]
      refine ⟨fun j hj => ?_, hNormAt 96 16 (by omega), hLowAt 96 16 (by omega)⟩
      rw [hV140_out _ (hNotR_fr 96 16 (by omega) j hj)]; dsimp only [V]; rw [el0ReadByte_seeReset, ← add_slot3_0]; exact hxP.1 j hj
    · rw [hb141, add_b31_stp141]; exact hPre.rWr 0 (by omega)
    · rw [hb141, add_b31_stp141]; exact hPre.rAl 0 (by omega)
    · rw [baseOf_sp, add_b31_ldp142]
      refine ⟨fun j hj => ?_, hNormAt 112 16 (by omega), hLowAt 112 16 (by omega)⟩
      rw [hV142_out _ (hNotR_fr 112 16 (by omega) j hj)]; dsimp only [V]; rw [el0ReadByte_seeReset, ← add_slot3_16]; exact hxP.2 j hj
    · rw [hb143, add_b31_stp143]; exact hPre.rWr 1 (by omega)
    · rw [hb143, add_b31_stp143]; exact hPre.rAl 1 (by omega)
    -- Restore saved callee-save registers from [sp0 - 96, sp0)
    · rw [baseOf_sp, hsp145, add_b31_ldp145]
      refine ⟨fun j hj => ?_, hNorm96 80 16 (by omega), hLow96 80 16 (by omega)⟩
      rw [hm.1 _ (hNotR_96 80 16 (by omega) j hj)]; dsimp only [V]; rw [el0ReadByte_seeReset, add_sp_m96_p80]
      have h := hSt.frame.2.2.2.2.2 j hj; rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)] at h; exact h
    · rw [hsp145]; exact hsp96_al
    · rw [baseOf_sp, hsp145, add_b31_ldr146]
      refine ⟨fun j hj => ?_, hNorm96 16 8 (by omega), hLow96 16 8 (by omega)⟩
      rw [hm.1 _ (hNotR_96 16 8 (by omega) j hj)]; dsimp only [V]; rw [el0ReadByte_seeReset, add_sp_m96_p16]
      have h := hSt.frame.2.1 j hj; rw [gprAt_eq_getElem (by decide)] at h; exact h
    · rw [baseOf_sp, hsp145, add_b31_ldr146, add_b31_ldr146_db, add_sp_m96_p16]; exact hPre.alSave28
    · rw [hsp145]; exact hsp96_al
    · rw [baseOf_sp, hsp145, add_b31_ldp147]
      refine ⟨fun j hj => ?_, hNorm96 64 16 (by omega), hLow96 64 16 (by omega)⟩
      rw [hm.1 _ (hNotR_96 64 16 (by omega) j hj)]; dsimp only [V]; rw [el0ReadByte_seeReset, add_sp_m96_p64]
      have h := hSt.frame.2.2.2.2.1 j hj; rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)] at h; exact h
    · rw [hsp145]; exact hsp96_al
    · rw [baseOf_sp, hsp145, add_b31_ldp148]
      refine ⟨fun j hj => ?_, hNorm96 48 16 (by omega), hLow96 48 16 (by omega)⟩
      rw [hm.1 _ (hNotR_96 48 16 (by omega) j hj)]; dsimp only [V]; rw [el0ReadByte_seeReset, add_sp_m96_p48]
      have h := hSt.frame.2.2.2.1 j hj; rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)] at h; exact h
    · rw [hsp145]; exact hsp96_al
    · rw [baseOf_sp, hsp145, add_b31_ldp149]
      refine ⟨fun j hj => ?_, hNorm96 32 16 (by omega), hLow96 32 16 (by omega)⟩
      rw [hm.1 _ (hNotR_96 32 16 (by omega) j hj)]; dsimp only [V]; rw [el0ReadByte_seeReset, add_sp_m96_p32]
      have h := hSt.frame.2.2.1 j hj; rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)] at h; exact h
    · rw [hsp145]; exact hsp96_al
    · rw [hsp145]; exact hPre.sp96Align
    · rw [hsp145]
      have h0n : ∀ j < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (sp0 - 96#64 + BitVec.ofNat 64 j) := by
        intro j hj; have := hNorm96 0 16 (by omega) j hj; rwa [BitVec.add_zero] at this
      have h0l : (sp0 - 96#64).toNat + 16 ≤ 2 ^ 55 := by have := hLow96 0 16 (by omega); rwa [BitVec.add_zero] at this
      refine ⟨fun j hj => ?_, h0n, h0l⟩
      have hnr : ¬ InRange rPtr 96 (sp0 - 96#64 + BitVec.ofNat 64 j) := by
        have := hNotR_96 0 16 (by omega) j hj; rwa [BitVec.add_zero] at this
      rw [hm.1 _ hnr]; dsimp only [V]; rw [el0ReadByte_seeReset]
      have h := hSt.frame.1 j hj; rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)] at h; exact h
  obtain ⟨n31, s1, r31, hAt1, hSt1⟩ :=
    block31 E good det s₀ base g (sp0 - 672#64) none V
      res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3
      g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30] hCode hOk31 s hAt hS
  dsimp only [atSnap, block31_out] at hSt1
  obtain ⟨retW, hRetMem⟩ := hPre.retMapped
  rw [hg30] at hRetMem
  have hlr : (b31_g_151 base g (sp0 - 672#64) none V res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30])[30] = retPC := by
    rw [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ← gprAt_eq_getElem (by decide)]; exact hg30
  have cRet := stepRetSnap good det hRetCode hRetMem hlr
    (s₀ := s₀)
    (g := b31_g_151 base g (sp0 - 672#64) none V res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30])
    (sp := b31_sp_151 base g (sp0 - 672#64) none V res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30])
    (fl := none)
    (V := b31_V_144 base g (sp0 - 672#64) none V res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30])
  obtain ⟨nret, t, rret, hAtRet, hStRet⟩ := cRet s1 hAt1 hSt1
  have hUntR : ∀ {k : Nat}, k < 6 → ∀ j < 16, Untagged (rPtr + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 j) :=
    fun hk j hj => untagged_of_inRange hPre.rLow (hsubR hk _ ⟨j, hj, rfl⟩)
  refine ⟨n31 + nret, t, r31.append rret, hAtRet, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · refine feMemAt_of_pair16 (fun j hj => ?_) (fun j hj => ?_)
    · have h0 := hUntR (k := 0) (by omega) j hj; simp only [Nat.mul_zero, BitVec.add_zero] at h0
      rw [el0ReadByte_of_atState hStRet h0]; exact hm.2.1 j hj
    · rw [el0ReadByte_of_atState hStRet (hUntR (k := 1) (by omega) j hj)]; exact hm.2.2.1 j hj
  · refine feMemAt_of_pair16 (fun j hj => ?_) (fun j hj => ?_)
    · rw [el0ReadByte_of_atState hStRet (hUntR (k := 2) (by omega) j hj)]; exact hm.2.2.2.1 j hj
    · rw [add_r32_16, el0ReadByte_of_atState hStRet (hUntR (k := 3) (by omega) j hj)]; exact hm.2.2.2.2.1 j hj
  · refine feMemAt_of_pair16 (fun j hj => ?_) (fun j hj => ?_)
    · rw [el0ReadByte_of_atState hStRet (hUntR (k := 4) (by omega) j hj)]; exact hm.2.2.2.2.2.1 j hj
    · rw [add_r64_16, el0ReadByte_of_atState hStRet (hUntR (k := 5) (by omega) j hj)]; exact hm.2.2.2.2.2.2 j hj
  · intro i hlo hhi
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hStRet hi, gprAt_eq_getElem hi]
    have hcases : i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · rw [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← gprAt_eq_getElem (by decide)]
      exact hSt.cs27.trans (gprAt_eq_getElem (by decide))
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · rw [hStRet.2.2.1]; unfold b31_sp_151; rw [hsp145, add_b31_ldp150, add_sp_restore]
  · intro q ⟨hu, hq⟩; rw [el0ReadByte_of_atState hStRet hu, hm.1 q hq, el0ReadByte_of_atState hS hu]


/-! ## Six Opaque Composition Phases (`0->25`, `25->49`, `49->72`, `72->96`, `96->115`, `115->132`) -/

-- Helper: frame-preservation predicate for an FE call writing to `addSlot sp0 dst`
private def AddFrameP (sp0 : BitVec 64) (maxD : Nat) (dst : Nat) (va : BitVec 64) : Prop :=
  (¬ InRange (addSlot sp0 dst) 32 va ∧ ¬ InStackScratch sp0 (672 + maxD) va) ∨
  (InRange (sp0 - 672#64) 672 va ∧ ¬ InRange (addSlot sp0 dst) 32 va)

private theorem addFrameP_notDst {sp0 : BitVec 64} {maxD dst : Nat} {va : BitVec 64}
    (h : AddFrameP sp0 maxD dst va) : ¬ InRange (addSlot sp0 dst) 32 va := by
  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact h1
  · exact h2

private theorem addFrameP_notScr {E : Env} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    {rPtr aPtr bPtr : BitVec 64} {s₀ : State}
    (hPre : GejAddPre E stacks pres dblStack cmovStack dblPre cmovPre rPtr aPtr bPtr s₀)
    {d dst : Nat} (hd : d ≤ gejAddCalleeStack stacks dblStack cmovStack)
    {va : BitVec 64} (h : AddFrameP s₀.regs.SP_EL0 (gejAddCalleeStack stacks dblStack cmovStack) dst va) :
    ¬ InStackScratch (s₀.regs.SP_EL0 - 672#64) d va := by
  rcases h with ⟨_, hnot⟩ | ⟨hfr, _⟩
  · intro hscr; exact hnot (hPre.scratchSplit d hd va hscr)
  · intro hscr; exact hPre.frameDisjScratch d hd va hfr hscr

private theorem addFrameP_save {s₀ : State} {maxD dst : Nat}
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55) (hdst : dst < 18) :
    ∀ va, InRange (s₀.regs.SP_EL0 - 96#64) 96 va → AddFrameP s₀.regs.SP_EL0 maxD dst va := by
  intro va hva
  right; exact ⟨add_save_inFrame s₀.regs.SP_EL0 hva, fun h => add_save_disj_slot hGe hLow hdst va h hva⟩

private theorem addFrameP_slot {s₀ : State} {maxD dst k : Nat}
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hdst : dst < 18) (hk : k < 18) (hne : k ≠ dst) :
    ∀ va, InRange (addSlot s₀.regs.SP_EL0 k) 32 va →
      Untagged va ∧ AddFrameP s₀.regs.SP_EL0 maxD dst va := by
  intro va hva
  exact ⟨add_slot_untagged hGe hLow hk hva,
    Or.inr ⟨add_slot_inFrame s₀.regs.SP_EL0 hk hva, fun h => add_slot_disj hGe hLow hk hdst hne va hva h⟩⟩

private theorem addFrameP_ptr {s₀ : State} {maxD dst : Nat} {p : BitVec 64}
    (hLow : p.toNat + 96 ≤ 2 ^ 55) (hDisj : DisjointRange p 96 (s₀.regs.SP_EL0 - 672#64) 672)
    (hDisjS : ∀ va, InRange p 96 va → ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) va)
    (hdst : dst < 18) :
    ∀ va, InRange p 96 va → Untagged va ∧ AddFrameP s₀.regs.SP_EL0 maxD dst va := by
  intro va hva
  exact ⟨untagged_of_inRange hLow hva,
    Or.inl ⟨fun h => hDisj va hva (add_slot_inFrame s₀.regs.SP_EL0 hdst h), hDisjS va hva⟩⟩

private theorem addFrameP_ext {s₀ : State} {maxD dst : Nat} (hdst : dst < 18)
    (hSplit : ∀ va, InRange (s₀.regs.SP_EL0 - 672#64) 672 va → InStackScratch s₀.regs.SP_EL0 (672 + maxD) va) :
    ∀ va, Untagged va ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) va →
      Untagged va ∧ AddFrameP s₀.regs.SP_EL0 maxD dst va := by
  intro va ⟨hu, hnot⟩
  exact ⟨hu, Or.inl ⟨fun h => hnot (hSplit va (add_slot_inFrame s₀.regs.SP_EL0 hdst h)), hnot⟩⟩

private theorem add_ptr_notStack {E : Env} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    {rPtr aPtr bPtr : BitVec 64} {s₀ : State}
    (_hPre : GejAddPre E stacks pres dblStack cmovStack dblPre cmovPre rPtr aPtr bPtr s₀)
    {p : BitVec 64} (hpF : DisjointRange p 96 (s₀.regs.SP_EL0 - 672#64) 672)
    (hpS : ∀ d ≤ gejAddCalleeStack stacks dblStack cmovStack, DisjointRange p 96 (s₀.regs.SP_EL0 - 672#64 - BitVec.ofNat 64 d) d)
    (_hpLow : p.toNat + 96 ≤ 2 ^ 55) :
    ∀ va, InRange p 96 va → ¬ InStackScratch s₀.regs.SP_EL0 (672 + gejAddCalleeStack stacks dblStack cmovStack) va := by
  intro va hva ⟨j, hj, hq⟩
  by_cases h672 : j < gejAddCalleeStack stacks dblStack cmovStack
  · have hscr : InRange (s₀.regs.SP_EL0 - 672#64 - BitVec.ofNat 64 (gejAddCalleeStack stacks dblStack cmovStack)) (gejAddCalleeStack stacks dblStack cmovStack) va := by
      refine ⟨j, h672, ?_⟩
      rw [hq, add_sub_add]
    exact hpS _ (Nat.le_refl _) va hva hscr
  · have hfr : InRange (s₀.regs.SP_EL0 - 672#64) 672 va := by
      refine ⟨j - gejAddCalleeStack stacks dblStack cmovStack, by omega, ?_⟩
      have h1 : BitVec.ofNat 64 j = BitVec.ofNat 64 (gejAddCalleeStack stacks dblStack cmovStack) + BitVec.ofNat 64 (j - gejAddCalleeStack stacks dblStack cmovStack) := by
        rw [← BitVec.ofNat_add]; congr 1; omega
      rw [hq, h1, ← BitVec.add_assoc, add_sub_add_cancel]
    exact hpF va hva hfr

/-! ### Phase 1 (`0 -> 25`): Prologue + `z1z1`, `z2z2`, `u1`, `u2` -/

private theorem add_phase1 {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr gejDoublePC gejCmovPC : BitVec 64}
    {addrs : FeAddrs} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : GejAddSites E base addrs gejDoublePC gejCmovPC)
    (hFe : FeCallees E addrs stacks pres) (s₀ : State) (a b : GejVal)
    (hPre : GejAddPre E stacks pres dblStack cmovStack dblPre cmovPre rPtr aPtr bPtr s₀)
    (hg0 : gprAt s₀ 0 = rPtr) (hg1 : gprAt s₀ 1 = aPtr) (hg2 : gprAt s₀ 2 = bPtr)
    (hGejA : GejMemAt s₀ aPtr a) (hGejB : GejMemAt s₀ bPtr b) :
    Contract E (pcAt base 0) (pcAt base 25) (fun s => s = s₀)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        GejMemAt t aPtr a ∧ GejMemAt t bPtr b ∧
        (∃ z1z1 z2z2 u1 u2 : Limbs4,
          FeMemAt t (addSlot s₀.regs.SP_EL0 17) z1z1 ∧ FeCanonical z1z1 ∧ z1z1.val % secpP = (a.z.val * a.z.val) % secpP ∧
          FeMemAt t (addSlot s₀.regs.SP_EL0 16) z2z2 ∧ FeCanonical z2z2 ∧ z2z2.val % secpP = (b.z.val * b.z.val) % secpP ∧
          FeMemAt t (addSlot s₀.regs.SP_EL0 15) u1   ∧ FeCanonical u1   ∧ u1.val % secpP = (a.x.val * z2z2.val) % secpP ∧
          FeMemAt t (addSlot s₀.regs.SP_EL0 14) u2   ∧ FeCanonical u2   ∧ u2.val % secpP = (b.x.val * z1z1.val) % secpP) ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + gejAddCalleeStack stacks dblStack cmovStack) q) s₀ t) := by
  intro s hAt heq; subst s
  let maxD := gejAddCalleeStack stacks dblStack cmovStack
  have hSqrLe : stacks.sqr ≤ maxD := Nat.le_max_left _ _
  have hMulLe : stacks.mul ≤ maxD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hANotS := add_ptr_notStack hPre hPre.aDisjFrame hPre.aDisjScratch hPre.aLow
  have hBNotS := add_ptr_notStack hPre hPre.bDisjFrame hPre.bDisjScratch hPre.bLow
  have hA_in : ∀ va, InRange aPtr 96 va → Untagged va ∧ ¬ InRange (s₀.regs.SP_EL0 - 96#64) 96 va :=
    fun va h => ⟨untagged_of_inRange hPre.aLow h, fun h2 => hPre.aDisjFrame va h (add_save_inFrame _ h2)⟩
  have hB_in : ∀ va, InRange bPtr 96 va → Untagged va ∧ ¬ InRange (s₀.regs.SP_EL0 - 96#64) 96 va :=
    fun va h => ⟨untagged_of_inRange hPre.bLow h, fun h2 => hPre.bDisjFrame va h (add_save_inFrame _ h2)⟩
  -- Block 0 + Call 0: fe_sqr(z1z1[17], a.z)
  obtain ⟨n0, s0', r0, hAt0', hSt0', hx0_0, hx1_0, hAg0⟩ := add_b0_summary good det hCode s₀ hPre hg0 hg1 hg2 s₀ hAt rfl
  have hA0 := gejMemAt_of_memAgree_all hGejA hAg0 hA_in
  have hB0 := gejMemAt_of_memAgree_all hGejB hAg0 hB_in
  have hE0 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s₀ s0' :=
    fun q ⟨hu, hn⟩ => hAg0 q ⟨hu, fun h => hn (hPre.stackSplit q (add_save_inFrame _ h))⟩
  obtain ⟨nc0, s1, rc0, hAt1, hW1, ⟨z1z1, hZ11_1, hCZ11, hmZ11⟩, hSp1, hCS1, hAg1⟩ :=
    call_fe_sqr good det sites.bl13 hFe.sqr s₀ s0' (addSlot s₀.regs.SP_EL0 17) (aPtr + 64#64) a.z
      (AddFrameP s₀.regs.SP_EL0 maxD 17) hSt0'.walk (add_ptr_part_low hPre.aLow (off := 64) (by omega))
      (fun _ h => addFrameP_notDst h) (fun _ h => by rw [hSt0'.sp]; exact addFrameP_notScr hPre hSqrLe h)
      (fun sp hW hLR hsp => (hPre.fePre sp hW hLR (hsp.trans hSt0'.sp)).1 _ _ ⟨_, by omega, rfl⟩ (Or.inr (Or.inl (Or.inr (Or.inr rfl)))))
      hx0_0 hx1_0 hA0.2.2 s0' hAt0' rfl
  rw [add_pcAt_step] at hAt1
  have hSt1 := addState_step_call hSt0' hPre.spGe672 hPre.spLow hW1 hSp1 hCS1 hAg1 (addFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hA1 := gejMemAt_of_memAgree_all hA0 hAg1 (addFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB1 := gejMemAt_of_memAgree_all hB0 hAg1 (addFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hE1 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s₀ s1 :=
    fun q hq => (hAg1 q (addFrameP_ext (by omega) hPre.stackSplit q hq)).trans (hE0 q hq)
  -- Block 1 + Call 1: fe_sqr(z2z2[16], b.z)
  obtain ⟨nb1, s1', rb1, hAt1', hSt1', hx0_1, hx1_1, _, hAgb1⟩ :=
    add_b1_summary good det hCode s₀ s1 hPre.spGe672 hPre.spLow hSt1 s1 hAt1 rfl
  have hA1' := gejMemAt_of_memAgree_all hA1 hAgb1 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB1' := gejMemAt_of_memAgree_all hB1 hAgb1 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hZ11_1' := feMemAt_of_memAgree_all hZ11_1 hAgb1 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc1, s2, rc1, hAt2, hW2, ⟨z2z2, hZ22_2, hCZ22, hmZ22⟩, hSp2, hCS2, hAg2⟩ :=
    call_fe_sqr good det sites.bl16 hFe.sqr s₀ s1' (addSlot s₀.regs.SP_EL0 16) (bPtr + 64#64) b.z
      (AddFrameP s₀.regs.SP_EL0 maxD 16) hSt1'.walk (add_ptr_part_low hPre.bLow (off := 64) (by omega))
      (fun _ h => addFrameP_notDst h) (fun _ h => by rw [hSt1'.sp]; exact addFrameP_notScr hPre hSqrLe h)
      (fun sp hW hLR hsp => (hPre.fePre sp hW hLR (hsp.trans hSt1'.sp)).1 _ _ ⟨_, by omega, rfl⟩ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      hx0_1 hx1_1 hB1'.2.2 s1' hAt1' rfl
  rw [add_pcAt_step] at hAt2
  have hSt2 := addState_step_call hSt1' hPre.spGe672 hPre.spLow hW2 hSp2 hCS2 hAg2 (addFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hA2 := gejMemAt_of_memAgree_all hA1' hAg2 (addFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB2 := gejMemAt_of_memAgree_all hB1' hAg2 (addFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hZ11_2 := feMemAt_of_memAgree_all hZ11_1' hAg2 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE2 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s₀ s2 :=
    fun q hq => (hAg2 q (addFrameP_ext (by omega) hPre.stackSplit q hq)).trans ((hAgb1 q hq.1).trans (hE1 q hq))
  -- Block 2 + Call 2: fe_mul(u1[15], a.x, z2z2[16])
  obtain ⟨nb2, s2', rb2, hAt2', hSt2', hx0_2, hx1_2, hx2_2, _, hAgb2⟩ :=
    add_b2_summary good det hCode s₀ s2 hPre.spGe672 hPre.spLow hSt2 s2 hAt2 rfl
  have hA2' := gejMemAt_of_memAgree_all hA2 hAgb2 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB2' := gejMemAt_of_memAgree_all hB2 hAgb2 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hZ11_2' := feMemAt_of_memAgree_all hZ11_2 hAgb2 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hZ22_2' := feMemAt_of_memAgree_all hZ22_2 hAgb2 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc2, s3, rc2, hAt3, hW3, ⟨u1, hU1_3, hCU1, hmU1⟩, hSp3, hCS3, hAg3⟩ :=
    call_fe_mul good det sites.bl20 hFe.mul s₀ s2' (addSlot s₀.regs.SP_EL0 15) aPtr (addSlot s₀.regs.SP_EL0 16) a.x z2z2
      (AddFrameP s₀.regs.SP_EL0 maxD 15) hSt2'.walk (by have := hPre.aLow; omega) (add_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addFrameP_notDst h) (fun _ h => by rw [hSt2'.sp]; exact addFrameP_notScr hPre hMulLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt2'.sp)).2.1 _ _ _ ⟨_, by omega, rfl⟩
        (Or.inr (Or.inl (Or.inl rfl))) (Or.inl ⟨_, by omega, rfl⟩)).1)
      hx0_2 hx1_2 hx2_2 hA2'.1 hZ22_2' s2' hAt2' rfl
  rw [add_pcAt_step] at hAt3
  have hSt3 := addState_step_call hSt2' hPre.spGe672 hPre.spLow hW3 hSp3 hCS3 hAg3 (addFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hA3 := gejMemAt_of_memAgree_all hA2' hAg3 (addFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB3 := gejMemAt_of_memAgree_all hB2' hAg3 (addFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hZ11_3 := feMemAt_of_memAgree_all hZ11_2' hAg3 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hZ22_3 := feMemAt_of_memAgree_all hZ22_2' hAg3 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE3 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s₀ s3 :=
    fun q hq => (hAg3 q (addFrameP_ext (by omega) hPre.stackSplit q hq)).trans ((hAgb2 q hq.1).trans (hE2 q hq))
  -- Block 3 + Call 3: fe_mul(u2[14], b.x, z1z1[17])
  obtain ⟨nb3, s3', rb3, hAt3', hSt3', hx0_3, hx1_3, hx2_3, _, hAgb3⟩ :=
    add_b3_summary good det hCode s₀ s3 hPre.spGe672 hPre.spLow hSt3 s3 hAt3 rfl
  have hA3' := gejMemAt_of_memAgree_all hA3 hAgb3 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB3' := gejMemAt_of_memAgree_all hB3 hAgb3 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hZ11_3' := feMemAt_of_memAgree_all hZ11_3 hAgb3 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hZ22_3' := feMemAt_of_memAgree_all hZ22_3 hAgb3 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hU1_3'  := feMemAt_of_memAgree_all hU1_3  hAgb3 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc3, s4, rc3, hAt4, hW4, ⟨u2, hU2_4, hCU2, hmU2⟩, hSp4, hCS4, hAg4⟩ :=
    call_fe_mul good det sites.bl24 hFe.mul s₀ s3' (addSlot s₀.regs.SP_EL0 14) bPtr (addSlot s₀.regs.SP_EL0 17) b.x z1z1
      (AddFrameP s₀.regs.SP_EL0 maxD 14) hSt3'.walk (by have := hPre.bLow; omega) (add_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addFrameP_notDst h) (fun _ h => by rw [hSt3'.sp]; exact addFrameP_notScr hPre hMulLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt3'.sp)).2.1 _ _ _ ⟨_, by omega, rfl⟩
        (Or.inr (Or.inr (Or.inl rfl))) (Or.inl ⟨_, by omega, rfl⟩)).1)
      hx0_3 hx1_3 hx2_3 hB3'.1 hZ11_3' s3' hAt3' rfl
  rw [add_pcAt_step] at hAt4
  have hSt4 := addState_step_call hSt3' hPre.spGe672 hPre.spLow hW4 hSp4 hCS4 hAg4 (addFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hA4 := gejMemAt_of_memAgree_all hA3' hAg4 (addFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB4 := gejMemAt_of_memAgree_all hB3' hAg4 (addFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hZ11_4 := feMemAt_of_memAgree_all hZ11_3' hAg4 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hZ22_4 := feMemAt_of_memAgree_all hZ22_3' hAg4 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hU1_4  := feMemAt_of_memAgree_all hU1_3'  hAg4 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE4 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s₀ s4 :=
    fun q hq => (hAg4 q (addFrameP_ext (by omega) hPre.stackSplit q hq)).trans ((hAgb3 q hq.1).trans (hE3 q hq))
  exact ⟨n0 + nc0 + nb1 + nc1 + nb2 + nc2 + nb3 + nc3, s4,
    ((((((r0.append rc0).append rb1).append rc1).append rb2).append rc2).append rb3).append rc3,
    hAt4, hSt4, hA4, hB4,
    ⟨z1z1, z2z2, u1, u2, hZ11_4, hCZ11, hmZ11, hZ22_4, hCZ22, hmZ22, hU1_4, hCU1, hmU1, hU2_4, hCU2, hmU2⟩, hE4⟩

/-! ### Phase 2 (`25 -> 49`): `s1_0`, `s1`, `s2_0`, `s2`, `h`, `rr` -/

private theorem add_phase2 {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr gejDoublePC gejCmovPC : BitVec 64}
    {addrs : FeAddrs} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : GejAddSites E base addrs gejDoublePC gejCmovPC)
    (hFe : FeCallees E addrs stacks pres) (s₀ s4 : State) (a b : GejVal)
    (z1z1 z2z2 u1 u2 : Limbs4)
    (hPre : GejAddPre E stacks pres dblStack cmovStack dblPre cmovPre rPtr aPtr bPtr s₀)
    (hSt4 : AddState s₀ rPtr aPtr bPtr s4)
    (hA4 : GejMemAt s4 aPtr a) (hB4 : GejMemAt s4 bPtr b)
    (hZ11_4 : FeMemAt s4 (addSlot s₀.regs.SP_EL0 17) z1z1)
    (hZ22_4 : FeMemAt s4 (addSlot s₀.regs.SP_EL0 16) z2z2)
    (hU1_4  : FeMemAt s4 (addSlot s₀.regs.SP_EL0 15) u1) (hCU1 : FeCanonical u1)
    (hU2_4  : FeMemAt s4 (addSlot s₀.regs.SP_EL0 14) u2) (hCU2 : FeCanonical u2) :
    Contract E (pcAt base 25) (pcAt base 49) (fun s => s = s4)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        GejMemAt t aPtr a ∧ GejMemAt t bPtr b ∧
        FeMemAt t (addSlot s₀.regs.SP_EL0 15) u1 ∧
        (∃ s1_0 s1 s2_0 s2 h rr : Limbs4,
          s1_0.val % secpP = (a.y.val * b.z.val) % secpP ∧
          FeMemAt t (addSlot s₀.regs.SP_EL0 13) s1 ∧ FeCanonical s1 ∧ s1.val % secpP = (s1_0.val * z2z2.val) % secpP ∧
          s2_0.val % secpP = (b.y.val * a.z.val) % secpP ∧
          FeCanonical s2 ∧ s2.val % secpP = (s2_0.val * z1z1.val) % secpP ∧
          FeMemAt t (addSlot s₀.regs.SP_EL0 11) h  ∧ FeCanonical h  ∧ (h.val + u1.val) % secpP = u2.val % secpP ∧
          FeMemAt t (addSlot s₀.regs.SP_EL0 10) rr ∧ FeCanonical rr ∧ (rr.val + s1.val) % secpP = s2.val % secpP) ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + gejAddCalleeStack stacks dblStack cmovStack) q) s4 t) := by
  intro s hAt heq; subst s
  let maxD := gejAddCalleeStack stacks dblStack cmovStack
  have hMulLe : stacks.mul ≤ maxD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hSubLe : stacks.sub ≤ maxD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hANotS := add_ptr_notStack hPre hPre.aDisjFrame hPre.aDisjScratch hPre.aLow
  have hBNotS := add_ptr_notStack hPre hPre.bDisjFrame hPre.bDisjScratch hPre.bLow
  -- Call 4: fe_mul(s1[13], a.y, b.z) -> s1_0
  obtain ⟨nb4, s4', rb4, hAt4', hSt4', hx0_4, hx1_4, hx2_4, _, hAgb4⟩ :=
    add_b4_summary good det hCode s₀ s4 hPre.spGe672 hPre.spLow hSt4 s4 hAt rfl
  have hA4' := gejMemAt_of_memAgree_all hA4 hAgb4 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB4' := gejMemAt_of_memAgree_all hB4 hAgb4 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hZ11_4' := feMemAt_of_memAgree_all hZ11_4 hAgb4 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hZ22_4' := feMemAt_of_memAgree_all hZ22_4 hAgb4 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hU1_4'  := feMemAt_of_memAgree_all hU1_4  hAgb4 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hU2_4'  := feMemAt_of_memAgree_all hU2_4  hAgb4 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc4, s5, rc4, hAt5, hW5, ⟨s1_0, hS10_5, _, hmS10⟩, hSp5, hCS5, hAg5⟩ :=
    call_fe_mul good det sites.bl28 hFe.mul s₀ s4' (addSlot s₀.regs.SP_EL0 13) (aPtr + 32#64) (bPtr + 64#64) a.y b.z
      (AddFrameP s₀.regs.SP_EL0 maxD 13) hSt4'.walk
      (add_ptr_part_low hPre.aLow (off := 32) (by omega)) (add_ptr_part_low hPre.bLow (off := 64) (by omega))
      (fun _ h => addFrameP_notDst h) (fun _ h => by rw [hSt4'.sp]; exact addFrameP_notScr hPre hMulLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt4'.sp)).2.1 _ _ _ ⟨_, by omega, rfl⟩
        (Or.inr (Or.inl (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).1)
      hx0_4 hx1_4 hx2_4 hA4'.2.1 hB4'.2.2 s4' hAt4' rfl
  rw [add_pcAt_step] at hAt5
  have hSt5 := addState_step_call hSt4' hPre.spGe672 hPre.spLow hW5 hSp5 hCS5 hAg5 (addFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hA5 := gejMemAt_of_memAgree_all hA4' hAg5 (addFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB5 := gejMemAt_of_memAgree_all hB4' hAg5 (addFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hZ11_5 := feMemAt_of_memAgree_all hZ11_4' hAg5 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hZ22_5 := feMemAt_of_memAgree_all hZ22_4' hAg5 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hU1_5  := feMemAt_of_memAgree_all hU1_4'  hAg5 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hU2_5  := feMemAt_of_memAgree_all hU2_4'  hAg5 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE5 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s4 s5 :=
    fun q hq => (hAg5 q (addFrameP_ext (by omega) hPre.stackSplit q hq)).trans (hAgb4 q hq.1)
  -- Call 5: fe_mul(s1[13], s1[13], z2z2[16]) -> s1
  obtain ⟨nb5, s5', rb5, hAt5', hSt5', hx0_5, hx1_5, hx2_5, _, hAgb5⟩ :=
    add_b5_summary good det hCode s₀ s5 hPre.spGe672 hPre.spLow hSt5 s5 hAt5 rfl
  have hA5' := gejMemAt_of_memAgree_all hA5 hAgb5 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB5' := gejMemAt_of_memAgree_all hB5 hAgb5 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hZ11_5' := feMemAt_of_memAgree_all hZ11_5 hAgb5 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hZ22_5' := feMemAt_of_memAgree_all hZ22_5 hAgb5 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hU1_5'  := feMemAt_of_memAgree_all hU1_5  hAgb5 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hU2_5'  := feMemAt_of_memAgree_all hU2_5  hAgb5 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hS10_5' := feMemAt_of_memAgree_all hS10_5 hAgb5 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc5, s6, rc5, hAt6, hW6, ⟨s1, hS1_6, hCS1_v, hmS1⟩, hSp6, hCS6, hAg6⟩ :=
    call_fe_mul good det sites.bl32 hFe.mul s₀ s5' (addSlot s₀.regs.SP_EL0 13) (addSlot s₀.regs.SP_EL0 13) (addSlot s₀.regs.SP_EL0 16) s1_0 z2z2
      (AddFrameP s₀.regs.SP_EL0 maxD 13) hSt5'.walk
      (add_slot_low hPre.spGe672 hPre.spLow (by omega)) (add_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addFrameP_notDst h) (fun _ h => by rw [hSt5'.sp]; exact addFrameP_notScr hPre hMulLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt5'.sp)).2.1 _ _ _ ⟨_, by omega, rfl⟩
        (Or.inl ⟨_, by omega, rfl⟩) (Or.inl ⟨_, by omega, rfl⟩)).1)
      hx0_5 hx1_5 hx2_5 hS10_5' hZ22_5' s5' hAt5' rfl
  rw [add_pcAt_step] at hAt6
  have hSt6 := addState_step_call hSt5' hPre.spGe672 hPre.spLow hW6 hSp6 hCS6 hAg6 (addFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hA6 := gejMemAt_of_memAgree_all hA5' hAg6 (addFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB6 := gejMemAt_of_memAgree_all hB5' hAg6 (addFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hZ11_6 := feMemAt_of_memAgree_all hZ11_5' hAg6 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hU1_6  := feMemAt_of_memAgree_all hU1_5'  hAg6 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hU2_6  := feMemAt_of_memAgree_all hU2_5'  hAg6 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE6 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s4 s6 :=
    fun q hq => (hAg6 q (addFrameP_ext (by omega) hPre.stackSplit q hq)).trans ((hAgb5 q hq.1).trans (hE5 q hq))
  -- Call 6: fe_mul(s2[12], b.y, a.z) -> s2_0
  obtain ⟨nb6, s6', rb6, hAt6', hSt6', hx0_6, hx1_6, hx2_6, _, hAgb6⟩ :=
    add_b6_summary good det hCode s₀ s6 hPre.spGe672 hPre.spLow hSt6 s6 hAt6 rfl
  have hA6' := gejMemAt_of_memAgree_all hA6 hAgb6 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB6' := gejMemAt_of_memAgree_all hB6 hAgb6 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hZ11_6' := feMemAt_of_memAgree_all hZ11_6 hAgb6 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hU1_6'  := feMemAt_of_memAgree_all hU1_6  hAgb6 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hU2_6'  := feMemAt_of_memAgree_all hU2_6  hAgb6 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hS1_6'  := feMemAt_of_memAgree_all hS1_6  hAgb6 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc6, s7, rc6, hAt7, hW7, ⟨s2_0, hS20_7, _, hmS20⟩, hSp7, hCS7, hAg7⟩ :=
    call_fe_mul good det sites.bl36 hFe.mul s₀ s6' (addSlot s₀.regs.SP_EL0 12) (bPtr + 32#64) (aPtr + 64#64) b.y a.z
      (AddFrameP s₀.regs.SP_EL0 maxD 12) hSt6'.walk
      (add_ptr_part_low hPre.bLow (off := 32) (by omega)) (add_ptr_part_low hPre.aLow (off := 64) (by omega))
      (fun _ h => addFrameP_notDst h) (fun _ h => by rw [hSt6'.sp]; exact addFrameP_notScr hPre hMulLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt6'.sp)).2.1 _ _ _ ⟨_, by omega, rfl⟩
        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inl (Or.inr (Or.inr rfl))))).1)
      hx0_6 hx1_6 hx2_6 hB6'.2.1 hA6'.2.2 s6' hAt6' rfl
  rw [add_pcAt_step] at hAt7
  have hSt7 := addState_step_call hSt6' hPre.spGe672 hPre.spLow hW7 hSp7 hCS7 hAg7 (addFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hA7 := gejMemAt_of_memAgree_all hA6' hAg7 (addFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB7 := gejMemAt_of_memAgree_all hB6' hAg7 (addFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hZ11_7 := feMemAt_of_memAgree_all hZ11_6' hAg7 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hU1_7  := feMemAt_of_memAgree_all hU1_6'  hAg7 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hU2_7  := feMemAt_of_memAgree_all hU2_6'  hAg7 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hS1_7  := feMemAt_of_memAgree_all hS1_6'  hAg7 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE7 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s4 s7 :=
    fun q hq => (hAg7 q (addFrameP_ext (by omega) hPre.stackSplit q hq)).trans ((hAgb6 q hq.1).trans (hE6 q hq))
  -- Call 7: fe_mul(s2[12], s2[12], z1z1[17]) -> s2
  obtain ⟨nb7, s7', rb7, hAt7', hSt7', hx0_7, hx1_7, hx2_7, _, hAgb7⟩ :=
    add_b7_summary good det hCode s₀ s7 hPre.spGe672 hPre.spLow hSt7 s7 hAt7 rfl
  have hA7' := gejMemAt_of_memAgree_all hA7 hAgb7 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB7' := gejMemAt_of_memAgree_all hB7 hAgb7 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hZ11_7' := feMemAt_of_memAgree_all hZ11_7 hAgb7 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hU1_7'  := feMemAt_of_memAgree_all hU1_7  hAgb7 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hU2_7'  := feMemAt_of_memAgree_all hU2_7  hAgb7 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hS1_7'  := feMemAt_of_memAgree_all hS1_7  hAgb7 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hS20_7' := feMemAt_of_memAgree_all hS20_7 hAgb7 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc7, s8, rc7, hAt8, hW8, ⟨s2, hS2_8, hCS2_v, hmS2⟩, hSp8, hCS8, hAg8⟩ :=
    call_fe_mul good det sites.bl40 hFe.mul s₀ s7' (addSlot s₀.regs.SP_EL0 12) (addSlot s₀.regs.SP_EL0 12) (addSlot s₀.regs.SP_EL0 17) s2_0 z1z1
      (AddFrameP s₀.regs.SP_EL0 maxD 12) hSt7'.walk
      (add_slot_low hPre.spGe672 hPre.spLow (by omega)) (add_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addFrameP_notDst h) (fun _ h => by rw [hSt7'.sp]; exact addFrameP_notScr hPre hMulLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt7'.sp)).2.1 _ _ _ ⟨_, by omega, rfl⟩
        (Or.inl ⟨_, by omega, rfl⟩) (Or.inl ⟨_, by omega, rfl⟩)).1)
      hx0_7 hx1_7 hx2_7 hS20_7' hZ11_7' s7' hAt7' rfl
  rw [add_pcAt_step] at hAt8
  have hSt8 := addState_step_call hSt7' hPre.spGe672 hPre.spLow hW8 hSp8 hCS8 hAg8 (addFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hA8 := gejMemAt_of_memAgree_all hA7' hAg8 (addFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB8 := gejMemAt_of_memAgree_all hB7' hAg8 (addFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hU1_8 := feMemAt_of_memAgree_all hU1_7' hAg8 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hU2_8 := feMemAt_of_memAgree_all hU2_7' hAg8 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hS1_8 := feMemAt_of_memAgree_all hS1_7' hAg8 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE8 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s4 s8 :=
    fun q hq => (hAg8 q (addFrameP_ext (by omega) hPre.stackSplit q hq)).trans ((hAgb7 q hq.1).trans (hE7 q hq))
  -- Call 8: fe_sub(h[11], u2[14], u1[15]) -> h
  obtain ⟨nb8, s8', rb8, hAt8', hSt8', hx0_8, hx1_8, hx2_8, _, hAgb8⟩ :=
    add_b8_summary good det hCode s₀ s8 hPre.spGe672 hPre.spLow hSt8 s8 hAt8 rfl
  have hA8' := gejMemAt_of_memAgree_all hA8 hAgb8 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB8' := gejMemAt_of_memAgree_all hB8 hAgb8 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hU1_8' := feMemAt_of_memAgree_all hU1_8 hAgb8 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hU2_8' := feMemAt_of_memAgree_all hU2_8 hAgb8 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hS1_8' := feMemAt_of_memAgree_all hS1_8 hAgb8 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hS2_8' := feMemAt_of_memAgree_all hS2_8 hAgb8 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc8, s9, rc8, hAt9, hW9, ⟨h, hH_9, hCH, hmH⟩, hSp9, hCS9, hAg9⟩ :=
    call_fe_sub good det sites.bl44 hFe.sub s₀ s8' (addSlot s₀.regs.SP_EL0 11) (addSlot s₀.regs.SP_EL0 14) (addSlot s₀.regs.SP_EL0 15) u2 u1
      (AddFrameP s₀.regs.SP_EL0 maxD 11) hSt8'.walk
      (add_slot_low hPre.spGe672 hPre.spLow (by omega)) (add_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addFrameP_notDst h) (fun _ h => by rw [hSt8'.sp]; exact addFrameP_notScr hPre hSubLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt8'.sp)).2.1 _ _ _ ⟨_, by omega, rfl⟩
        (Or.inl ⟨_, by omega, rfl⟩) (Or.inl ⟨_, by omega, rfl⟩)).2)
      hx0_8 hx1_8 hx2_8 hU2_8' hU1_8' hCU2 hCU1 s8' hAt8' rfl
  rw [add_pcAt_step] at hAt9
  have hSt9 := addState_step_call hSt8' hPre.spGe672 hPre.spLow hW9 hSp9 hCS9 hAg9 (addFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hA9 := gejMemAt_of_memAgree_all hA8' hAg9 (addFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB9 := gejMemAt_of_memAgree_all hB8' hAg9 (addFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hU1_9 := feMemAt_of_memAgree_all hU1_8' hAg9 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hS1_9 := feMemAt_of_memAgree_all hS1_8' hAg9 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hS2_9 := feMemAt_of_memAgree_all hS2_8' hAg9 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE9 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s4 s9 :=
    fun q hq => (hAg9 q (addFrameP_ext (by omega) hPre.stackSplit q hq)).trans ((hAgb8 q hq.1).trans (hE8 q hq))
  -- Call 9: fe_sub(rr[10], s2[12], s1[13]) -> rr
  obtain ⟨nb9, s9', rb9, hAt9', hSt9', hx0_9, hx1_9, hx2_9, _, hAgb9⟩ :=
    add_b9_summary good det hCode s₀ s9 hPre.spGe672 hPre.spLow hSt9 s9 hAt9 rfl
  have hA9' := gejMemAt_of_memAgree_all hA9 hAgb9 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB9' := gejMemAt_of_memAgree_all hB9 hAgb9 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hU1_9' := feMemAt_of_memAgree_all hU1_9 hAgb9 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hS1_9' := feMemAt_of_memAgree_all hS1_9 hAgb9 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hS2_9' := feMemAt_of_memAgree_all hS2_9 hAgb9 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hH_9'  := feMemAt_of_memAgree_all hH_9  hAgb9 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc9, s10, rc9, hAt10, hW10, ⟨rr, hRR_10, hCRR, hmRR⟩, hSp10, hCS10, hAg10⟩ :=
    call_fe_sub good det sites.bl48 hFe.sub s₀ s9' (addSlot s₀.regs.SP_EL0 10) (addSlot s₀.regs.SP_EL0 12) (addSlot s₀.regs.SP_EL0 13) s2 s1
      (AddFrameP s₀.regs.SP_EL0 maxD 10) hSt9'.walk
      (add_slot_low hPre.spGe672 hPre.spLow (by omega)) (add_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addFrameP_notDst h) (fun _ h => by rw [hSt9'.sp]; exact addFrameP_notScr hPre hSubLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt9'.sp)).2.1 _ _ _ ⟨_, by omega, rfl⟩
        (Or.inl ⟨_, by omega, rfl⟩) (Or.inl ⟨_, by omega, rfl⟩)).2)
      hx0_9 hx1_9 hx2_9 hS2_9' hS1_9' hCS2_v hCS1_v s9' hAt9' rfl
  rw [add_pcAt_step] at hAt10
  have hSt10 := addState_step_call hSt9' hPre.spGe672 hPre.spLow hW10 hSp10 hCS10 hAg10 (addFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hA10 := gejMemAt_of_memAgree_all hA9' hAg10 (addFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB10 := gejMemAt_of_memAgree_all hB9' hAg10 (addFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hU1_10 := feMemAt_of_memAgree_all hU1_9' hAg10 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hS1_10 := feMemAt_of_memAgree_all hS1_9' hAg10 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hH_10  := feMemAt_of_memAgree_all hH_9'  hAg10 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE10 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s4 s10 :=
    fun q hq => (hAg10 q (addFrameP_ext (by omega) hPre.stackSplit q hq)).trans ((hAgb9 q hq.1).trans (hE9 q hq))
  exact ⟨nb4 + nc4 + nb5 + nc5 + nb6 + nc6 + nb7 + nc7 + nb8 + nc8 + nb9 + nc9, s10,
    (((((((((((rb4.append rc4).append rb5).append rc5).append rb6).append rc6).append rb7).append rc7).append rb8).append rc8).append rb9).append rc9),
    hAt10, hSt10, hA10, hB10, hU1_10,
    ⟨s1_0, s1, s2_0, s2, h, rr, hmS10, hS1_10, hCS1_v, hmS1, hmS20, hCS2_v, hmS2, hH_10, hCH, hmH, hRR_10, hCRR, hmRR⟩, hE10⟩

/-! ### Phase 3 (`49 -> 72`): `a_inf`, `b_inf`, `h_zero`, `r_zero`, `hh`, `hhh`, `v` -/

private def AddNoWriteP (sp0 : BitVec 64) (maxD : Nat) (va : BitVec 64) : Prop :=
  ¬ InStackScratch sp0 (672 + maxD) va ∨ InRange (sp0 - 672#64) 672 va

private theorem addNoWriteP_notScr {E : Env} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    {rPtr aPtr bPtr : BitVec 64} {s₀ : State}
    (hPre : GejAddPre E stacks pres dblStack cmovStack dblPre cmovPre rPtr aPtr bPtr s₀)
    {d : Nat} (hd : d ≤ gejAddCalleeStack stacks dblStack cmovStack)
    {va : BitVec 64} (h : AddNoWriteP s₀.regs.SP_EL0 (gejAddCalleeStack stacks dblStack cmovStack) va) :
    ¬ InStackScratch (s₀.regs.SP_EL0 - 672#64) d va := by
  rcases h with hnot | hfr
  · intro hscr; exact hnot (hPre.scratchSplit d hd va hscr)
  · intro hscr; exact hPre.frameDisjScratch d hd va hfr hscr

private theorem add_phase3 {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr gejDoublePC gejCmovPC : BitVec 64}
    {addrs : FeAddrs} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : GejAddSites E base addrs gejDoublePC gejCmovPC)
    (hFe : FeCallees E addrs stacks pres) (s₀ s10 : State) (a b : GejVal) (u1 s1 h rr : Limbs4)
    (hPre : GejAddPre E stacks pres dblStack cmovStack dblPre cmovPre rPtr aPtr bPtr s₀)
    (hSt10 : AddState s₀ rPtr aPtr bPtr s10)
    (hA10 : GejMemAt s10 aPtr a) (hB10 : GejMemAt s10 bPtr b)
    (hU1_10 : FeMemAt s10 (addSlot s₀.regs.SP_EL0 15) u1)
    (hS1_10 : FeMemAt s10 (addSlot s₀.regs.SP_EL0 13) s1)
    (hH_10  : FeMemAt s10 (addSlot s₀.regs.SP_EL0 11) h)
    (hRR_10 : FeMemAt s10 (addSlot s₀.regs.SP_EL0 10) rr) :
    Contract E (pcAt base 49) (pcAt base 72) (fun s => s = s10)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        GejMemAt t aPtr a ∧ GejMemAt t bPtr b ∧
        FeMemAt t (addSlot s₀.regs.SP_EL0 13) s1 ∧
        FeMemAt t (addSlot s₀.regs.SP_EL0 11) h ∧
        FeMemAt t (addSlot s₀.regs.SP_EL0 10) rr ∧
        gprAt t 23 = (if a.z.val % secpP == 0 then 1#64 else 0#64) ∧
        gprAt t 22 = (if b.z.val % secpP == 0 then 1#64 else 0#64) ∧
        gprAt t 24 = (if h.val % secpP == 0 then 1#64 else 0#64) ∧
        gprAt t 25 = (if rr.val % secpP == 0 then 1#64 else 0#64) ∧
        (∃ hh hhh v : Limbs4,
          hh.val % secpP = (h.val * h.val) % secpP ∧
          FeMemAt t (addSlot s₀.regs.SP_EL0 8) hhh ∧ FeCanonical hhh ∧ hhh.val % secpP = (h.val * hh.val) % secpP ∧
          FeMemAt t (addSlot s₀.regs.SP_EL0 7) v   ∧ FeCanonical v   ∧ v.val % secpP = (u1.val * hh.val) % secpP) ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + gejAddCalleeStack stacks dblStack cmovStack) q) s10 t) := by
  intro s hAt heq; subst s
  let maxD := gejAddCalleeStack stacks dblStack cmovStack
  have hSqrLe : stacks.sqr ≤ maxD := Nat.le_max_left _ _
  have hMulLe : stacks.mul ≤ maxD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hIzLe  : stacks.isZero ≤ maxD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have hANotS := add_ptr_notStack hPre hPre.aDisjFrame hPre.aDisjScratch hPre.aLow
  have hBNotS := add_ptr_notStack hPre hPre.bDisjFrame hPre.bDisjScratch hPre.bLow
  have hNW_slot : ∀ {k : Nat}, k < 18 → ∀ va, InRange (addSlot s₀.regs.SP_EL0 k) 32 va → Untagged va ∧ AddNoWriteP s₀.regs.SP_EL0 maxD va :=
    fun hk _ h => ⟨add_slot_untagged hPre.spGe672 hPre.spLow hk h, Or.inr (add_slot_inFrame _ hk h)⟩
  have hNW_A : ∀ va, InRange aPtr 96 va → Untagged va ∧ AddNoWriteP s₀.regs.SP_EL0 maxD va :=
    fun va h => ⟨untagged_of_inRange hPre.aLow h, Or.inl (hANotS va h)⟩
  have hNW_B : ∀ va, InRange bPtr 96 va → Untagged va ∧ AddNoWriteP s₀.regs.SP_EL0 maxD va :=
    fun va h => ⟨untagged_of_inRange hPre.bLow h, Or.inl (hBNotS va h)⟩
  -- Call 10: fe_isZero(a.z) -> a_inf
  obtain ⟨nb10, s10', rb10, hAt10', hSt10', hx0_10, _, hAgb10⟩ :=
    add_b10_summary good det hCode s₀ s10 hPre.spGe672 hPre.spLow hSt10 s10 hAt rfl
  have hA10' := gejMemAt_of_memAgree_all hA10 hAgb10 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB10' := gejMemAt_of_memAgree_all hB10 hAgb10 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hU1_10' := feMemAt_of_memAgree_all hU1_10 hAgb10 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hS1_10' := feMemAt_of_memAgree_all hS1_10 hAgb10 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hH_10'  := feMemAt_of_memAgree_all hH_10  hAgb10 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_10' := feMemAt_of_memAgree_all hRR_10 hAgb10 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc10, s11, rc10, hAt11, hW11, hAinf_0, hSp11, hCS11, hAg11⟩ :=
    call_fe_isZero good det sites.bl50 hFe.isZero s₀ s10' (aPtr + 64#64) a.z
      (AddNoWriteP s₀.regs.SP_EL0 maxD) hSt10'.walk (add_ptr_part_low hPre.aLow (off := 64) (by omega))
      (fun _ h => by rw [hSt10'.sp]; exact addNoWriteP_notScr hPre hIzLe h)
      (fun sp hW hLR hsp => (hPre.fePre sp hW hLR (hsp.trans hSt10'.sp)).2.2.1 _ (Or.inr (Or.inl (Or.inr (Or.inr rfl)))))
      hx0_10 hA10'.2.2 s10' hAt10' rfl
  rw [add_pcAt_step] at hAt11
  have hSt11 := addState_step_call hSt10' hPre.spGe672 hPre.spLow hW11 hSp11 hCS11 hAg11 (fun _ h => Or.inr (add_save_inFrame _ h))
  have hA11 := gejMemAt_of_memAgree_all hA10' hAg11 hNW_A
  have hB11 := gejMemAt_of_memAgree_all hB10' hAg11 hNW_B
  have hU1_11 := feMemAt_of_memAgree_all hU1_10' hAg11 (hNW_slot (by omega))
  have hS1_11 := feMemAt_of_memAgree_all hS1_10' hAg11 (hNW_slot (by omega))
  have hH_11  := feMemAt_of_memAgree_all hH_10'  hAg11 (hNW_slot (by omega))
  have hRR_11 := feMemAt_of_memAgree_all hRR_10' hAg11 (hNW_slot (by omega))
  have hE11 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s10 s11 :=
    fun q hq => (hAg11 q ⟨hq.1, Or.inl hq.2⟩).trans (hAgb10 q hq.1)
  -- Call 11: save a_inf -> x23, fe_isZero(b.z) -> b_inf
  obtain ⟨nb11, s11', rb11, hAt11', hSt11', hx0_11, hx23_11', _, hAgb11⟩ :=
    add_b11_summary good det hCode s₀ s11 hPre.spGe672 hPre.spLow hSt11 hAinf_0 s11 hAt11 rfl
  have hA11' := gejMemAt_of_memAgree_all hA11 hAgb11 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB11' := gejMemAt_of_memAgree_all hB11 hAgb11 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hU1_11' := feMemAt_of_memAgree_all hU1_11 hAgb11 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hS1_11' := feMemAt_of_memAgree_all hS1_11 hAgb11 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hH_11'  := feMemAt_of_memAgree_all hH_11  hAgb11 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_11' := feMemAt_of_memAgree_all hRR_11 hAgb11 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc11, s12, rc11, hAt12, hW12, hBinf_0, hSp12, hCS12, hAg12⟩ :=
    call_fe_isZero good det sites.bl53 hFe.isZero s₀ s11' (bPtr + 64#64) b.z
      (AddNoWriteP s₀.regs.SP_EL0 maxD) hSt11'.walk (add_ptr_part_low hPre.bLow (off := 64) (by omega))
      (fun _ h => by rw [hSt11'.sp]; exact addNoWriteP_notScr hPre hIzLe h)
      (fun sp hW hLR hsp => (hPre.fePre sp hW hLR (hsp.trans hSt11'.sp)).2.2.1 _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      hx0_11 hB11'.2.2 s11' hAt11' rfl
  rw [add_pcAt_step] at hAt12
  have hSt12 := addState_step_call hSt11' hPre.spGe672 hPre.spLow hW12 hSp12 hCS12 hAg12 (fun _ h => Or.inr (add_save_inFrame _ h))
  have hx23_12 := (hCS12 23 (by omega) (by omega)).trans hx23_11'
  have hA12 := gejMemAt_of_memAgree_all hA11' hAg12 hNW_A
  have hB12 := gejMemAt_of_memAgree_all hB11' hAg12 hNW_B
  have hU1_12 := feMemAt_of_memAgree_all hU1_11' hAg12 (hNW_slot (by omega))
  have hS1_12 := feMemAt_of_memAgree_all hS1_11' hAg12 (hNW_slot (by omega))
  have hH_12  := feMemAt_of_memAgree_all hH_11'  hAg12 (hNW_slot (by omega))
  have hRR_12 := feMemAt_of_memAgree_all hRR_11' hAg12 (hNW_slot (by omega))
  have hE12 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s10 s12 :=
    fun q hq => (hAg12 q ⟨hq.1, Or.inl hq.2⟩).trans ((hAgb11 q hq.1).trans (hE11 q hq))
  -- Call 12: save b_inf -> x22, fe_isZero(h[11]) -> h_zero
  obtain ⟨nb12, s12', rb12, hAt12', hSt12', hx0_12, hx22_12', hU12, hAgb12⟩ :=
    add_b12_summary good det hCode s₀ s12 hPre.spGe672 hPre.spLow hSt12 hBinf_0 s12 hAt12 rfl
  have hx23_12' := (hU12 23 (Or.inl rfl)).trans hx23_12
  have hA12' := gejMemAt_of_memAgree_all hA12 hAgb12 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB12' := gejMemAt_of_memAgree_all hB12 hAgb12 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hU1_12' := feMemAt_of_memAgree_all hU1_12 hAgb12 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hS1_12' := feMemAt_of_memAgree_all hS1_12 hAgb12 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hH_12'  := feMemAt_of_memAgree_all hH_12  hAgb12 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_12' := feMemAt_of_memAgree_all hRR_12 hAgb12 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc12, s13, rc12, hAt13, hW13, hHzero_0, hSp13, hCS13, hAg13⟩ :=
    call_fe_isZero good det sites.bl56 hFe.isZero s₀ s12' (addSlot s₀.regs.SP_EL0 11) h
      (AddNoWriteP s₀.regs.SP_EL0 maxD) hSt12'.walk (add_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => by rw [hSt12'.sp]; exact addNoWriteP_notScr hPre hIzLe h)
      (fun sp hW hLR hsp => (hPre.fePre sp hW hLR (hsp.trans hSt12'.sp)).2.2.1 _ (Or.inl ⟨_, by omega, rfl⟩))
      hx0_12 hH_12' s12' hAt12' rfl
  rw [add_pcAt_step] at hAt13
  have hSt13 := addState_step_call hSt12' hPre.spGe672 hPre.spLow hW13 hSp13 hCS13 hAg13 (fun _ h => Or.inr (add_save_inFrame _ h))
  have hx23_13 := (hCS13 23 (by omega) (by omega)).trans hx23_12'
  have hx22_13 := (hCS13 22 (by omega) (by omega)).trans hx22_12'
  have hA13 := gejMemAt_of_memAgree_all hA12' hAg13 hNW_A
  have hB13 := gejMemAt_of_memAgree_all hB12' hAg13 hNW_B
  have hU1_13 := feMemAt_of_memAgree_all hU1_12' hAg13 (hNW_slot (by omega))
  have hS1_13 := feMemAt_of_memAgree_all hS1_12' hAg13 (hNW_slot (by omega))
  have hH_13  := feMemAt_of_memAgree_all hH_12'  hAg13 (hNW_slot (by omega))
  have hRR_13 := feMemAt_of_memAgree_all hRR_12' hAg13 (hNW_slot (by omega))
  have hE13 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s10 s13 :=
    fun q hq => (hAg13 q ⟨hq.1, Or.inl hq.2⟩).trans ((hAgb12 q hq.1).trans (hE12 q hq))
  -- Call 13: save h_zero -> x24, fe_isZero(rr[10]) -> r_zero
  obtain ⟨nb13, s13', rb13, hAt13', hSt13', hx0_13, hx24_13', hU13, hAgb13⟩ :=
    add_b13_summary good det hCode s₀ s13 hPre.spGe672 hPre.spLow hSt13 hHzero_0 s13 hAt13 rfl
  have hx23_13' := (hU13 23 (Or.inr (Or.inl rfl))).trans hx23_13
  have hx22_13' := (hU13 22 (Or.inl rfl)).trans hx22_13
  have hA13' := gejMemAt_of_memAgree_all hA13 hAgb13 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB13' := gejMemAt_of_memAgree_all hB13 hAgb13 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hU1_13' := feMemAt_of_memAgree_all hU1_13 hAgb13 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hS1_13' := feMemAt_of_memAgree_all hS1_13 hAgb13 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hH_13'  := feMemAt_of_memAgree_all hH_13  hAgb13 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_13' := feMemAt_of_memAgree_all hRR_13 hAgb13 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc13, s14, rc13, hAt14, hW14, hRzero_0, hSp14, hCS14, hAg14⟩ :=
    call_fe_isZero good det sites.bl59 hFe.isZero s₀ s13' (addSlot s₀.regs.SP_EL0 10) rr
      (AddNoWriteP s₀.regs.SP_EL0 maxD) hSt13'.walk (add_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => by rw [hSt13'.sp]; exact addNoWriteP_notScr hPre hIzLe h)
      (fun sp hW hLR hsp => (hPre.fePre sp hW hLR (hsp.trans hSt13'.sp)).2.2.1 _ (Or.inl ⟨_, by omega, rfl⟩))
      hx0_13 hRR_13' s13' hAt13' rfl
  rw [add_pcAt_step] at hAt14
  have hSt14 := addState_step_call hSt13' hPre.spGe672 hPre.spLow hW14 hSp14 hCS14 hAg14 (fun _ h => Or.inr (add_save_inFrame _ h))
  have hx23_14 := (hCS14 23 (by omega) (by omega)).trans hx23_13'
  have hx22_14 := (hCS14 22 (by omega) (by omega)).trans hx22_13'
  have hx24_14 := (hCS14 24 (by omega) (by omega)).trans hx24_13'
  have hA14 := gejMemAt_of_memAgree_all hA13' hAg14 hNW_A
  have hB14 := gejMemAt_of_memAgree_all hB13' hAg14 hNW_B
  have hU1_14 := feMemAt_of_memAgree_all hU1_13' hAg14 (hNW_slot (by omega))
  have hS1_14 := feMemAt_of_memAgree_all hS1_13' hAg14 (hNW_slot (by omega))
  have hH_14  := feMemAt_of_memAgree_all hH_13'  hAg14 (hNW_slot (by omega))
  have hRR_14 := feMemAt_of_memAgree_all hRR_13' hAg14 (hNW_slot (by omega))
  have hE14 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s10 s14 :=
    fun q hq => (hAg14 q ⟨hq.1, Or.inl hq.2⟩).trans ((hAgb13 q hq.1).trans (hE13 q hq))
  -- Call 14: save r_zero -> x25, fe_sqr(hh[9], h[11]) -> hh
  obtain ⟨nb14, s14', rb14, hAt14', hSt14', hx0_14, hx1_14, hx25_14', hU14, hAgb14⟩ :=
    add_b14_summary good det hCode s₀ s14 hPre.spGe672 hPre.spLow hSt14 hRzero_0 s14 hAt14 rfl
  have hx23_14' := (hU14 23 (Or.inr (Or.inl rfl))).trans hx23_14
  have hx22_14' := (hU14 22 (Or.inl rfl)).trans hx22_14
  have hx24_14' := (hU14 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24_14
  have hA14' := gejMemAt_of_memAgree_all hA14 hAgb14 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB14' := gejMemAt_of_memAgree_all hB14 hAgb14 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hU1_14' := feMemAt_of_memAgree_all hU1_14 hAgb14 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hS1_14' := feMemAt_of_memAgree_all hS1_14 hAgb14 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hH_14'  := feMemAt_of_memAgree_all hH_14  hAgb14 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_14' := feMemAt_of_memAgree_all hRR_14 hAgb14 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc14, s15, rc14, hAt15, hW15, ⟨hh, hHH_15, _, hmHH⟩, hSp15, hCS15, hAg15⟩ :=
    call_fe_sqr good det sites.bl63 hFe.sqr s₀ s14' (addSlot s₀.regs.SP_EL0 9) (addSlot s₀.regs.SP_EL0 11) h
      (AddFrameP s₀.regs.SP_EL0 maxD 9) hSt14'.walk (add_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addFrameP_notDst h) (fun _ h => by rw [hSt14'.sp]; exact addFrameP_notScr hPre hSqrLe h)
      (fun sp hW hLR hsp => (hPre.fePre sp hW hLR (hsp.trans hSt14'.sp)).1 _ _ ⟨_, by omega, rfl⟩ (Or.inl ⟨_, by omega, rfl⟩))
      hx0_14 hx1_14 hH_14' s14' hAt14' rfl
  rw [add_pcAt_step] at hAt15
  have hSt15 := addState_step_call hSt14' hPre.spGe672 hPre.spLow hW15 hSp15 hCS15 hAg15 (addFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx23_15 := (hCS15 23 (by omega) (by omega)).trans hx23_14'
  have hx22_15 := (hCS15 22 (by omega) (by omega)).trans hx22_14'
  have hx24_15 := (hCS15 24 (by omega) (by omega)).trans hx24_14'
  have hx25_15 := (hCS15 25 (by omega) (by omega)).trans hx25_14'
  have hA15 := gejMemAt_of_memAgree_all hA14' hAg15 (addFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB15 := gejMemAt_of_memAgree_all hB14' hAg15 (addFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hU1_15 := feMemAt_of_memAgree_all hU1_14' hAg15 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hS1_15 := feMemAt_of_memAgree_all hS1_14' hAg15 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hH_15  := feMemAt_of_memAgree_all hH_14'  hAg15 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hRR_15 := feMemAt_of_memAgree_all hRR_14' hAg15 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE15 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s10 s15 :=
    fun q hq => (hAg15 q (addFrameP_ext (by omega) hPre.stackSplit q hq)).trans ((hAgb14 q hq.1).trans (hE14 q hq))
  -- Call 15: fe_mul(hhh[8], h[11], hh[9]) -> hhh
  obtain ⟨nb15, s15', rb15, hAt15', hSt15', hx0_15, hx1_15, hx2_15, hU15, hAgb15⟩ :=
    add_b15_summary good det hCode s₀ s15 hPre.spGe672 hPre.spLow hSt15 s15 hAt15 rfl
  have hx23_15' := (hU15 23 (Or.inr (Or.inl rfl))).trans hx23_15
  have hx22_15' := (hU15 22 (Or.inl rfl)).trans hx22_15
  have hx24_15' := (hU15 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24_15
  have hx25_15' := (hU15 25 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx25_15
  have hA15' := gejMemAt_of_memAgree_all hA15 hAgb15 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB15' := gejMemAt_of_memAgree_all hB15 hAgb15 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hU1_15' := feMemAt_of_memAgree_all hU1_15 hAgb15 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hS1_15' := feMemAt_of_memAgree_all hS1_15 hAgb15 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hH_15'  := feMemAt_of_memAgree_all hH_15  hAgb15 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_15' := feMemAt_of_memAgree_all hRR_15 hAgb15 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hHH_15' := feMemAt_of_memAgree_all hHH_15 hAgb15 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc15, s16, rc15, hAt16, hW16, ⟨hhh, hHHH_16, hCHHH, hmHHH⟩, hSp16, hCS16, hAg16⟩ :=
    call_fe_mul good det sites.bl67 hFe.mul s₀ s15' (addSlot s₀.regs.SP_EL0 8) (addSlot s₀.regs.SP_EL0 11) (addSlot s₀.regs.SP_EL0 9) h hh
      (AddFrameP s₀.regs.SP_EL0 maxD 8) hSt15'.walk
      (add_slot_low hPre.spGe672 hPre.spLow (by omega)) (add_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addFrameP_notDst h) (fun _ h => by rw [hSt15'.sp]; exact addFrameP_notScr hPre hMulLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt15'.sp)).2.1 _ _ _ ⟨_, by omega, rfl⟩
        (Or.inl ⟨_, by omega, rfl⟩) (Or.inl ⟨_, by omega, rfl⟩)).1)
      hx0_15 hx1_15 hx2_15 hH_15' hHH_15' s15' hAt15' rfl
  rw [add_pcAt_step] at hAt16
  have hSt16 := addState_step_call hSt15' hPre.spGe672 hPre.spLow hW16 hSp16 hCS16 hAg16 (addFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx23_16 := (hCS16 23 (by omega) (by omega)).trans hx23_15'
  have hx22_16 := (hCS16 22 (by omega) (by omega)).trans hx22_15'
  have hx24_16 := (hCS16 24 (by omega) (by omega)).trans hx24_15'
  have hx25_16 := (hCS16 25 (by omega) (by omega)).trans hx25_15'
  have hA16 := gejMemAt_of_memAgree_all hA15' hAg16 (addFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB16 := gejMemAt_of_memAgree_all hB15' hAg16 (addFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hU1_16 := feMemAt_of_memAgree_all hU1_15' hAg16 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hS1_16 := feMemAt_of_memAgree_all hS1_15' hAg16 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hH_16  := feMemAt_of_memAgree_all hH_15'  hAg16 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hRR_16 := feMemAt_of_memAgree_all hRR_15' hAg16 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hHH_16 := feMemAt_of_memAgree_all hHH_15' hAg16 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE16 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s10 s16 :=
    fun q hq => (hAg16 q (addFrameP_ext (by omega) hPre.stackSplit q hq)).trans ((hAgb15 q hq.1).trans (hE15 q hq))
  -- Call 16: fe_mul(v[7], u1[15], hh[9]) -> v
  obtain ⟨nb16, s16', rb16, hAt16', hSt16', hx0_16, hx1_16, hx2_16, hU16, hAgb16⟩ :=
    add_b16_summary good det hCode s₀ s16 hPre.spGe672 hPre.spLow hSt16 s16 hAt16 rfl
  have hx23_16' := (hU16 23 (Or.inr (Or.inl rfl))).trans hx23_16
  have hx22_16' := (hU16 22 (Or.inl rfl)).trans hx22_16
  have hx24_16' := (hU16 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24_16
  have hx25_16' := (hU16 25 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx25_16
  have hA16' := gejMemAt_of_memAgree_all hA16 hAgb16 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB16' := gejMemAt_of_memAgree_all hB16 hAgb16 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hU1_16' := feMemAt_of_memAgree_all hU1_16 hAgb16 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hS1_16' := feMemAt_of_memAgree_all hS1_16 hAgb16 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hH_16'  := feMemAt_of_memAgree_all hH_16  hAgb16 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_16' := feMemAt_of_memAgree_all hRR_16 hAgb16 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hHH_16' := feMemAt_of_memAgree_all hHH_16 hAgb16 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hHHH_16' := feMemAt_of_memAgree_all hHHH_16 hAgb16 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc16, s17, rc16, hAt17, hW17, ⟨v, hV_17, hCV, hmV⟩, hSp17, hCS17, hAg17⟩ :=
    call_fe_mul good det sites.bl71 hFe.mul s₀ s16' (addSlot s₀.regs.SP_EL0 7) (addSlot s₀.regs.SP_EL0 15) (addSlot s₀.regs.SP_EL0 9) u1 hh
      (AddFrameP s₀.regs.SP_EL0 maxD 7) hSt16'.walk
      (add_slot_low hPre.spGe672 hPre.spLow (by omega)) (add_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addFrameP_notDst h) (fun _ h => by rw [hSt16'.sp]; exact addFrameP_notScr hPre hMulLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt16'.sp)).2.1 _ _ _ ⟨_, by omega, rfl⟩
        (Or.inl ⟨_, by omega, rfl⟩) (Or.inl ⟨_, by omega, rfl⟩)).1)
      hx0_16 hx1_16 hx2_16 hU1_16' hHH_16' s16' hAt16' rfl
  rw [add_pcAt_step] at hAt17
  have hSt17 := addState_step_call hSt16' hPre.spGe672 hPre.spLow hW17 hSp17 hCS17 hAg17 (addFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx23_17 := (hCS17 23 (by omega) (by omega)).trans hx23_16'
  have hx22_17 := (hCS17 22 (by omega) (by omega)).trans hx22_16'
  have hx24_17 := (hCS17 24 (by omega) (by omega)).trans hx24_16'
  have hx25_17 := (hCS17 25 (by omega) (by omega)).trans hx25_16'
  have hA17 := gejMemAt_of_memAgree_all hA16' hAg17 (addFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB17 := gejMemAt_of_memAgree_all hB16' hAg17 (addFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hS1_17 := feMemAt_of_memAgree_all hS1_16' hAg17 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hH_17  := feMemAt_of_memAgree_all hH_16'  hAg17 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hRR_17 := feMemAt_of_memAgree_all hRR_16' hAg17 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hHHH_17 := feMemAt_of_memAgree_all hHHH_16' hAg17 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE17 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s10 s17 :=
    fun q hq => (hAg17 q (addFrameP_ext (by omega) hPre.stackSplit q hq)).trans ((hAgb16 q hq.1).trans (hE16 q hq))
  exact ⟨nb10 + nc10 + nb11 + nc11 + nb12 + nc12 + nb13 + nc13 + nb14 + nc14 + nb15 + nc15 + nb16 + nc16, s17,
    (((((((((((((rb10.append rc10).append rb11).append rc11).append rb12).append rc12).append rb13).append rc13).append rb14).append rc14).append rb15).append rc15).append rb16).append rc16),
    hAt17, hSt17, hA17, hB17, hS1_17, hH_17, hRR_17, hx23_17, hx22_17, hx24_17, hx25_17,
    ⟨hh, hhh, v, hmHH, hHHH_17, hCHHH, hmHHH, hV_17, hCV, hmV⟩, hE17⟩

/-! ### Phase 4 (`72 -> 96`): `gx0`, `gx1`, `gx2`, `gx3`, `t1_0`, `gy0` (sets `x26 = &gen`) -/

private theorem add_phase4 {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr gejDoublePC gejCmovPC a_inf b_inf h_zero r_zero : BitVec 64}
    {addrs : FeAddrs} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : GejAddSites E base addrs gejDoublePC gejCmovPC)
    (hFe : FeCallees E addrs stacks pres) (s₀ s17 : State) (a b : GejVal)
    (s1 h rr hhh v : Limbs4)
    (hPre : GejAddPre E stacks pres dblStack cmovStack dblPre cmovPre rPtr aPtr bPtr s₀)
    (hSt17 : AddState s₀ rPtr aPtr bPtr s17)
    (hA17 : GejMemAt s17 aPtr a) (hB17 : GejMemAt s17 bPtr b)
    (hS1_17 : FeMemAt s17 (addSlot s₀.regs.SP_EL0 13) s1)
    (hH_17  : FeMemAt s17 (addSlot s₀.regs.SP_EL0 11) h)
    (hRR_17 : FeMemAt s17 (addSlot s₀.regs.SP_EL0 10) rr)
    (hHHH_17 : FeMemAt s17 (addSlot s₀.regs.SP_EL0 8) hhh) (hCHHH : FeCanonical hhh)
    (hV_17   : FeMemAt s17 (addSlot s₀.regs.SP_EL0 7) v)   (hCV : FeCanonical v)
    (hx23 : gprAt s17 23 = a_inf) (hx22 : gprAt s17 22 = b_inf)
    (hx24 : gprAt s17 24 = h_zero) (hx25 : gprAt s17 25 = r_zero) :
    Contract E (pcAt base 72) (pcAt base 96) (fun s => s = s17)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        GejMemAt t aPtr a ∧ GejMemAt t bPtr b ∧
        FeMemAt t (addSlot s₀.regs.SP_EL0 13) s1 ∧
        FeMemAt t (addSlot s₀.regs.SP_EL0 11) h ∧
        FeMemAt t (addSlot s₀.regs.SP_EL0 8) hhh ∧
        gprAt t 23 = a_inf ∧ gprAt t 22 = b_inf ∧ gprAt t 24 = h_zero ∧ gprAt t 25 = r_zero ∧
        gprAt t 26 = addSlot s₀.regs.SP_EL0 3 ∧
        (∃ gx0 gx1 gx2 gx3 t1_0 gy0 : Limbs4,
          gx0.val % secpP = (rr.val * rr.val) % secpP ∧
          (gx1.val + hhh.val) % secpP = gx0.val % secpP ∧
          (gx2.val + v.val) % secpP = gx1.val % secpP ∧
          FeMemAt t (addSlot s₀.regs.SP_EL0 3) gx3 ∧ FeCanonical gx3 ∧ (gx3.val + v.val) % secpP = gx2.val % secpP ∧
          (t1_0.val + gx3.val) % secpP = v.val % secpP ∧
          FeMemAt t (addSlot s₀.regs.SP_EL0 4) gy0 ∧ FeCanonical gy0 ∧ gy0.val % secpP = (rr.val * t1_0.val) % secpP) ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + gejAddCalleeStack stacks dblStack cmovStack) q) s17 t) := by
  intro s hAt heq; subst s
  let maxD := gejAddCalleeStack stacks dblStack cmovStack
  have hSqrLe : stacks.sqr ≤ maxD := Nat.le_max_left _ _
  have hMulLe : stacks.mul ≤ maxD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hSubLe : stacks.sub ≤ maxD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hANotS := add_ptr_notStack hPre hPre.aDisjFrame hPre.aDisjScratch hPre.aLow
  have hBNotS := add_ptr_notStack hPre hPre.bDisjFrame hPre.bDisjScratch hPre.bLow
  -- Call 17: fe_sqr(gen.x[3], rr[10]) -> gx0, sets x26 = slot 3
  obtain ⟨nb17, s17', rb17, hAt17', hSt17', hx0_17, hx1_17, hx26_17', hU17, hAgb17⟩ :=
    add_b17_summary good det hCode s₀ s17 hPre.spGe672 hPre.spLow hSt17 s17 hAt rfl
  have hx23_17' := (hU17 23 (Or.inr (Or.inl rfl))).trans hx23
  have hx22_17' := (hU17 22 (Or.inl rfl)).trans hx22
  have hx24_17' := (hU17 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24
  have hx25_17' := (hU17 25 (Or.inr (Or.inr (Or.inr rfl)))).trans hx25
  have hA17' := gejMemAt_of_memAgree_all hA17 hAgb17 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB17' := gejMemAt_of_memAgree_all hB17 hAgb17 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hS1_17' := feMemAt_of_memAgree_all hS1_17 hAgb17 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hH_17'  := feMemAt_of_memAgree_all hH_17  hAgb17 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_17' := feMemAt_of_memAgree_all hRR_17 hAgb17 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hHHH_17' := feMemAt_of_memAgree_all hHHH_17 hAgb17 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hV_17'   := feMemAt_of_memAgree_all hV_17   hAgb17 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc17, s18, rc17, hAt18, hW18, ⟨gx0, hGX0_18, hCGX0, hmGX0⟩, hSp18, hCS18, hAg18⟩ :=
    call_fe_sqr good det sites.bl75 hFe.sqr s₀ s17' (addSlot s₀.regs.SP_EL0 3) (addSlot s₀.regs.SP_EL0 10) rr
      (AddFrameP s₀.regs.SP_EL0 maxD 3) hSt17'.walk (add_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addFrameP_notDst h) (fun _ h => by rw [hSt17'.sp]; exact addFrameP_notScr hPre hSqrLe h)
      (fun sp hW hLR hsp => (hPre.fePre sp hW hLR (hsp.trans hSt17'.sp)).1 _ _ ⟨_, by omega, rfl⟩ (Or.inl ⟨_, by omega, rfl⟩))
      hx0_17 hx1_17 hRR_17' s17' hAt17' rfl
  rw [add_pcAt_step] at hAt18
  have hSt18 := addState_step_call hSt17' hPre.spGe672 hPre.spLow hW18 hSp18 hCS18 hAg18 (addFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx23_18 := (hCS18 23 (by omega) (by omega)).trans hx23_17'
  have hx22_18 := (hCS18 22 (by omega) (by omega)).trans hx22_17'
  have hx24_18 := (hCS18 24 (by omega) (by omega)).trans hx24_17'
  have hx25_18 := (hCS18 25 (by omega) (by omega)).trans hx25_17'
  have hx26_18 := (hCS18 26 (by omega) (by omega)).trans hx26_17'
  have hA18 := gejMemAt_of_memAgree_all hA17' hAg18 (addFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB18 := gejMemAt_of_memAgree_all hB17' hAg18 (addFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hS1_18 := feMemAt_of_memAgree_all hS1_17' hAg18 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hH_18  := feMemAt_of_memAgree_all hH_17'  hAg18 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hRR_18 := feMemAt_of_memAgree_all hRR_17' hAg18 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hHHH_18 := feMemAt_of_memAgree_all hHHH_17' hAg18 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hV_18   := feMemAt_of_memAgree_all hV_17'   hAg18 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE18 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s17 s18 :=
    fun q hq => (hAg18 q (addFrameP_ext (by omega) hPre.stackSplit q hq)).trans (hAgb17 q hq.1)
  -- Call 18: fe_sub(gen.x[3], gen.x[3], hhh[8]) -> gx1
  obtain ⟨nb18, s18', rb18, hAt18', hSt18', hx0_18, hx1_18, hx2_18, hU18, hAgb18⟩ :=
    add_b18_summary good det hCode s₀ s18 hPre.spGe672 hPre.spLow hSt18 s18 hAt18 rfl
  have hx23_18' := (hU18 23 (Or.inr (Or.inl rfl))).trans hx23_18
  have hx22_18' := (hU18 22 (Or.inl rfl)).trans hx22_18
  have hx24_18' := (hU18 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24_18
  have hx25_18' := (hU18 25 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx25_18
  have hx26_18' := (hU18 26 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hx26_18
  have hA18' := gejMemAt_of_memAgree_all hA18 hAgb18 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB18' := gejMemAt_of_memAgree_all hB18 hAgb18 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hS1_18' := feMemAt_of_memAgree_all hS1_18 hAgb18 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hH_18'  := feMemAt_of_memAgree_all hH_18  hAgb18 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_18' := feMemAt_of_memAgree_all hRR_18 hAgb18 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hHHH_18' := feMemAt_of_memAgree_all hHHH_18 hAgb18 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hV_18'   := feMemAt_of_memAgree_all hV_18   hAgb18 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hGX0_18' := feMemAt_of_memAgree_all hGX0_18 hAgb18 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc18, s19, rc18, hAt19, hW19, ⟨gx1, hGX1_19, hCGX1, hmGX1⟩, hSp19, hCS19, hAg19⟩ :=
    call_fe_sub good det sites.bl79 hFe.sub s₀ s18' (addSlot s₀.regs.SP_EL0 3) (addSlot s₀.regs.SP_EL0 3) (addSlot s₀.regs.SP_EL0 8) gx0 hhh
      (AddFrameP s₀.regs.SP_EL0 maxD 3) hSt18'.walk
      (add_slot_low hPre.spGe672 hPre.spLow (by omega)) (add_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addFrameP_notDst h) (fun _ h => by rw [hSt18'.sp]; exact addFrameP_notScr hPre hSubLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt18'.sp)).2.1 _ _ _ ⟨_, by omega, rfl⟩
        (Or.inl ⟨_, by omega, rfl⟩) (Or.inl ⟨_, by omega, rfl⟩)).2)
      hx0_18 hx1_18 hx2_18 hGX0_18' hHHH_18' hCGX0 hCHHH s18' hAt18' rfl
  rw [add_pcAt_step] at hAt19
  have hSt19 := addState_step_call hSt18' hPre.spGe672 hPre.spLow hW19 hSp19 hCS19 hAg19 (addFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx23_19 := (hCS19 23 (by omega) (by omega)).trans hx23_18'
  have hx22_19 := (hCS19 22 (by omega) (by omega)).trans hx22_18'
  have hx24_19 := (hCS19 24 (by omega) (by omega)).trans hx24_18'
  have hx25_19 := (hCS19 25 (by omega) (by omega)).trans hx25_18'
  have hx26_19 := (hCS19 26 (by omega) (by omega)).trans hx26_18'
  have hA19 := gejMemAt_of_memAgree_all hA18' hAg19 (addFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB19 := gejMemAt_of_memAgree_all hB18' hAg19 (addFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hS1_19 := feMemAt_of_memAgree_all hS1_18' hAg19 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hH_19  := feMemAt_of_memAgree_all hH_18'  hAg19 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hRR_19 := feMemAt_of_memAgree_all hRR_18' hAg19 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hHHH_19 := feMemAt_of_memAgree_all hHHH_18' hAg19 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hV_19   := feMemAt_of_memAgree_all hV_18'   hAg19 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE19 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s17 s19 :=
    fun q hq => (hAg19 q (addFrameP_ext (by omega) hPre.stackSplit q hq)).trans ((hAgb18 q hq.1).trans (hE18 q hq))
  -- Call 19: fe_sub(gen.x[3], gen.x[3], v[7]) -> gx2
  obtain ⟨nb19, s19', rb19, hAt19', hSt19', hx0_19, hx1_19, hx2_19, hU19, hAgb19⟩ :=
    add_b19_summary good det hCode s₀ s19 hPre.spGe672 hPre.spLow hSt19 s19 hAt19 rfl
  have hx23_19' := (hU19 23 (Or.inr (Or.inl rfl))).trans hx23_19
  have hx22_19' := (hU19 22 (Or.inl rfl)).trans hx22_19
  have hx24_19' := (hU19 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24_19
  have hx25_19' := (hU19 25 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx25_19
  have hx26_19' := (hU19 26 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hx26_19
  have hA19' := gejMemAt_of_memAgree_all hA19 hAgb19 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB19' := gejMemAt_of_memAgree_all hB19 hAgb19 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hS1_19' := feMemAt_of_memAgree_all hS1_19 hAgb19 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hH_19'  := feMemAt_of_memAgree_all hH_19  hAgb19 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_19' := feMemAt_of_memAgree_all hRR_19 hAgb19 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hHHH_19' := feMemAt_of_memAgree_all hHHH_19 hAgb19 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hV_19'   := feMemAt_of_memAgree_all hV_19   hAgb19 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hGX1_19' := feMemAt_of_memAgree_all hGX1_19 hAgb19 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc19, s20, rc19, hAt20, hW20, ⟨gx2, hGX2_20, hCGX2, hmGX2⟩, hSp20, hCS20, hAg20⟩ :=
    call_fe_sub good det sites.bl83 hFe.sub s₀ s19' (addSlot s₀.regs.SP_EL0 3) (addSlot s₀.regs.SP_EL0 3) (addSlot s₀.regs.SP_EL0 7) gx1 v
      (AddFrameP s₀.regs.SP_EL0 maxD 3) hSt19'.walk
      (add_slot_low hPre.spGe672 hPre.spLow (by omega)) (add_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addFrameP_notDst h) (fun _ h => by rw [hSt19'.sp]; exact addFrameP_notScr hPre hSubLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt19'.sp)).2.1 _ _ _ ⟨_, by omega, rfl⟩
        (Or.inl ⟨_, by omega, rfl⟩) (Or.inl ⟨_, by omega, rfl⟩)).2)
      hx0_19 hx1_19 hx2_19 hGX1_19' hV_19' hCGX1 hCV s19' hAt19' rfl
  rw [add_pcAt_step] at hAt20
  have hSt20 := addState_step_call hSt19' hPre.spGe672 hPre.spLow hW20 hSp20 hCS20 hAg20 (addFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx23_20 := (hCS20 23 (by omega) (by omega)).trans hx23_19'
  have hx22_20 := (hCS20 22 (by omega) (by omega)).trans hx22_19'
  have hx24_20 := (hCS20 24 (by omega) (by omega)).trans hx24_19'
  have hx25_20 := (hCS20 25 (by omega) (by omega)).trans hx25_19'
  have hx26_20 := (hCS20 26 (by omega) (by omega)).trans hx26_19'
  have hA20 := gejMemAt_of_memAgree_all hA19' hAg20 (addFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB20 := gejMemAt_of_memAgree_all hB19' hAg20 (addFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hS1_20 := feMemAt_of_memAgree_all hS1_19' hAg20 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hH_20  := feMemAt_of_memAgree_all hH_19'  hAg20 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hRR_20 := feMemAt_of_memAgree_all hRR_19' hAg20 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hHHH_20 := feMemAt_of_memAgree_all hHHH_19' hAg20 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hV_20   := feMemAt_of_memAgree_all hV_19'   hAg20 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE20 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s17 s20 :=
    fun q hq => (hAg20 q (addFrameP_ext (by omega) hPre.stackSplit q hq)).trans ((hAgb19 q hq.1).trans (hE19 q hq))
  -- Call 20: fe_sub(gen.x[3], gen.x[3], v[7]) -> gx3
  obtain ⟨nb20, s20', rb20, hAt20', hSt20', hx0_20, hx1_20, hx2_20, hU20, hAgb20⟩ :=
    add_b20_summary good det hCode s₀ s20 hPre.spGe672 hPre.spLow hSt20 s20 hAt20 rfl
  have hx23_20' := (hU20 23 (Or.inr (Or.inl rfl))).trans hx23_20
  have hx22_20' := (hU20 22 (Or.inl rfl)).trans hx22_20
  have hx24_20' := (hU20 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24_20
  have hx25_20' := (hU20 25 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx25_20
  have hx26_20' := (hU20 26 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hx26_20
  have hA20' := gejMemAt_of_memAgree_all hA20 hAgb20 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB20' := gejMemAt_of_memAgree_all hB20 hAgb20 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hS1_20' := feMemAt_of_memAgree_all hS1_20 hAgb20 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hH_20'  := feMemAt_of_memAgree_all hH_20  hAgb20 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_20' := feMemAt_of_memAgree_all hRR_20 hAgb20 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hHHH_20' := feMemAt_of_memAgree_all hHHH_20 hAgb20 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hV_20'   := feMemAt_of_memAgree_all hV_20   hAgb20 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hGX2_20' := feMemAt_of_memAgree_all hGX2_20 hAgb20 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc20, s21, rc20, hAt21, hW21, ⟨gx3, hGX3_21, hCGX3, hmGX3⟩, hSp21, hCS21, hAg21⟩ :=
    call_fe_sub good det sites.bl87 hFe.sub s₀ s20' (addSlot s₀.regs.SP_EL0 3) (addSlot s₀.regs.SP_EL0 3) (addSlot s₀.regs.SP_EL0 7) gx2 v
      (AddFrameP s₀.regs.SP_EL0 maxD 3) hSt20'.walk
      (add_slot_low hPre.spGe672 hPre.spLow (by omega)) (add_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addFrameP_notDst h) (fun _ h => by rw [hSt20'.sp]; exact addFrameP_notScr hPre hSubLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt20'.sp)).2.1 _ _ _ ⟨_, by omega, rfl⟩
        (Or.inl ⟨_, by omega, rfl⟩) (Or.inl ⟨_, by omega, rfl⟩)).2)
      hx0_20 hx1_20 hx2_20 hGX2_20' hV_20' hCGX2 hCV s20' hAt20' rfl
  rw [add_pcAt_step] at hAt21
  have hSt21 := addState_step_call hSt20' hPre.spGe672 hPre.spLow hW21 hSp21 hCS21 hAg21 (addFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx23_21 := (hCS21 23 (by omega) (by omega)).trans hx23_20'
  have hx22_21 := (hCS21 22 (by omega) (by omega)).trans hx22_20'
  have hx24_21 := (hCS21 24 (by omega) (by omega)).trans hx24_20'
  have hx25_21 := (hCS21 25 (by omega) (by omega)).trans hx25_20'
  have hx26_21 := (hCS21 26 (by omega) (by omega)).trans hx26_20'
  have hA21 := gejMemAt_of_memAgree_all hA20' hAg21 (addFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB21 := gejMemAt_of_memAgree_all hB20' hAg21 (addFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hS1_21 := feMemAt_of_memAgree_all hS1_20' hAg21 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hH_21  := feMemAt_of_memAgree_all hH_20'  hAg21 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hRR_21 := feMemAt_of_memAgree_all hRR_20' hAg21 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hHHH_21 := feMemAt_of_memAgree_all hHHH_20' hAg21 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hV_21   := feMemAt_of_memAgree_all hV_20'   hAg21 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE21 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s17 s21 :=
    fun q hq => (hAg21 q (addFrameP_ext (by omega) hPre.stackSplit q hq)).trans ((hAgb20 q hq.1).trans (hE20 q hq))
  -- Call 21: fe_sub(t1[6], v[7], gen.x[3]) -> t1_0
  obtain ⟨nb21, s21', rb21, hAt21', hSt21', hx0_21, hx1_21, hx2_21, hU21, hAgb21⟩ :=
    add_b21_summary good det hCode s₀ s21 hPre.spGe672 hPre.spLow hSt21 s21 hAt21 rfl
  have hx23_21' := (hU21 23 (Or.inr (Or.inl rfl))).trans hx23_21
  have hx22_21' := (hU21 22 (Or.inl rfl)).trans hx22_21
  have hx24_21' := (hU21 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24_21
  have hx25_21' := (hU21 25 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx25_21
  have hx26_21' := (hU21 26 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hx26_21
  have hA21' := gejMemAt_of_memAgree_all hA21 hAgb21 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB21' := gejMemAt_of_memAgree_all hB21 hAgb21 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hS1_21' := feMemAt_of_memAgree_all hS1_21 hAgb21 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hH_21'  := feMemAt_of_memAgree_all hH_21  hAgb21 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_21' := feMemAt_of_memAgree_all hRR_21 hAgb21 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hHHH_21' := feMemAt_of_memAgree_all hHHH_21 hAgb21 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hV_21'   := feMemAt_of_memAgree_all hV_21   hAgb21 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hGX3_21' := feMemAt_of_memAgree_all hGX3_21 hAgb21 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc21, s22, rc21, hAt22, hW22, ⟨t1_0, hT10_22, _, hmT10⟩, hSp22, hCS22, hAg22⟩ :=
    call_fe_sub good det sites.bl91 hFe.sub s₀ s21' (addSlot s₀.regs.SP_EL0 6) (addSlot s₀.regs.SP_EL0 7) (addSlot s₀.regs.SP_EL0 3) v gx3
      (AddFrameP s₀.regs.SP_EL0 maxD 6) hSt21'.walk
      (add_slot_low hPre.spGe672 hPre.spLow (by omega)) (add_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addFrameP_notDst h) (fun _ h => by rw [hSt21'.sp]; exact addFrameP_notScr hPre hSubLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt21'.sp)).2.1 _ _ _ ⟨_, by omega, rfl⟩
        (Or.inl ⟨_, by omega, rfl⟩) (Or.inl ⟨_, by omega, rfl⟩)).2)
      hx0_21 hx1_21 hx2_21 hV_21' hGX3_21' hCV hCGX3 s21' hAt21' rfl
  rw [add_pcAt_step] at hAt22
  have hSt22 := addState_step_call hSt21' hPre.spGe672 hPre.spLow hW22 hSp22 hCS22 hAg22 (addFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx23_22 := (hCS22 23 (by omega) (by omega)).trans hx23_21'
  have hx22_22 := (hCS22 22 (by omega) (by omega)).trans hx22_21'
  have hx24_22 := (hCS22 24 (by omega) (by omega)).trans hx24_21'
  have hx25_22 := (hCS22 25 (by omega) (by omega)).trans hx25_21'
  have hx26_22 := (hCS22 26 (by omega) (by omega)).trans hx26_21'
  have hA22 := gejMemAt_of_memAgree_all hA21' hAg22 (addFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB22 := gejMemAt_of_memAgree_all hB21' hAg22 (addFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hS1_22 := feMemAt_of_memAgree_all hS1_21' hAg22 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hH_22  := feMemAt_of_memAgree_all hH_21'  hAg22 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hRR_22 := feMemAt_of_memAgree_all hRR_21' hAg22 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hHHH_22 := feMemAt_of_memAgree_all hHHH_21' hAg22 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hGX3_22 := feMemAt_of_memAgree_all hGX3_21' hAg22 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE22 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s17 s22 :=
    fun q hq => (hAg22 q (addFrameP_ext (by omega) hPre.stackSplit q hq)).trans ((hAgb21 q hq.1).trans (hE21 q hq))
  -- Call 22: fe_mul(gen.y[4], rr[10], t1[6]) -> gy0
  obtain ⟨nb22, s22', rb22, hAt22', hSt22', hx0_22, hx1_22, hx2_22, hU22, hAgb22⟩ :=
    add_b22_summary good det hCode s₀ s22 hPre.spGe672 hPre.spLow hSt22 hx26_22 s22 hAt22 rfl
  have hx23_22' := (hU22 23 (Or.inr (Or.inl rfl))).trans hx23_22
  have hx22_22' := (hU22 22 (Or.inl rfl)).trans hx22_22
  have hx24_22' := (hU22 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24_22
  have hx25_22' := (hU22 25 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx25_22
  have hx26_22' := (hU22 26 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hx26_22
  have hA22' := gejMemAt_of_memAgree_all hA22 hAgb22 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB22' := gejMemAt_of_memAgree_all hB22 hAgb22 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hS1_22' := feMemAt_of_memAgree_all hS1_22 hAgb22 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hH_22'  := feMemAt_of_memAgree_all hH_22  hAgb22 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_22' := feMemAt_of_memAgree_all hRR_22 hAgb22 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hHHH_22' := feMemAt_of_memAgree_all hHHH_22 hAgb22 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hGX3_22' := feMemAt_of_memAgree_all hGX3_22 hAgb22 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hT10_22' := feMemAt_of_memAgree_all hT10_22 hAgb22 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc22, s23, rc22, hAt23, hW23, ⟨gy0, hGY0_23, hCGY0, hmGY0⟩, hSp23, hCS23, hAg23⟩ :=
    call_fe_mul good det sites.bl95 hFe.mul s₀ s22' (addSlot s₀.regs.SP_EL0 4) (addSlot s₀.regs.SP_EL0 10) (addSlot s₀.regs.SP_EL0 6) rr t1_0
      (AddFrameP s₀.regs.SP_EL0 maxD 4) hSt22'.walk
      (add_slot_low hPre.spGe672 hPre.spLow (by omega)) (add_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addFrameP_notDst h) (fun _ h => by rw [hSt22'.sp]; exact addFrameP_notScr hPre hMulLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt22'.sp)).2.1 _ _ _ ⟨_, by omega, rfl⟩
        (Or.inl ⟨_, by omega, rfl⟩) (Or.inl ⟨_, by omega, rfl⟩)).1)
      hx0_22 hx1_22 hx2_22 hRR_22' hT10_22' s22' hAt22' rfl
  rw [add_pcAt_step] at hAt23
  have hSt23 := addState_step_call hSt22' hPre.spGe672 hPre.spLow hW23 hSp23 hCS23 hAg23 (addFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx23_23 := (hCS23 23 (by omega) (by omega)).trans hx23_22'
  have hx22_23 := (hCS23 22 (by omega) (by omega)).trans hx22_22'
  have hx24_23 := (hCS23 24 (by omega) (by omega)).trans hx24_22'
  have hx25_23 := (hCS23 25 (by omega) (by omega)).trans hx25_22'
  have hx26_23 := (hCS23 26 (by omega) (by omega)).trans hx26_22'
  have hA23 := gejMemAt_of_memAgree_all hA22' hAg23 (addFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB23 := gejMemAt_of_memAgree_all hB22' hAg23 (addFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hS1_23 := feMemAt_of_memAgree_all hS1_22' hAg23 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hH_23  := feMemAt_of_memAgree_all hH_22'  hAg23 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hHHH_23 := feMemAt_of_memAgree_all hHHH_22' hAg23 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hGX3_23 := feMemAt_of_memAgree_all hGX3_22' hAg23 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE23 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s17 s23 :=
    fun q hq => (hAg23 q (addFrameP_ext (by omega) hPre.stackSplit q hq)).trans ((hAgb22 q hq.1).trans (hE22 q hq))
  exact ⟨nb17 + nc17 + nb18 + nc18 + nb19 + nc19 + nb20 + nc20 + nb21 + nc21 + nb22 + nc22, s23,
    (((((((((((rb17.append rc17).append rb18).append rc18).append rb19).append rc19).append rb20).append rc20).append rb21).append rc21).append rb22).append rc22),
    hAt23, hSt23, hA23, hB23, hS1_23, hH_23, hHHH_23, hx23_23, hx22_23, hx24_23, hx25_23, hx26_23,
    ⟨gx0, gx1, gx2, gx3, t1_0, gy0, hmGX0, hmGX1, hmGX2, hGX3_23, hCGX3, hmGX3, hmT10, hGY0_23, hCGY0, hmGY0⟩, hE23⟩

/-! ### Phase 5 (`96 -> 115`): `t1_1`, `gy1`, `t1_2`, `gz`, `dbl` -/

private def AddGejFrameP (sp0 : BitVec 64) (maxD : Nat) (dst : Nat) (va : BitVec 64) : Prop :=
  (¬ InRange (addSlot sp0 dst) 96 va ∧ ¬ InStackScratch sp0 (672 + maxD) va) ∨
  (InRange (sp0 - 672#64) 672 va ∧ ¬ InRange (addSlot sp0 dst) 96 va)

private theorem addGejFrameP_notDst {sp0 : BitVec 64} {maxD dst : Nat} {va : BitVec 64}
    (h : AddGejFrameP sp0 maxD dst va) : ¬ InRange (addSlot sp0 dst) 96 va := by
  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact h1
  · exact h2

private theorem addGejFrameP_notScr {E : Env} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    {rPtr aPtr bPtr : BitVec 64} {s₀ : State}
    (hPre : GejAddPre E stacks pres dblStack cmovStack dblPre cmovPre rPtr aPtr bPtr s₀)
    {d dst : Nat} (hd : d ≤ gejAddCalleeStack stacks dblStack cmovStack)
    {va : BitVec 64} (h : AddGejFrameP s₀.regs.SP_EL0 (gejAddCalleeStack stacks dblStack cmovStack) dst va) :
    ¬ InStackScratch (s₀.regs.SP_EL0 - 672#64) d va := by
  rcases h with ⟨_, hnot⟩ | ⟨hfr, _⟩
  · intro hscr; exact hnot (hPre.scratchSplit d hd va hscr)
  · intro hscr; exact hPre.frameDisjScratch d hd va hfr hscr

private theorem addGejFrameP_save {s₀ : State} {maxD dst : Nat}
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55) (hdst : dst + 3 ≤ 18) :
    ∀ va, InRange (s₀.regs.SP_EL0 - 96#64) 96 va → AddGejFrameP s₀.regs.SP_EL0 maxD dst va := by
  intro va hva
  right; exact ⟨add_save_inFrame s₀.regs.SP_EL0 hva, fun h => add_save_disj_gej hGe hLow hdst va h hva⟩

private theorem addGejFrameP_gej {s₀ : State} {maxD dst k : Nat}
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hdst : dst + 3 ≤ 18) (hk : k + 3 ≤ 18) (hsep : k + 3 ≤ dst ∨ dst + 3 ≤ k) :
    ∀ va, InRange (addSlot s₀.regs.SP_EL0 k) 96 va → Untagged va ∧ AddGejFrameP s₀.regs.SP_EL0 maxD dst va := by
  intro va hva
  exact ⟨add_gej_untagged hGe hLow hk hva,
    Or.inr ⟨add_gej_inFrame s₀.regs.SP_EL0 hk hva, fun h => add_gej_disj_gej hGe hLow hk hdst hsep va hva h⟩⟩

private theorem addGejFrameP_ptr {s₀ : State} {maxD dst : Nat} {p : BitVec 64}
    (hLow : p.toNat + 96 ≤ 2 ^ 55) (hDisj : DisjointRange p 96 (s₀.regs.SP_EL0 - 672#64) 672)
    (hDisjS : ∀ va, InRange p 96 va → ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) va)
    (hdst : dst + 3 ≤ 18) :
    ∀ va, InRange p 96 va → Untagged va ∧ AddGejFrameP s₀.regs.SP_EL0 maxD dst va := by
  intro va hva
  exact ⟨untagged_of_inRange hLow hva,
    Or.inl ⟨fun h => hDisj va hva (add_gej_inFrame s₀.regs.SP_EL0 hdst h), hDisjS va hva⟩⟩

private theorem addGejFrameP_ext {s₀ : State} {maxD dst : Nat} (hdst : dst + 3 ≤ 18)
    (hSplit : ∀ va, InRange (s₀.regs.SP_EL0 - 672#64) 672 va → InStackScratch s₀.regs.SP_EL0 (672 + maxD) va) :
    ∀ va, Untagged va ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) va →
      Untagged va ∧ AddGejFrameP s₀.regs.SP_EL0 maxD dst va := by
  intro va ⟨hu, hnot⟩
  exact ⟨hu, Or.inl ⟨fun h => hnot (hSplit va (add_gej_inFrame s₀.regs.SP_EL0 hdst h)), hnot⟩⟩

private theorem add_phase5 {E : Env} [FL : FieldLaw Fp] (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr gejDoublePC gejCmovPC a_inf b_inf h_zero r_zero : BitVec 64}
    {addrs : FeAddrs} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : GejAddSites E base addrs gejDoublePC gejCmovPC)
    (hFe : FeCallees E addrs stacks pres) (hDbl : GejDoubleCalleeContract E gejDoublePC dblStack dblPre)
    (s₀ s23 : State) (a b : GejVal) (hCA : GejCanonical a)
    (s1 h hhh gx3 gy0 : Limbs4) (_hCGX3 : FeCanonical gx3) (hCGY0 : FeCanonical gy0)
    (hPre : GejAddPre E stacks pres dblStack cmovStack dblPre cmovPre rPtr aPtr bPtr s₀)
    (hSt23 : AddState s₀ rPtr aPtr bPtr s23)
    (hA23 : GejMemAt s23 aPtr a) (hB23 : GejMemAt s23 bPtr b)
    (hS1_23 : FeMemAt s23 (addSlot s₀.regs.SP_EL0 13) s1)
    (hH_23  : FeMemAt s23 (addSlot s₀.regs.SP_EL0 11) h)
    (hHHH_23 : FeMemAt s23 (addSlot s₀.regs.SP_EL0 8) hhh)
    (hGX3_23 : FeMemAt s23 (addSlot s₀.regs.SP_EL0 3) gx3)
    (hGY0_23 : FeMemAt s23 (addSlot s₀.regs.SP_EL0 4) gy0)
    (hx23 : gprAt s23 23 = a_inf) (hx22 : gprAt s23 22 = b_inf)
    (hx24 : gprAt s23 24 = h_zero) (hx25 : gprAt s23 25 = r_zero)
    (hx26 : gprAt s23 26 = addSlot s₀.regs.SP_EL0 3) :
    Contract E (pcAt base 96) (pcAt base 115) (fun s => s = s23)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        GejMemAt t aPtr a ∧ GejMemAt t bPtr b ∧
        gprAt t 23 = a_inf ∧ gprAt t 22 = b_inf ∧ gprAt t 24 = h_zero ∧ gprAt t 25 = r_zero ∧
        (∃ t1_1 gy1 t1_2 gz : Limbs4, ∃ dbl : GejVal,
          t1_1.val % secpP = (s1.val * hhh.val) % secpP ∧
          FeCanonical gy1 ∧ (gy1.val + t1_1.val) % secpP = gy0.val % secpP ∧
          t1_2.val % secpP = (a.z.val * b.z.val) % secpP ∧
          FeCanonical gz ∧ gz.val % secpP = (t1_2.val * h.val) % secpP ∧
          GejMemAt t (addSlot s₀.regs.SP_EL0 3) { x := gx3, y := gy1, z := gz } ∧
          GejMemAt t (addSlot s₀.regs.SP_EL0 0) dbl ∧ GejCanonical dbl ∧ dbl.toJacPt = jacDouble a.toJacPt) ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + gejAddCalleeStack stacks dblStack cmovStack) q) s23 t) := by
  intro s hAt heq; subst s
  let maxD := gejAddCalleeStack stacks dblStack cmovStack
  have hMulLe : stacks.mul ≤ maxD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hSubLe : stacks.sub ≤ maxD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hDblLe : dblStack ≤ maxD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
  have hANotS := add_ptr_notStack hPre hPre.aDisjFrame hPre.aDisjScratch hPre.aLow
  have hBNotS := add_ptr_notStack hPre hPre.bDisjFrame hPre.bDisjScratch hPre.bLow
  -- Call 23: fe_mul(t1[6], s1[13], hhh[8]) -> t1_1
  obtain ⟨nb23, s23', rb23, hAt23', hSt23', hx0_23, hx1_23, hx2_23, hU23, hAgb23⟩ :=
    add_b23_summary good det hCode s₀ s23 hPre.spGe672 hPre.spLow hSt23 s23 hAt rfl
  have hx23_23' := (hU23 23 (Or.inr (Or.inl rfl))).trans hx23
  have hx22_23' := (hU23 22 (Or.inl rfl)).trans hx22
  have hx24_23' := (hU23 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24
  have hx25_23' := (hU23 25 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx25
  have hx26_23' := (hU23 26 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hx26
  have hA23' := gejMemAt_of_memAgree_all hA23 hAgb23 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB23' := gejMemAt_of_memAgree_all hB23 hAgb23 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hS1_23' := feMemAt_of_memAgree_all hS1_23 hAgb23 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hH_23'  := feMemAt_of_memAgree_all hH_23  hAgb23 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hHHH_23' := feMemAt_of_memAgree_all hHHH_23 hAgb23 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hGX3_23' := feMemAt_of_memAgree_all hGX3_23 hAgb23 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hGY0_23' := feMemAt_of_memAgree_all hGY0_23 hAgb23 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc23, s24, rc23, hAt24, hW24, ⟨t1_1, hT11_24, hCT11, hmT11⟩, hSp24, hCS24, hAg24⟩ :=
    call_fe_mul good det sites.bl99 hFe.mul s₀ s23' (addSlot s₀.regs.SP_EL0 6) (addSlot s₀.regs.SP_EL0 13) (addSlot s₀.regs.SP_EL0 8) s1 hhh
      (AddFrameP s₀.regs.SP_EL0 maxD 6) hSt23'.walk
      (add_slot_low hPre.spGe672 hPre.spLow (by omega)) (add_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addFrameP_notDst h) (fun _ h => by rw [hSt23'.sp]; exact addFrameP_notScr hPre hMulLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt23'.sp)).2.1 _ _ _ ⟨_, by omega, rfl⟩
        (Or.inl ⟨_, by omega, rfl⟩) (Or.inl ⟨_, by omega, rfl⟩)).1)
      hx0_23 hx1_23 hx2_23 hS1_23' hHHH_23' s23' hAt23' rfl
  rw [add_pcAt_step] at hAt24
  have hSt24 := addState_step_call hSt23' hPre.spGe672 hPre.spLow hW24 hSp24 hCS24 hAg24 (addFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx23_24 := (hCS24 23 (by omega) (by omega)).trans hx23_23'
  have hx22_24 := (hCS24 22 (by omega) (by omega)).trans hx22_23'
  have hx24_24 := (hCS24 24 (by omega) (by omega)).trans hx24_23'
  have hx25_24 := (hCS24 25 (by omega) (by omega)).trans hx25_23'
  have hx26_24 := (hCS24 26 (by omega) (by omega)).trans hx26_23'
  have hA24 := gejMemAt_of_memAgree_all hA23' hAg24 (addFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB24 := gejMemAt_of_memAgree_all hB23' hAg24 (addFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hH_24   := feMemAt_of_memAgree_all hH_23'   hAg24 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hGX3_24 := feMemAt_of_memAgree_all hGX3_23' hAg24 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hGY0_24 := feMemAt_of_memAgree_all hGY0_23' hAg24 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE24 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s23 s24 :=
    fun q hq => (hAg24 q (addFrameP_ext (by omega) hPre.stackSplit q hq)).trans (hAgb23 q hq.1)
  -- Call 24: fe_sub(gen.y[4], gen.y[4], t1[6]) -> gy1
  obtain ⟨nb24, s24', rb24, hAt24', hSt24', hx0_24, hx1_24, hx2_24, hU24, hAgb24⟩ :=
    add_b24_summary good det hCode s₀ s24 hPre.spGe672 hPre.spLow hSt24 hx26_24 s24 hAt24 rfl
  have hx23_24' := (hU24 23 (Or.inr (Or.inl rfl))).trans hx23_24
  have hx22_24' := (hU24 22 (Or.inl rfl)).trans hx22_24
  have hx24_24' := (hU24 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24_24
  have hx25_24' := (hU24 25 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx25_24
  have hx26_24' := (hU24 26 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hx26_24
  have hA24' := gejMemAt_of_memAgree_all hA24 hAgb24 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB24' := gejMemAt_of_memAgree_all hB24 hAgb24 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hH_24'   := feMemAt_of_memAgree_all hH_24   hAgb24 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hGX3_24' := feMemAt_of_memAgree_all hGX3_24 hAgb24 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hGY0_24' := feMemAt_of_memAgree_all hGY0_24 hAgb24 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hT11_24' := feMemAt_of_memAgree_all hT11_24 hAgb24 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc24, s25, rc24, hAt25, hW25, ⟨gy1, hGY1_25, hCGY1, hmGY1⟩, hSp25, hCS25, hAg25⟩ :=
    call_fe_sub good det sites.bl103 hFe.sub s₀ s24' (addSlot s₀.regs.SP_EL0 4) (addSlot s₀.regs.SP_EL0 4) (addSlot s₀.regs.SP_EL0 6) gy0 t1_1
      (AddFrameP s₀.regs.SP_EL0 maxD 4) hSt24'.walk
      (add_slot_low hPre.spGe672 hPre.spLow (by omega)) (add_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addFrameP_notDst h) (fun _ h => by rw [hSt24'.sp]; exact addFrameP_notScr hPre hSubLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt24'.sp)).2.1 _ _ _ ⟨_, by omega, rfl⟩
        (Or.inl ⟨_, by omega, rfl⟩) (Or.inl ⟨_, by omega, rfl⟩)).2)
      hx0_24 hx1_24 hx2_24 hGY0_24' hT11_24' hCGY0 hCT11 s24' hAt24' rfl
  rw [add_pcAt_step] at hAt25
  have hSt25 := addState_step_call hSt24' hPre.spGe672 hPre.spLow hW25 hSp25 hCS25 hAg25 (addFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx23_25 := (hCS25 23 (by omega) (by omega)).trans hx23_24'
  have hx22_25 := (hCS25 22 (by omega) (by omega)).trans hx22_24'
  have hx24_25 := (hCS25 24 (by omega) (by omega)).trans hx24_24'
  have hx25_25 := (hCS25 25 (by omega) (by omega)).trans hx25_24'
  have hx26_25 := (hCS25 26 (by omega) (by omega)).trans hx26_24'
  have hA25 := gejMemAt_of_memAgree_all hA24' hAg25 (addFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB25 := gejMemAt_of_memAgree_all hB24' hAg25 (addFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hH_25   := feMemAt_of_memAgree_all hH_24'   hAg25 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hGX3_25 := feMemAt_of_memAgree_all hGX3_24' hAg25 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE25 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s23 s25 :=
    fun q hq => (hAg25 q (addFrameP_ext (by omega) hPre.stackSplit q hq)).trans ((hAgb24 q hq.1).trans (hE24 q hq))
  -- Call 25: fe_mul(t1[6], a.z, b.z) -> t1_2
  obtain ⟨nb25, s25', rb25, hAt25', hSt25', hx0_25, hx1_25, hx2_25, hU25, hAgb25⟩ :=
    add_b25_summary good det hCode s₀ s25 hPre.spGe672 hPre.spLow hSt25 s25 hAt25 rfl
  have hx23_25' := (hU25 23 (Or.inr (Or.inl rfl))).trans hx23_25
  have hx22_25' := (hU25 22 (Or.inl rfl)).trans hx22_25
  have hx24_25' := (hU25 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24_25
  have hx25_25' := (hU25 25 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx25_25
  have hx26_25' := (hU25 26 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hx26_25
  have hA25' := gejMemAt_of_memAgree_all hA25 hAgb25 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB25' := gejMemAt_of_memAgree_all hB25 hAgb25 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hH_25'   := feMemAt_of_memAgree_all hH_25   hAgb25 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hGX3_25' := feMemAt_of_memAgree_all hGX3_25 hAgb25 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hGY1_25' := feMemAt_of_memAgree_all hGY1_25 hAgb25 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc25, s26, rc25, hAt26, hW26, ⟨t1_2, hT12_26, _, hmT12⟩, hSp26, hCS26, hAg26⟩ :=
    call_fe_mul good det sites.bl107 hFe.mul s₀ s25' (addSlot s₀.regs.SP_EL0 6) (aPtr + 64#64) (bPtr + 64#64) a.z b.z
      (AddFrameP s₀.regs.SP_EL0 maxD 6) hSt25'.walk
      (add_ptr_part_low hPre.aLow (off := 64) (by omega)) (add_ptr_part_low hPre.bLow (off := 64) (by omega))
      (fun _ h => addFrameP_notDst h) (fun _ h => by rw [hSt25'.sp]; exact addFrameP_notScr hPre hMulLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt25'.sp)).2.1 _ _ _ ⟨_, by omega, rfl⟩
        (Or.inr (Or.inl (Or.inr (Or.inr rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).1)
      hx0_25 hx1_25 hx2_25 hA25'.2.2 hB25'.2.2 s25' hAt25' rfl
  rw [add_pcAt_step] at hAt26
  have hSt26 := addState_step_call hSt25' hPre.spGe672 hPre.spLow hW26 hSp26 hCS26 hAg26 (addFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx23_26 := (hCS26 23 (by omega) (by omega)).trans hx23_25'
  have hx22_26 := (hCS26 22 (by omega) (by omega)).trans hx22_25'
  have hx24_26 := (hCS26 24 (by omega) (by omega)).trans hx24_25'
  have hx25_26 := (hCS26 25 (by omega) (by omega)).trans hx25_25'
  have hx26_26 := (hCS26 26 (by omega) (by omega)).trans hx26_25'
  have hA26 := gejMemAt_of_memAgree_all hA25' hAg26 (addFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB26 := gejMemAt_of_memAgree_all hB25' hAg26 (addFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hH_26   := feMemAt_of_memAgree_all hH_25'   hAg26 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hGX3_26 := feMemAt_of_memAgree_all hGX3_25' hAg26 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hGY1_26 := feMemAt_of_memAgree_all hGY1_25' hAg26 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE26 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s23 s26 :=
    fun q hq => (hAg26 q (addFrameP_ext (by omega) hPre.stackSplit q hq)).trans ((hAgb25 q hq.1).trans (hE25 q hq))
  -- Call 26: fe_mul(gen.z[5], t1[6], h[11]) -> gz
  obtain ⟨nb26, s26', rb26, hAt26', hSt26', hx0_26, hx1_26, hx2_26, hU26, hAgb26⟩ :=
    add_b26_summary good det hCode s₀ s26 hPre.spGe672 hPre.spLow hSt26 hx26_26 s26 hAt26 rfl
  have hx23_26' := (hU26 23 (Or.inr (Or.inl rfl))).trans hx23_26
  have hx22_26' := (hU26 22 (Or.inl rfl)).trans hx22_26
  have hx24_26' := (hU26 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24_26
  have hx25_26' := (hU26 25 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx25_26
  have hA26' := gejMemAt_of_memAgree_all hA26 hAgb26 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB26' := gejMemAt_of_memAgree_all hB26 hAgb26 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hH_26'   := feMemAt_of_memAgree_all hH_26   hAgb26 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hGX3_26' := feMemAt_of_memAgree_all hGX3_26 hAgb26 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hGY1_26' := feMemAt_of_memAgree_all hGY1_26 hAgb26 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hT12_26' := feMemAt_of_memAgree_all hT12_26 hAgb26 (fun _ h => add_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc26, s27, rc26, hAt27, hW27, ⟨gz, hGZ_27, hCGZ, hmGZ⟩, hSp27, hCS27, hAg27⟩ :=
    call_fe_mul good det sites.bl111 hFe.mul s₀ s26' (addSlot s₀.regs.SP_EL0 5) (addSlot s₀.regs.SP_EL0 6) (addSlot s₀.regs.SP_EL0 11) t1_2 h
      (AddFrameP s₀.regs.SP_EL0 maxD 5) hSt26'.walk
      (add_slot_low hPre.spGe672 hPre.spLow (by omega)) (add_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addFrameP_notDst h) (fun _ h => by rw [hSt26'.sp]; exact addFrameP_notScr hPre hMulLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt26'.sp)).2.1 _ _ _ ⟨_, by omega, rfl⟩
        (Or.inl ⟨_, by omega, rfl⟩) (Or.inl ⟨_, by omega, rfl⟩)).1)
      hx0_26 hx1_26 hx2_26 hT12_26' hH_26' s26' hAt26' rfl
  rw [add_pcAt_step] at hAt27
  have hSt27 := addState_step_call hSt26' hPre.spGe672 hPre.spLow hW27 hSp27 hCS27 hAg27 (addFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx23_27 := (hCS27 23 (by omega) (by omega)).trans hx23_26'
  have hx22_27 := (hCS27 22 (by omega) (by omega)).trans hx22_26'
  have hx24_27 := (hCS27 24 (by omega) (by omega)).trans hx24_26'
  have hx25_27 := (hCS27 25 (by omega) (by omega)).trans hx25_26'
  have hA27 := gejMemAt_of_memAgree_all hA26' hAg27 (addFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB27 := gejMemAt_of_memAgree_all hB26' hAg27 (addFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hGX3_27 := feMemAt_of_memAgree_all hGX3_26' hAg27 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hGY1_27 := feMemAt_of_memAgree_all hGY1_26' hAg27 (addFrameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hGen0_27 : GejMemAt s27 (addSlot s₀.regs.SP_EL0 3) { x := gx3, y := gy1, z := gz } := by
    refine ⟨hGX3_27, ?_, ?_⟩
    · rwa [show addSlot s₀.regs.SP_EL0 3 + 32#64 = addSlot s₀.regs.SP_EL0 4 by unfold addSlot; bv_omega]
    · rwa [show addSlot s₀.regs.SP_EL0 3 + 64#64 = addSlot s₀.regs.SP_EL0 5 by unfold addSlot; bv_omega]
  have hE27 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s23 s27 :=
    fun q hq => (hAg27 q (addFrameP_ext (by omega) hPre.stackSplit q hq)).trans ((hAgb26 q hq.1).trans (hE26 q hq))
  -- Call 27: ct_gej_double(dbl[0..2], a) -> dbl
  obtain ⟨nb27, s27', rb27, hAt27', hSt27', hx0_27, hx1_27, hU27, hAgb27⟩ :=
    add_b27_summary good det hCode s₀ s27 hPre.spGe672 hPre.spLow hSt27 s27 hAt27 rfl
  have hx23_27' := (hU27 23 (Or.inr (Or.inl rfl))).trans hx23_27
  have hx22_27' := (hU27 22 (Or.inl rfl)).trans hx22_27
  have hx24_27' := (hU27 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24_27
  have hx25_27' := (hU27 25 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx25_27
  have hA27' := gejMemAt_of_memAgree_all hA27 hAgb27 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB27' := gejMemAt_of_memAgree_all hB27 hAgb27 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hGen0_27' := gejMemAt_of_memAgree_all hGen0_27 hAgb27 (fun _ h => add_gej_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc27, s28, rc27, hAt28, hW28, ⟨dbl, hDbl_28, hCDbl, hmDbl⟩, hSp28, hCS28, hAg28⟩ :=
    call_gej_double good det sites.bl114 hDbl s₀ s27' (addSlot s₀.regs.SP_EL0 0) aPtr a
      (AddGejFrameP s₀.regs.SP_EL0 maxD 0) hSt27'.walk hPre.aLow hCA
      (fun _ h => addGejFrameP_notDst h) (fun _ h => by rw [hSt27'.sp]; exact addGejFrameP_notScr hPre hDblLe h)
      (fun sp hW hLR hsp => (hPre.fePre sp hW hLR (hsp.trans hSt27'.sp)).2.2.2.1)
      hx0_27 hx1_27 hA27' s27' hAt27' rfl
  rw [add_pcAt_step] at hAt28
  have hSt28 := addState_step_call hSt27' hPre.spGe672 hPre.spLow hW28 hSp28 hCS28 hAg28 (addGejFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx23_28 := (hCS28 23 (by omega) (by omega)).trans hx23_27'
  have hx22_28 := (hCS28 22 (by omega) (by omega)).trans hx22_27'
  have hx24_28 := (hCS28 24 (by omega) (by omega)).trans hx24_27'
  have hx25_28 := (hCS28 25 (by omega) (by omega)).trans hx25_27'
  have hA28 := gejMemAt_of_memAgree_all hA27' hAg28 (addGejFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB28 := gejMemAt_of_memAgree_all hB27' hAg28 (addGejFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hGen0_28 := gejMemAt_of_memAgree_all hGen0_27' hAg28 (addGejFrameP_gej hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE28 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s23 s28 :=
    fun q hq => (hAg28 q (addGejFrameP_ext (by omega) hPre.stackSplit q hq)).trans ((hAgb27 q hq.1).trans (hE27 q hq))
  exact ⟨nb23 + nc23 + nb24 + nc24 + nb25 + nc25 + nb26 + nc26 + nb27 + nc27, s28,
    (((((((((rb23.append rc23).append rb24).append rc24).append rb25).append rc25).append rb26).append rc26).append rb27).append rc27),
    hAt28, hSt28, hA28, hB28, hx23_28, hx22_28, hx24_28, hx25_28,
    ⟨t1_1, gy1, t1_2, gz, dbl, hmT11, hCGY1, hmGY1, hmT12, hCGZ, hmGZ, hGen0_28, hDbl_28, hCDbl, hmDbl⟩, hE28⟩

/-! ### Phase 6 (`115 -> 132`): Three `ct_gej_cmov` Calls (`dbl`, `b`, `a`) -/

private theorem add_phase6 {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr gejDoublePC gejCmovPC a_inf b_inf h_zero r_zero : BitVec 64}
    {addrs : FeAddrs} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : GejAddSites E base addrs gejDoublePC gejCmovPC)
    (hCmov : GejCmovCalleeContract E gejCmovPC cmovStack cmovPre)
    (s₀ s28 : State) (a b gen0 dbl : GejVal)
    (hPre : GejAddPre E stacks pres dblStack cmovStack dblPre cmovPre rPtr aPtr bPtr s₀)
    (hSt28 : AddState s₀ rPtr aPtr bPtr s28)
    (hA28 : GejMemAt s28 aPtr a) (hB28 : GejMemAt s28 bPtr b)
    (hGen0_28 : GejMemAt s28 (addSlot s₀.regs.SP_EL0 3) gen0)
    (hDbl_28  : GejMemAt s28 (addSlot s₀.regs.SP_EL0 0) dbl)
    (hx23 : gprAt s28 23 = a_inf) (hx22 : gprAt s28 22 = b_inf)
    (hx24 : gprAt s28 24 = h_zero) (hx25 : gprAt s28 25 = r_zero) :
    Contract E (pcAt base 115) (pcAt base 132) (fun s => s = s28)
      (fun t => AddState s₀ rPtr aPtr bPtr t ∧
        GejMemAt t (addSlot s₀.regs.SP_EL0 3)
          (gejCmovVal (gejCmovVal (gejCmovVal gen0 dbl (h_zero &&& r_zero &&& (1#64 - a_inf) &&& (1#64 - b_inf))) b a_inf) a b_inf) ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + gejAddCalleeStack stacks dblStack cmovStack) q) s28 t) := by
  intro s hAt heq; subst s
  let maxD := gejAddCalleeStack stacks dblStack cmovStack
  have hCmovLe : cmovStack ≤ maxD := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
  have hANotS := add_ptr_notStack hPre hPre.aDisjFrame hPre.aDisjScratch hPre.aLow
  have hBNotS := add_ptr_notStack hPre hPre.bDisjFrame hPre.bDisjScratch hPre.bLow
  -- Block 28 + Call 28: ct_gej_cmov(gen, dbl, is_dbl)
  obtain ⟨nb28, s28', rb28, hAt28', hSt28', hx0_28, hx1_28, hx2_28, hx22_28', hx23_28', hAgb28⟩ :=
    add_b28_summary good det hCode s₀ s28 hPre.spGe672 hPre.spLow hSt28 hx22 hx23 hx24 hx25 s28 hAt rfl
  have hA28' := gejMemAt_of_memAgree_all hA28 hAgb28 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB28' := gejMemAt_of_memAgree_all hB28 hAgb28 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hGen0_28' := gejMemAt_of_memAgree_all hGen0_28 hAgb28 (fun _ h => add_gej_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hDbl_28'  := gejMemAt_of_memAgree_all hDbl_28  hAgb28 (fun _ h => add_gej_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc28, s29, rc28, hAt29, hW29, hGen1_29, hSp29, hCS29, hAg29⟩ :=
    call_gej_cmov good det sites.bl123 hCmov s₀ s28' (addSlot s₀.regs.SP_EL0 3) (addSlot s₀.regs.SP_EL0 0)
      (h_zero &&& r_zero &&& (1#64 - a_inf) &&& (1#64 - b_inf)) gen0 dbl
      (AddGejFrameP s₀.regs.SP_EL0 maxD 3) hSt28'.walk
      (add_gej_low hPre.spGe672 hPre.spLow (by omega)) (add_gej_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addGejFrameP_notDst h) (fun _ h => by rw [hSt28'.sp]; exact addGejFrameP_notScr hPre hCmovLe h)
      (fun sp hW hLR hsp => (hPre.fePre sp hW hLR (hsp.trans hSt28'.sp)).2.2.2.2.1)
      hx0_28 hx1_28 hx2_28 hGen0_28' hDbl_28' s28' hAt28' rfl
  rw [add_pcAt_step] at hAt29
  have hSt29 := addState_step_call hSt28' hPre.spGe672 hPre.spLow hW29 hSp29 hCS29 hAg29 (addGejFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx22_29 := (hCS29 22 (by omega) (by omega)).trans hx22_28'
  have hx23_29 := (hCS29 23 (by omega) (by omega)).trans hx23_28'
  have hA29 := gejMemAt_of_memAgree_all hA28' hAg29 (addGejFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hB29 := gejMemAt_of_memAgree_all hB28' hAg29 (addGejFrameP_ptr hPre.bLow hPre.bDisjFrame hBNotS (by omega))
  have hE29 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s28 s29 :=
    fun q hq => (hAg29 q (addGejFrameP_ext (by omega) hPre.stackSplit q hq)).trans (hAgb28 q hq.1)
  -- Block 29 + Call 29: ct_gej_cmov(gen, b, a_inf)
  obtain ⟨nb29, s29', rb29, hAt29', hSt29', hx0_29, hx1_29, hx2_29, hU29, hAgb29⟩ :=
    add_b29_summary good det hCode s₀ s29 hPre.spGe672 hPre.spLow hSt29 hx23_29 s29 hAt29 rfl
  have hx22_29' := (hU29 22 (Or.inl rfl)).trans hx22_29
  have hA29' := gejMemAt_of_memAgree_all hA29 hAgb29 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB29' := gejMemAt_of_memAgree_all hB29 hAgb29 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hGen1_29' := gejMemAt_of_memAgree_all hGen1_29 hAgb29 (fun _ h => add_gej_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc29, s30, rc29, hAt30, hW30, hGen2_30, hSp30, hCS30, hAg30⟩ :=
    call_gej_cmov good det sites.bl127 hCmov s₀ s29' (addSlot s₀.regs.SP_EL0 3) bPtr a_inf _ b
      (AddGejFrameP s₀.regs.SP_EL0 maxD 3) hSt29'.walk
      (add_gej_low hPre.spGe672 hPre.spLow (by omega)) hPre.bLow
      (fun _ h => addGejFrameP_notDst h) (fun _ h => by rw [hSt29'.sp]; exact addGejFrameP_notScr hPre hCmovLe h)
      (fun sp hW hLR hsp => (hPre.fePre sp hW hLR (hsp.trans hSt29'.sp)).2.2.2.2.2.1)
      hx0_29 hx1_29 hx2_29 hGen1_29' hB29' s29' hAt29' rfl
  rw [add_pcAt_step] at hAt30
  have hSt30 := addState_step_call hSt29' hPre.spGe672 hPre.spLow hW30 hSp30 hCS30 hAg30 (addGejFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx22_30 := (hCS30 22 (by omega) (by omega)).trans hx22_29'
  have hA30 := gejMemAt_of_memAgree_all hA29' hAg30 (addGejFrameP_ptr hPre.aLow hPre.aDisjFrame hANotS (by omega))
  have hE30 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s28 s30 :=
    fun q hq => (hAg30 q (addGejFrameP_ext (by omega) hPre.stackSplit q hq)).trans ((hAgb29 q hq.1).trans (hE29 q hq))
  -- Block 30 + Call 30: ct_gej_cmov(gen, a, b_inf)
  obtain ⟨nb30, s30', rb30, hAt30', hSt30', hx0_30, hx1_30, hx2_30, _, hAgb30⟩ :=
    add_b30_summary good det hCode s₀ s30 hPre.spGe672 hPre.spLow hSt30 hx22_30 s30 hAt30 rfl
  have hA30' := gejMemAt_of_memAgree_all hA30 hAgb30 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hGen2_30' := gejMemAt_of_memAgree_all hGen2_30 hAgb30 (fun _ h => add_gej_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc30, s31, rc30, hAt31, hW31, hGen3_31, hSp31, hCS31, hAg31⟩ :=
    call_gej_cmov good det sites.bl131 hCmov s₀ s30' (addSlot s₀.regs.SP_EL0 3) aPtr b_inf _ a
      (AddGejFrameP s₀.regs.SP_EL0 maxD 3) hSt30'.walk
      (add_gej_low hPre.spGe672 hPre.spLow (by omega)) hPre.aLow
      (fun _ h => addGejFrameP_notDst h) (fun _ h => by rw [hSt30'.sp]; exact addGejFrameP_notScr hPre hCmovLe h)
      (fun sp hW hLR hsp => (hPre.fePre sp hW hLR (hsp.trans hSt30'.sp)).2.2.2.2.2.2)
      hx0_30 hx1_30 hx2_30 hGen2_30' hA30' s30' hAt30' rfl
  rw [add_pcAt_step] at hAt31
  have hSt31 := addState_step_call hSt30' hPre.spGe672 hPre.spLow hW31 hSp31 hCS31 hAg31 (addGejFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hE31 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s28 s31 :=
    fun q hq => (hAg31 q (addGejFrameP_ext (by omega) hPre.stackSplit q hq)).trans ((hAgb30 q hq.1).trans (hE30 q hq))
  exact ⟨nb28 + nc28 + nb29 + nc29 + nb30 + nc30, s31,
    (((((rb28.append rc28).append rb29).append rc29).append rb30).append rc30),
    hAt31, hSt31, hGen3_31, hE31⟩

/-! ## Main Theorem: `ct_gej_add_contract` -/

/-- Binary→math functional correctness of `ct_gej_add` (152 words):
links `CtGejAddBlocks.block0..block31`, 27 `FeCallees` calls, 1 `ct_gej_double`,
and 3 `ct_gej_cmov` calls into `GejAddCalleeContract` via `ctGejAdd_chain`. -/
theorem ct_gej_add_contract {E : Env} [FL : FieldLaw Fp] (hc : FpCompat FL)
    (good : E.Safe) (det : CodeDet E.code)
    {base gejDoublePC gejCmovPC : BitVec 64}
    {addrs : FeAddrs} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (hRetCode : E.code (pcAt base 151) 0xd65f03c0#32) (sites : GejAddSites E base addrs gejDoublePC gejCmovPC)
    (hFe : FeCallees E addrs stacks pres)
    (hDbl : GejDoubleCalleeContract E gejDoublePC dblStack dblPre)
    (hCmov : GejCmovCalleeContract E gejCmovPC cmovStack cmovPre) :
    GejAddCalleeContract E (pcAt base 0) (672 + gejAddCalleeStack stacks dblStack cmovStack)
      (GejAddPre E stacks pres dblStack cmovStack dblPre cmovPre) := by
  intro s₀ retPC rPtr aPtr bPtr a b P hCA hCB hP_unt hP_r hP_scr s hAt ⟨heq, hPre, hg0, hg1, hg2, hg30, hGejA, hGejB⟩
  subst s
  obtain ⟨n1, s4, r1, hAt4, hSt4, hA4, hB4,
          ⟨z1z1, z2z2, u1, u2, hZ11_4, _, hmZ11, hZ22_4, _, hmZ22, hU1_4, hCU1, hmU1, hU2_4, hCU2, hmU2⟩, hE1⟩ :=
    add_phase1 good det hCode sites hFe s₀ a b hPre hg0 hg1 hg2 hGejA hGejB s₀ hAt rfl
  obtain ⟨n2, s10, r2, hAt10, hSt10, hA10, hB10, hU1_10,
          ⟨s1_0, s1, s2_0, s2, h, rr, hmS10, hS1_10, _, hmS1, hmS20, _, hmS2, hH_10, _, hmH, hRR_10, _, hmRR⟩, hE2⟩ :=
    add_phase2 good det hCode sites hFe s₀ s4 a b z1z1 z2z2 u1 u2 hPre hSt4 hA4 hB4 hZ11_4 hZ22_4 hU1_4 hCU1 hU2_4 hCU2 s4 hAt4 rfl
  obtain ⟨n3, s17, r3, hAt17, hSt17, hA17, hB17, hS1_17, hH_17, hRR_17, hx23, hx22, hx24, hx25,
          ⟨hh, hhh, v, hmHH, hHHH_17, hCHHH, hmHHH, hV_17, hCV, hmV⟩, hE3⟩ :=
    add_phase3 good det hCode sites hFe s₀ s10 a b u1 s1 h rr hPre hSt10 hA10 hB10 hU1_10 hS1_10 hH_10 hRR_10 s10 hAt10 rfl
  obtain ⟨n4, s23, r4, hAt23, hSt23, hA23, hB23, hS1_23, hH_23, hHHH_23, hx23_4, hx22_4, hx24_4, hx25_4, hx26_4,
          ⟨gx0, gx1, gx2, gx3, t1_0, gy0, hmGX0, hmGX1, hmGX2, hGX3_23, hCGX3, hmGX3, hmT10, hGY0_23, hCGY0, hmGY0⟩, hE4⟩ :=
    add_phase4 good det hCode sites hFe s₀ s17 a b s1 h rr hhh v hPre hSt17 hA17 hB17 hS1_17 hH_17 hRR_17 hHHH_17 hCHHH hV_17 hCV hx23 hx22 hx24 hx25 s17 hAt17 rfl
  obtain ⟨n5, s28, r5, hAt28, hSt28, hA28, hB28, hx23_5, hx22_5, hx24_5, hx25_5,
          ⟨t1_1, gy1, t1_2, gz, dbl, hmT11, hCGY1, hmGY1, hmT12, hCGZ, hmGZ, hGen0_28, hDbl_28, hCDbl, hmDbl⟩, hE5⟩ :=
    add_phase5 good det hCode sites hFe hDbl s₀ s23 a b hCA s1 h hhh gx3 gy0 hCGX3 hCGY0 hPre hSt23 hA23 hB23 hS1_23 hH_23 hHHH_23 hGX3_23 hGY0_23 hx23_4 hx22_4 hx24_4 hx25_4 hx26_4 s23 hAt23 rfl
  obtain ⟨n6, s31, r6, hAt31, hSt31, hRes31, hE6⟩ :=
    add_phase6 good det hCode sites hCmov s₀ s28 a b { x := gx3, y := gy1, z := gz } dbl hPre hSt28 hA28 hB28 hGen0_28 hDbl_28 hx23_5 hx22_5 hx24_5 hx25_5 s28 hAt28 rfl
  obtain ⟨n7, t, r7, hAtRet, hGejR, hCS, hAgRet⟩ :=
    add_b31_ret_summary good det hCode hRetCode s₀ s31 _ hPre hg30 hSt31 hRes31 s31 hAt31 rfl
  refine ⟨n1 + n2 + n3 + n4 + n5 + n6 + n7, t,
    ((((((r1.append r2).append r3).append r4).append r5).append r6).append r7),
    hAtRet, ⟨_, hGejR, ?_, ?_⟩, hCS, ?_⟩
  · exact gejCanonical_cmov (gejCanonical_cmov (gejCanonical_cmov ⟨hCGX3, hCGY1, hCGZ⟩ hCDbl) hCB) hCA
  · exact ctGejAdd_chain hc a b z1z1 z2z2 u1 u2 s1_0 s1 s2_0 s2 h rr hh hhh v
      gx0 gx1 gx2 gx3 t1_0 gy0 t1_1 gy1 t1_2 gz dbl
      hmZ11 hmZ22 hmU1 hmU2 hmS10 hmS1 hmS20 hmS2 hmH hmRR hmHH hmHHH hmV
      hmGX0 hmGX1 hmGX2 hmGX3 hmT10 hmGY0 hmT11 hmGY1 hmT12 hmGZ hmDbl
  · intro q hq
    have hu := hP_unt q hq
    have hns : ¬ InStackScratch s₀.regs.SP_EL0 (672 + gejAddCalleeStack stacks dblStack cmovStack) q := hP_scr q hq
    exact (hAgRet q ⟨hu, hP_r q hq⟩).trans
      ((hE6 q ⟨hu, hns⟩).trans ((hE5 q ⟨hu, hns⟩).trans ((hE4 q ⟨hu, hns⟩).trans
        ((hE3 q ⟨hu, hns⟩).trans ((hE2 q ⟨hu, hns⟩).trans (hE1 q ⟨hu, hns⟩))))))

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
