/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Values
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.BlockGlue
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.CallChains
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtGejAddGeBlocks

/-!
# Binary→Math Functional Proof: `ct_gej_add_ge` (140 words)

Proves that the compiled AArch64 code of `ct_gej_add_ge` (`CtGejAddGeBlocks.block0..block25`,
25 linked `bl` sites: 21 FE calls (`sqr`×3, `mul`×8, `sub`×7, `isZero`×3), 1 `ct_gej_double`,
3 `ct_gej_cmov`, `b_j` construction in block 23, 96-byte struct copy to `rPtr` in block 25,
and `ret` at index 139) inhabits `GejAddGeContract` (supporting arbitrary aliasing among
`rPtr`, `aPtr`, `bPtr`) with stack depth `672 + gejAddGeCalleeStack`.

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
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtGejAddGe
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtGejAddGeBlocks
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser

set_option autoImplicit false
set_option maxHeartbeats 1500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-! ## Public `ct_gej_add_ge` Contract, Sites, & 672-Byte Frame Layout -/

/-- `ct_gej_add_ge(gej_t *r, const gej_t *a, const ge_t *b)` contract in terms of `affAdd`,
requiring and preserving canonical Jacobian coordinates (`GejCanonical`) and preserving
all untagged memory outside `rPtr` (96B) and `stackDepth` stack scratch. -/
abbrev GejAddGeContract (E : Env) (gejAddGePC : BitVec 64) [FL : FieldLaw Fp]
    (stackDepth : Nat) (Pre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop) : Prop :=
  GejAddGeCalleeContract E gejAddGePC stackDepth Pre

/-- The 18 32-byte local scratch slots inside `[sp0 - 672, sp0 - 96)`:
0..2=`b_j`, 3..5=`dbl`, 6..8=`gen`, 9=`t1`, 10=`v`, 11=`hhh`, 12=`hh`,
13=`rr`, 14=`h`, 15=`s2`, 16=`u2`, 17=`z1z1`. -/
def addGeSlot (sp0 : BitVec 64) (k : Nat) : BitVec 64 :=
  sp0 - 672#64 + BitVec.ofNat 64 (32 * k)

/-- Linked `bl` call sites of `ct_gej_add_ge` (21 FE calls + 1 `ct_gej_double` + 3 `ct_gej_cmov`). -/
structure GejAddGeSites (E : Env) (base : BitVec 64) (addrs : FeAddrs)
    (gejDoublePC gejCmovPC : BitVec 64) where
  bl13  : BlSite E (pcAt base 13)  addrs.sqr
  bl17  : BlSite E (pcAt base 17)  addrs.mul
  bl21  : BlSite E (pcAt base 21)  addrs.mul
  bl25  : BlSite E (pcAt base 25)  addrs.mul
  bl29  : BlSite E (pcAt base 29)  addrs.sub
  bl33  : BlSite E (pcAt base 33)  addrs.sub
  bl35  : BlSite E (pcAt base 35)  addrs.isZero
  bl40  : BlSite E (pcAt base 40)  addrs.isZero
  bl43  : BlSite E (pcAt base 43)  addrs.isZero
  bl47  : BlSite E (pcAt base 47)  addrs.sqr
  bl51  : BlSite E (pcAt base 51)  addrs.mul
  bl55  : BlSite E (pcAt base 55)  addrs.mul
  bl59  : BlSite E (pcAt base 59)  addrs.sqr
  bl63  : BlSite E (pcAt base 63)  addrs.sub
  bl67  : BlSite E (pcAt base 67)  addrs.sub
  bl71  : BlSite E (pcAt base 71)  addrs.sub
  bl75  : BlSite E (pcAt base 75)  addrs.sub
  bl79  : BlSite E (pcAt base 79)  addrs.mul
  bl83  : BlSite E (pcAt base 83)  addrs.mul
  bl87  : BlSite E (pcAt base 87)  addrs.sub
  bl91  : BlSite E (pcAt base 91)  addrs.mul
  bl94  : BlSite E (pcAt base 94)  gejDoublePC
  bl101 : BlSite E (pcAt base 101) gejCmovPC
  bl115 : BlSite E (pcAt base 115) gejCmovPC
  bl119 : BlSite E (pcAt base 119) gejCmovPC

/-- Maximum callee scratch depth used by `ct_gej_add_ge`. -/
def gejAddGeCalleeStack (stacks : FeStacks) (dblStack cmovStack : Nat) : Nat :=
  Nat.max stacks.sqr (Nat.max stacks.mul (Nat.max stacks.sub
    (Nat.max stacks.isZero (Nat.max dblStack cmovStack))))

/-- Entry precondition for `ct_gej_add_ge(rPtr, aPtr, bPtr)`. -/
structure GejAddGePre (E : Env) (stacks : FeStacks) (pres : FePres)
    (dblStack cmovStack : Nat)
    (dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop)
    (rPtr aPtr bPtr : BitVec 64) (s₀ : State) : Prop where
  spAl0   : (s₀.regs.SP_EL0 != ArmFull.Functions.Align_bits s₀.regs.SP_EL0 16) = false
  spAl96  : (s₀.regs.SP_EL0 - 96#64 != ArmFull.Functions.Align_bits (s₀.regs.SP_EL0 - 96#64) 16) = false
  spAl672 : (s₀.regs.SP_EL0 - 672#64 != ArmFull.Functions.Align_bits (s₀.regs.SP_EL0 - 672#64) 16) = false
  spGe672 : 672 ≤ s₀.regs.SP_EL0.toNat
  spLow   : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55
  wrSave0 : WriteOK E s₀ (s₀.regs.SP_EL0 - 96#64) 16 ∧
            Mem.Store.isAligned (s₀.regs.SP_EL0 - 96#64) 16 = true
  wrSave1 : WriteOK E s₀ (s₀.regs.SP_EL0 - 80#64) 8 ∧
            Mem.Store.isAligned (s₀.regs.SP_EL0 - 80#64) 8 = true
  wrSave2 : ∀ off ∈ ([32, 48, 64, 80] : List Nat),
            WriteNormalOK E s₀ (s₀.regs.SP_EL0 - 96#64 + BitVec.ofNat 64 off) 16 ∧
            Mem.Store.isAligned (s₀.regs.SP_EL0 - 96#64 + BitVec.ofNat 64 off) 8 = true
  wrBj    : ∀ off ∈ ([0, 16, 32, 48, 64, 80] : List Nat),
            WriteNormalOK E s₀ (s₀.regs.SP_EL0 - 672#64 + BitVec.ofNat 64 off) 16 ∧
            Mem.Store.isAligned (s₀.regs.SP_EL0 - 672#64 + BitVec.ofNat 64 off) 8 = true
  frameNormal : ∀ j < 672,
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀)
      (s₀.regs.SP_EL0 - 672#64 + BitVec.ofNat 64 j)
  rLow : rPtr.toNat + 96 ≤ 2 ^ 55
  aLow : aPtr.toNat + 96 ≤ 2 ^ 55
  bLow : bPtr.toNat + 72 ≤ 2 ^ 55
  bNormal : ∀ j < 72,
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (bPtr + BitVec.ofNat 64 j)
  bInfAl : Mem.Store.isAligned (bPtr + 64#64) 8 = true
  rWr  : ∀ off ∈ ([0, 16, 32, 48, 64, 80] : List Nat),
    WriteNormalOK E s₀ (rPtr + BitVec.ofNat 64 off) 16 ∧
    Mem.Store.isAligned (rPtr + BitVec.ofNat 64 off) 8 = true
  rDisjFrame   : DisjointRange rPtr 96 (s₀.regs.SP_EL0 - 672#64) 672
  aDisjFrame   : DisjointRange aPtr 96 (s₀.regs.SP_EL0 - 672#64) 672
  bDisjFrame   : DisjointRange bPtr 72 (s₀.regs.SP_EL0 - 672#64) 672
  aDisjScratch : DisjointRange aPtr 96
    (s₀.regs.SP_EL0 - 672#64 - BitVec.ofNat 64 (gejAddGeCalleeStack stacks dblStack cmovStack))
    (gejAddGeCalleeStack stacks dblStack cmovStack)
  bDisjScratch : DisjointRange bPtr 72
    (s₀.regs.SP_EL0 - 672#64 - BitVec.ofNat 64 (gejAddGeCalleeStack stacks dblStack cmovStack))
    (gejAddGeCalleeStack stacks dblStack cmovStack)
  frameDisjScratch : DisjointRange (s₀.regs.SP_EL0 - 672#64) 672
    (s₀.regs.SP_EL0 - 672#64 - BitVec.ofNat 64 (gejAddGeCalleeStack stacks dblStack cmovStack))
    (gejAddGeCalleeStack stacks dblStack cmovStack)
  fePre : ∀ s, Walks (seeReset s₀) (seeReset s) → (∃ w, E.code (gprAt s 30) w) → s.regs.SP_EL0 = s₀.regs.SP_EL0 - 672#64 →
    (∀ k < 18, ∀ q, (∃ m < 18, q = addGeSlot s₀.regs.SP_EL0 m) ∨ q = aPtr ∨ q = aPtr + 32#64 ∨ q = aPtr + 64#64 ∨ q = bPtr ∨ q = bPtr + 32#64 →
      pres.sqr (addGeSlot s₀.regs.SP_EL0 k) q s) ∧
    (∀ k < 18, ∀ q1 q2,
      ((∃ m < 18, q1 = addGeSlot s₀.regs.SP_EL0 m) ∨ q1 = aPtr ∨ q1 = aPtr + 32#64 ∨ q1 = aPtr + 64#64 ∨ q1 = bPtr ∨ q1 = bPtr + 32#64) →
      ((∃ m < 18, q2 = addGeSlot s₀.regs.SP_EL0 m) ∨ q2 = aPtr ∨ q2 = aPtr + 32#64 ∨ q2 = aPtr + 64#64 ∨ q2 = bPtr ∨ q2 = bPtr + 32#64) →
      pres.mul (addGeSlot s₀.regs.SP_EL0 k) q1 q2 s ∧ pres.sub (addGeSlot s₀.regs.SP_EL0 k) q1 q2 s) ∧
    (∀ q, ((∃ m < 18, q = addGeSlot s₀.regs.SP_EL0 m) ∨ q = aPtr + 64#64) → pres.isZero q s) ∧
    dblPre (addGeSlot s₀.regs.SP_EL0 3) aPtr s ∧
    cmovPre (addGeSlot s₀.regs.SP_EL0 6) (addGeSlot s₀.regs.SP_EL0 3) s ∧
    cmovPre (addGeSlot s₀.regs.SP_EL0 6) (addGeSlot s₀.regs.SP_EL0 0) s ∧
    cmovPre (addGeSlot s₀.regs.SP_EL0 6) aPtr s
  retMapped : ∃ retW, E.code (gprAt s₀ 30) retW
  stackSplit : ∀ va, InRange (s₀.regs.SP_EL0 - 672#64) 672 va →
    InStackScratch s₀.regs.SP_EL0 (672 + gejAddGeCalleeStack stacks dblStack cmovStack) va
  scratchSplit : ∀ d ≤ gejAddGeCalleeStack stacks dblStack cmovStack, ∀ va,
    InStackScratch (s₀.regs.SP_EL0 - 672#64) d va →
    InStackScratch s₀.regs.SP_EL0 (672 + gejAddGeCalleeStack stacks dblStack cmovStack) va

/-! ## Top-Level BitVec, Slot, & Instruction Helpers (Zero Inline `bv_omega`!) -/

private theorem addge_pcAt_step (base : BitVec 64) (i : Nat) :
    pcAt base i + 4#64 = pcAt base (i + 1) := by
  unfold pcAt; rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem addge_sp_add0   (sp0 : BitVec 64) : sp0 - 672#64 + BitVec.ofNat 64 (0 : BitVec 12).toNat   = addGeSlot sp0 0 := by unfold addGeSlot; bv_omega
private theorem addge_sp_add96  (sp0 : BitVec 64) : sp0 - 672#64 + BitVec.ofNat 64 (96 : BitVec 12).toNat  = addGeSlot sp0 3 := by unfold addGeSlot; bv_omega
private theorem addge_sp_add192 (sp0 : BitVec 64) : sp0 - 672#64 + BitVec.ofNat 64 (192 : BitVec 12).toNat = addGeSlot sp0 6 := by unfold addGeSlot; bv_omega
private theorem addge_sp_add288 (sp0 : BitVec 64) : sp0 - 672#64 + BitVec.ofNat 64 (288 : BitVec 12).toNat = addGeSlot sp0 9 := by unfold addGeSlot; bv_omega

private theorem addge_fp_sub32  (sp0 : BitVec 64) : sp0 - 96#64 - BitVec.ofNat 64 (32 : BitVec 12).toNat  = addGeSlot sp0 17 := by unfold addGeSlot; bv_omega
private theorem addge_fp_sub64  (sp0 : BitVec 64) : sp0 - 96#64 - BitVec.ofNat 64 (64 : BitVec 12).toNat  = addGeSlot sp0 16 := by unfold addGeSlot; bv_omega
private theorem addge_fp_sub96  (sp0 : BitVec 64) : sp0 - 96#64 - BitVec.ofNat 64 (96 : BitVec 12).toNat  = addGeSlot sp0 15 := by unfold addGeSlot; bv_omega
private theorem addge_fp_sub128 (sp0 : BitVec 64) : sp0 - 96#64 - BitVec.ofNat 64 (128 : BitVec 12).toNat = addGeSlot sp0 14 := by unfold addGeSlot; bv_omega
private theorem addge_fp_sub160 (sp0 : BitVec 64) : sp0 - 96#64 - BitVec.ofNat 64 (160 : BitVec 12).toNat = addGeSlot sp0 13 := by unfold addGeSlot; bv_omega
private theorem addge_fp_sub192 (sp0 : BitVec 64) : sp0 - 96#64 - BitVec.ofNat 64 (192 : BitVec 12).toNat = addGeSlot sp0 12 := by unfold addGeSlot; bv_omega
private theorem addge_fp_sub224 (sp0 : BitVec 64) : sp0 - 96#64 - BitVec.ofNat 64 (224 : BitVec 12).toNat = addGeSlot sp0 11 := by unfold addGeSlot; bv_omega
private theorem addge_fp_sub256 (sp0 : BitVec 64) : sp0 - 96#64 - BitVec.ofNat 64 (256 : BitVec 12).toNat = addGeSlot sp0 10 := by unfold addGeSlot; bv_omega

private theorem addge_x26_add32 (sp0 : BitVec 64) : addGeSlot sp0 6 + BitVec.ofNat 64 (32 : BitVec 12).toNat = addGeSlot sp0 7 := by unfold addGeSlot; bv_omega
private theorem addge_x26_add64 (sp0 : BitVec 64) : addGeSlot sp0 6 + BitVec.ofNat 64 (64 : BitVec 12).toNat = addGeSlot sp0 8 := by unfold addGeSlot; bv_omega
private theorem addge_ptr_add32 (p : BitVec 64)   : p + BitVec.ofNat 64 (32 : BitVec 12).toNat = p + 32#64 := by bv_omega
private theorem addge_ptr_add64 (p : BitVec 64)   : p + BitVec.ofNat 64 (64 : BitVec 12).toNat = p + 64#64 := by bv_omega

private theorem addge_sp_m96_add0 (sp0 : BitVec 64) : sp0 - 96#64 + BitVec.ofNat 64 (0 : BitVec 12).toNat = sp0 - 96#64 := by bv_omega
private theorem addge_sp_sub576   (sp0 : BitVec 64) : sp0 - 96#64 - BitVec.ofNat 64 (576 : BitVec 12).toNat = sp0 - 672#64 := by bv_omega
private theorem addge_sp_add576   (sp0 : BitVec 64) : sp0 - 672#64 + BitVec.ofNat 64 (576 : BitVec 12).toNat = sp0 - 96#64 := by bv_omega
private theorem addge_sp_restore  (sp0 : BitVec 64) : sp0 - 96#64 + 96#64 = sp0 := by bv_omega

private theorem addge_sp_m96_p16 (sp0 : BitVec 64) : sp0 - 96#64 + 16#64 = sp0 - 80#64 := by bv_omega
private theorem addge_sp_m96_p32 (sp0 : BitVec 64) : sp0 - 96#64 + 32#64 = sp0 - 64#64 := by bv_omega
private theorem addge_sp_m96_p48 (sp0 : BitVec 64) : sp0 - 96#64 + 48#64 = sp0 - 48#64 := by bv_omega
private theorem addge_sp_m96_p64 (sp0 : BitVec 64) : sp0 - 96#64 + 64#64 = sp0 - 32#64 := by bv_omega
private theorem addge_sp_m96_p80 (sp0 : BitVec 64) : sp0 - 96#64 + 80#64 = sp0 - 16#64 := by bv_omega

private theorem addge_slot6_0  (sp0 : BitVec 64) : addGeSlot sp0 6 = sp0 - 672#64 + 192#64 := by unfold addGeSlot; bv_omega
private theorem addge_slot6_16 (sp0 : BitVec 64) : addGeSlot sp0 6 + 16#64 = sp0 - 672#64 + 208#64 := by unfold addGeSlot; bv_omega
private theorem addge_slot7_0  (sp0 : BitVec 64) : addGeSlot sp0 6 + 32#64 = sp0 - 672#64 + 224#64 := by unfold addGeSlot; bv_omega
private theorem addge_slot7_16 (sp0 : BitVec 64) : addGeSlot sp0 6 + 32#64 + 16#64 = sp0 - 672#64 + 240#64 := by unfold addGeSlot; bv_omega
private theorem addge_slot8_0  (sp0 : BitVec 64) : addGeSlot sp0 6 + 64#64 = sp0 - 672#64 + 256#64 := by unfold addGeSlot; bv_omega
private theorem addge_slot8_16 (sp0 : BitVec 64) : addGeSlot sp0 6 + 64#64 + 16#64 = sp0 - 672#64 + 272#64 := by unfold addGeSlot; bv_omega

private theorem addge_slot0_0  (sp0 : BitVec 64) : addGeSlot sp0 0 = sp0 - 672#64 := by unfold addGeSlot; bv_omega
private theorem addge_slot0_16 (sp0 : BitVec 64) : addGeSlot sp0 0 + 16#64 = sp0 - 672#64 + 16#64 := by unfold addGeSlot; bv_omega
private theorem addge_slot1_0  (sp0 : BitVec 64) : addGeSlot sp0 0 + 32#64 = sp0 - 672#64 + 32#64 := by unfold addGeSlot; bv_omega
private theorem addge_slot1_16 (sp0 : BitVec 64) : addGeSlot sp0 0 + 32#64 + 16#64 = sp0 - 672#64 + 48#64 := by unfold addGeSlot; bv_omega
private theorem addge_slot2_0  (sp0 : BitVec 64) : addGeSlot sp0 0 + 64#64 = sp0 - 672#64 + 64#64 := by unfold addGeSlot; bv_omega
private theorem addge_slot2_16 (sp0 : BitVec 64) : addGeSlot sp0 0 + 64#64 + 16#64 = sp0 - 672#64 + 80#64 := by unfold addGeSlot; bv_omega

private theorem addge_r32_16   (r : BitVec 64)   : r + 32#64 + 16#64 = r + 48#64 := by bv_omega
private theorem addge_r64_16   (r : BitVec 64)   : r + 64#64 + 16#64 = r + 80#64 := by bv_omega
private theorem addge_s672_p576 (sp0 : BitVec 64) (off : Nat) :
    sp0 - 672#64 + BitVec.ofNat 64 (576 + off) = sp0 - 96#64 + BitVec.ofNat 64 off := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, show sp0 - 672#64 + 576#64 = sp0 - 96#64 by bv_omega]
private theorem addge_sub_add (sp : BitVec 64) (d : Nat) :
    sp - BitVec.ofNat 64 (672 + d) = sp - 672#64 - BitVec.ofNat 64 d := by
  rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = x; bv_omega
private theorem addge_sub_add_cancel (sp : BitVec 64) (d : Nat) :
    sp - BitVec.ofNat 64 (672 + d) + BitVec.ofNat 64 d = sp - 672#64 := by
  rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = x; bv_omega

private theorem addge_slot_inScratch (sp0 : BitVec 64) {k : Nat} (hk : k < 18) :
    InRange (sp0 - 672#64) 576 (addGeSlot sp0 k) := ⟨32 * k, by omega, rfl⟩

private theorem addge_slot_inFrame (sp0 : BitVec 64) {k : Nat} (hk : k < 18) {q : BitVec 64}
    (hq : InRange (addGeSlot sp0 k) 32 q) : InRange (sp0 - 672#64) 672 q :=
  inRange_sub (off := 32 * k) (len := 32) (total := 672) (by omega) hq

private theorem addge_gej_inFrame (sp0 : BitVec 64) {k : Nat} (hk : k + 3 ≤ 18) {q : BitVec 64}
    (hq : InRange (addGeSlot sp0 k) 96 q) : InRange (sp0 - 672#64) 672 q :=
  inRange_sub (off := 32 * k) (len := 96) (total := 672) (by omega) hq

private theorem addge_slot_disj {sp0 : BitVec 64} (hGe : 672 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    {k1 k2 : Nat} (hk1 : k1 < 18) (hk2 : k2 < 18) (hne : k1 ≠ k2) :
    DisjointRange (addGeSlot sp0 k1) 32 (addGeSlot sp0 k2) 32 := by
  have hFrLow : (sp0 - 672#64).toNat + 672 ≤ 2 ^ 55 := by rw [sp_sub_toNat hGe]; omega
  exact range_sub_disj hFrLow (off1 := 32 * k1) (len1 := 32) (off2 := 32 * k2) (len2 := 32)
    (by omega) (by omega) (by omega)

private theorem addge_slot_disj_gej {sp0 : BitVec 64} (hGe : 672 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    {k1 k2 : Nat} (hk1 : k1 < 18) (hk2 : k2 + 3 ≤ 18) (hsep : k1 < k2 ∨ k2 + 3 ≤ k1) :
    DisjointRange (addGeSlot sp0 k1) 32 (addGeSlot sp0 k2) 96 := by
  have hFrLow : (sp0 - 672#64).toNat + 672 ≤ 2 ^ 55 := by rw [sp_sub_toNat hGe]; omega
  exact range_sub_disj hFrLow (off1 := 32 * k1) (len1 := 32) (off2 := 32 * k2) (len2 := 96)
    (by omega) (by omega) (by omega)

private theorem addge_gej_disj_gej {sp0 : BitVec 64} (hGe : 672 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    {k1 k2 : Nat} (hk1 : k1 + 3 ≤ 18) (hk2 : k2 + 3 ≤ 18) (hsep : k1 + 3 ≤ k2 ∨ k2 + 3 ≤ k1) :
    DisjointRange (addGeSlot sp0 k1) 96 (addGeSlot sp0 k2) 96 := by
  have hFrLow : (sp0 - 672#64).toNat + 672 ≤ 2 ^ 55 := by rw [sp_sub_toNat hGe]; omega
  exact range_sub_disj hFrLow (off1 := 32 * k1) (len1 := 96) (off2 := 32 * k2) (len2 := 96)
    (by omega) (by omega) (by omega)

private theorem addge_slot_low {sp0 : BitVec 64} (hGe : 672 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    {k : Nat} (hk : k < 18) : (addGeSlot sp0 k).toNat + 32 ≤ 2 ^ 55 := by
  unfold addGeSlot; have hsub := sp_sub_toNat hGe
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hsub, Nat.mod_eq_of_lt (by omega)]; omega

private theorem addge_gej_low {sp0 : BitVec 64} (hGe : 672 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    {k : Nat} (hk : k + 3 ≤ 18) : (addGeSlot sp0 k).toNat + 96 ≤ 2 ^ 55 := by
  unfold addGeSlot; have hsub := sp_sub_toNat hGe
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hsub, Nat.mod_eq_of_lt (by omega)]; omega

private theorem addge_slot_untagged {sp0 : BitVec 64} (hGe : 672 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    {k : Nat} (hk : k < 18) {va : BitVec 64} (h : InRange (addGeSlot sp0 k) 32 va) : Untagged va :=
  untagged_of_inRange (addge_slot_low hGe hLow hk) h

private theorem addge_gej_untagged {sp0 : BitVec 64} (hGe : 672 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    {k : Nat} (hk : k + 3 ≤ 18) {va : BitVec 64} (h : InRange (addGeSlot sp0 k) 96 va) : Untagged va :=
  untagged_of_inRange (addge_gej_low hGe hLow hk) h

private theorem addge_ptr_part_low {p : BitVec 64} {tot : Nat} (hLow : p.toNat + tot ≤ 2 ^ 55)
    {off : Nat} (ho : off + 32 ≤ tot) : (p + BitVec.ofNat 64 off).toNat + 32 ≤ 2 ^ 55 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

private theorem addge_gejMemAt_of_memAgree {s t : State} {ptr : BitVec 64} {v : GejVal}
    {P : BitVec 64 → Prop} (hg : GejMemAt s ptr v) (hag : MemAgreeOn P s t)
    (hin : ∀ va, InRange ptr 96 va → P va) : GejMemAt t ptr v :=
  ⟨feMemAt_of_memAgree_all hg.1 hag (fun _ h => hin _ (inRange_sub (off := 0) (len := 32) (total := 96) (by omega) (by simpa using h))),
   feMemAt_of_memAgree_all hg.2.1 hag (fun _ h => hin _ (inRange_sub (off := 32) (len := 32) (total := 96) (by omega) h)),
   feMemAt_of_memAgree_all hg.2.2 hag (fun _ h => hin _ (inRange_sub (off := 64) (len := 32) (total := 96) (by omega) h))⟩

private theorem addge_geMemAt_of_memAgree {s t : State} {ptr : BitVec 64} {v : GeVal}
    {P : BitVec 64 → Prop} (hg : GeMemAt s ptr v) (hag : MemAgreeOn P s t)
    (hin : ∀ va, InRange ptr 72 va → P va) : GeMemAt t ptr v :=
  ⟨feMemAt_of_memAgree_all hg.1 hag (fun _ h => hin _ (inRange_sub (off := 0) (len := 32) (total := 72) (by omega) (by simpa using h))),
   feMemAt_of_memAgree_all hg.2.1 hag (fun _ h => hin _ (inRange_sub (off := 32) (len := 32) (total := 72) (by omega) h)),
   fun j hj => by rw [hag _ (hin _ ⟨64 + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩)]; exact hg.2.2 j hj⟩

private theorem addge_ptr_notStack {E : Env} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    {rPtr aPtr bPtr p : BitVec 64} {len : Nat} {s₀ : State}
    (_hPre : GejAddGePre E stacks pres dblStack cmovStack dblPre cmovPre rPtr aPtr bPtr s₀)
    (hDF : DisjointRange p len (s₀.regs.SP_EL0 - 672#64) 672)
    (hDS : DisjointRange p len
      (s₀.regs.SP_EL0 - 672#64 - BitVec.ofNat 64 (gejAddGeCalleeStack stacks dblStack cmovStack))
      (gejAddGeCalleeStack stacks dblStack cmovStack))
    (_hpLow : p.toNat + len ≤ 2 ^ 55)
    {q : BitVec 64} (hq : InRange p len q) :
    ¬ InStackScratch s₀.regs.SP_EL0 (672 + gejAddGeCalleeStack stacks dblStack cmovStack) q := by
  intro ⟨j, hj, hqj⟩
  let d := gejAddGeCalleeStack stacks dblStack cmovStack
  by_cases hlt : j < d
  · exact hDS q hq ⟨j, hlt, by rw [hqj, addge_sub_add]⟩
  · refine hDF q hq ⟨j - d, by omega, ?_⟩
    rw [hqj]
    have h1 : BitVec.ofNat 64 j = BitVec.ofNat 64 d + BitVec.ofNat 64 (j - d) := by
      rw [← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)]
    rw [h1, ← BitVec.add_assoc, addge_sub_add_cancel]

private theorem stackOK_sp {sp : BitVec 64}
    (h : (sp != ArmFull.Functions.Align_bits sp 16) = false) : stackOK sp 31#5 :=
  fun _ => h

private theorem storeData_64_xzr (g : Vector (BitVec 64) 31) :
    IsaWitness.Forms.Impl.LdstKit.storeData 64 31#5 (IsaWitness.Release.Export.KitL1.onGpr g) = 0#64 := by
  unfold IsaWitness.Forms.Impl.LdstKit.storeData IsaWitness.Release.Export.KitL1.onGpr Sail.BitVec.castWidth; simp

private theorem gejCanonical_cmov {u v : GejVal} {flag : BitVec 64}
    (hu : GejCanonical u) (hv : GejCanonical v) : GejCanonical (gejCmovVal u v flag) := by
  unfold gejCmovVal; split <;> assumption

private theorem call_gej_double {E : Env} [FL : FieldLaw Fp] (good : E.Safe) (det : CodeDet E.code)
    {callPC pc : BitVec 64} {stk : Nat} {pre : BitVec 64 → BitVec 64 → State → Prop}
    (site : BlSite E callPC pc) (hCallee : GejDoubleCalleeContract E pc stk pre)
    (s₀ s_entry : State) (rPtr aPtr : BitVec 64) (a : GejVal) (hCA : GejCanonical a) (P : BitVec 64 → Prop)
    (hW : Walks (seeReset s₀) (seeReset s_entry)) (hRLow : rPtr.toNat + 96 ≤ 2 ^ 55) (hALow : aPtr.toNat + 96 ≤ 2 ^ 55)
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
  have _ := hRLow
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
      have hA' := addge_gejMemAt_of_memAgree hA hagree (fun va h => untagged_of_inRange hALow h)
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
      have hR' := addge_gejMemAt_of_memAgree hR hagree (fun va h => untagged_of_inRange hRLow h)
      have hA' := addge_gejMemAt_of_memAgree hA hagree (fun va h => untagged_of_inRange hALow h)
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

/-! ## Compact Frame Preservation Predicates -/

private def AddGeFrameP (sp0 : BitVec 64) (maxD dstSlot : Nat) (va : BitVec 64) : Prop :=
  (InRange (sp0 - 672#64) 672 va ∧ ¬ InRange (addGeSlot sp0 dstSlot) 32 va) ∨
   ¬ InStackScratch sp0 (672 + maxD) va

private def AddGeGejFrameP (sp0 : BitVec 64) (maxD dstSlot : Nat) (va : BitVec 64) : Prop :=
  (InRange (sp0 - 672#64) 672 va ∧ ¬ InRange (addGeSlot sp0 dstSlot) 96 va) ∨
   ¬ InStackScratch sp0 (672 + maxD) va

private theorem addge_frameP_notDst {sp0 : BitVec 64} {maxD dst : Nat} (hdst : dst < 18)
    {va : BitVec 64} (h : AddGeFrameP sp0 maxD dst va)
    (hSplit : ∀ q, InRange (sp0 - 672#64) 672 q → InStackScratch sp0 (672 + maxD) q) :
    ¬ InRange (addGeSlot sp0 dst) 32 va := by
  rcases h with ⟨_, hnd⟩ | hns
  · exact hnd
  · exact fun hin => hns (hSplit va (addge_slot_inFrame sp0 hdst hin))

private theorem addge_frameP_notScr {E : Env} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack d dst : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    {rPtr aPtr bPtr : BitVec 64} {s₀ : State}
    (hPre : GejAddGePre E stacks pres dblStack cmovStack dblPre cmovPre rPtr aPtr bPtr s₀)
    (hd : d ≤ gejAddGeCalleeStack stacks dblStack cmovStack)
    {va : BitVec 64} (h : AddGeFrameP s₀.regs.SP_EL0 (gejAddGeCalleeStack stacks dblStack cmovStack) dst va) :
    ¬ InStackScratch (s₀.regs.SP_EL0 - 672#64) d va := by
  intro hin
  rcases h with ⟨hfr, _⟩ | hns
  · exact hPre.frameDisjScratch va hfr (inStackScratch_mono hd hin)
  · exact hns (hPre.scratchSplit d hd va hin)

private theorem addge_frameP_save {sp0 : BitVec 64} {maxD dst : Nat}
    (hGe : 672 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55) (hdst : dst < 18) :
    ∀ va, InRange (sp0 - 96#64) 96 va → AddGeFrameP sp0 maxD dst va := by
  intro va hva
  left
  have hFrLow : (sp0 - 672#64).toNat + 672 ≤ 2 ^ 55 := by rw [sp_sub_toNat hGe]; omega
  obtain ⟨j, hj, rfl⟩ := hva
  refine ⟨⟨576 + j, by omega, (addge_s672_p576 sp0 j).symm⟩, fun hdstIn => ?_⟩
  have h576 : sp0 - 672#64 + BitVec.ofNat 64 576 = sp0 - 96#64 := by bv_omega
  exact range_sub_disj hFrLow (off1 := 32 * dst) (len1 := 32) (off2 := 576) (len2 := 96)
    (by omega) (by omega) (by omega) _ hdstIn ⟨j, hj, by rw [h576]⟩

private theorem addge_frameP_slot {sp0 : BitVec 64} {maxD dst k : Nat}
    (hGe : 672 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55) (hdst : dst < 18) (hk : k < 18) (hne : k ≠ dst) :
    ∀ va, InRange (addGeSlot sp0 k) 32 va → Untagged va ∧ AddGeFrameP sp0 maxD dst va := by
  intro va hva
  exact ⟨addge_slot_untagged hGe hLow hk hva,
         Or.inl ⟨addge_slot_inFrame sp0 hk hva, fun h => addge_slot_disj hGe hLow hk hdst hne va hva h⟩⟩

private theorem addge_frameP_ptr {sp0 p : BitVec 64} {maxD dst len : Nat}
    (hpLow : p.toNat + len ≤ 2 ^ 55)
    (hNotS : ∀ q, InRange p len q → ¬ InStackScratch sp0 (672 + maxD) q) :
    ∀ va, InRange p len va → Untagged va ∧ AddGeFrameP sp0 maxD dst va :=
  fun va hva => ⟨untagged_of_inRange hpLow hva, Or.inr (hNotS va hva)⟩

private theorem addge_frameP_ext {sp0 : BitVec 64} {maxD dst : Nat} :
    ∀ va, Untagged va ∧ ¬ InStackScratch sp0 (672 + maxD) va → Untagged va ∧ AddGeFrameP sp0 maxD dst va :=
  fun _ ⟨hu, hns⟩ => ⟨hu, Or.inr hns⟩

private theorem addge_gejFrameP_notDst {sp0 : BitVec 64} {maxD dst : Nat} (hdst : dst + 3 ≤ 18)
    {va : BitVec 64} (h : AddGeGejFrameP sp0 maxD dst va)
    (hSplit : ∀ q, InRange (sp0 - 672#64) 672 q → InStackScratch sp0 (672 + maxD) q) :
    ¬ InRange (addGeSlot sp0 dst) 96 va := by
  rcases h with ⟨_, hnd⟩ | hns
  · exact hnd
  · exact fun hin => hns (hSplit va (addge_gej_inFrame sp0 hdst hin))

private theorem addge_gejFrameP_notScr {E : Env} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack d dst : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    {rPtr aPtr bPtr : BitVec 64} {s₀ : State}
    (hPre : GejAddGePre E stacks pres dblStack cmovStack dblPre cmovPre rPtr aPtr bPtr s₀)
    (hd : d ≤ gejAddGeCalleeStack stacks dblStack cmovStack)
    {va : BitVec 64} (h : AddGeGejFrameP s₀.regs.SP_EL0 (gejAddGeCalleeStack stacks dblStack cmovStack) dst va) :
    ¬ InStackScratch (s₀.regs.SP_EL0 - 672#64) d va := by
  intro hin
  rcases h with ⟨hfr, _⟩ | hns
  · exact hPre.frameDisjScratch va hfr (inStackScratch_mono hd hin)
  · exact hns (hPre.scratchSplit d hd va hin)

private theorem addge_gejFrameP_save {sp0 : BitVec 64} {maxD dst : Nat}
    (hGe : 672 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55) (hdst : dst + 3 ≤ 18) :
    ∀ va, InRange (sp0 - 96#64) 96 va → AddGeGejFrameP sp0 maxD dst va := by
  intro va hva
  left
  have hFrLow : (sp0 - 672#64).toNat + 672 ≤ 2 ^ 55 := by rw [sp_sub_toNat hGe]; omega
  obtain ⟨j, hj, rfl⟩ := hva
  refine ⟨⟨576 + j, by omega, (addge_s672_p576 sp0 j).symm⟩, fun hdstIn => ?_⟩
  have h576 : sp0 - 672#64 + BitVec.ofNat 64 576 = sp0 - 96#64 := by bv_omega
  exact range_sub_disj hFrLow (off1 := 32 * dst) (len1 := 96) (off2 := 576) (len2 := 96)
    (by omega) (by omega) (by omega) _ hdstIn ⟨j, hj, by rw [h576]⟩

private theorem addge_gejFrameP_gej {sp0 : BitVec 64} {maxD dst k : Nat}
    (hGe : 672 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    (hdst : dst + 3 ≤ 18) (hk : k + 3 ≤ 18) (hsep : k + 3 ≤ dst ∨ dst + 3 ≤ k) :
    ∀ va, InRange (addGeSlot sp0 k) 96 va → Untagged va ∧ AddGeGejFrameP sp0 maxD dst va := by
  intro va hva
  exact ⟨addge_gej_untagged hGe hLow hk hva,
         Or.inl ⟨addge_gej_inFrame sp0 hk hva, fun h => addge_gej_disj_gej hGe hLow hk hdst hsep va hva h⟩⟩

private theorem addge_gejFrameP_ptr {sp0 p : BitVec 64} {maxD dst len : Nat}
    (hpLow : p.toNat + len ≤ 2 ^ 55)
    (hNotS : ∀ q, InRange p len q → ¬ InStackScratch sp0 (672 + maxD) q) :
    ∀ va, InRange p len va → Untagged va ∧ AddGeGejFrameP sp0 maxD dst va :=
  fun va hva => ⟨untagged_of_inRange hpLow hva, Or.inr (hNotS va hva)⟩

private theorem addge_gejFrameP_ext {sp0 : BitVec 64} {maxD dst : Nat} :
    ∀ va, Untagged va ∧ ¬ InStackScratch sp0 (672 + maxD) va → Untagged va ∧ AddGeGejFrameP sp0 maxD dst va :=
  fun _ ⟨hu, hns⟩ => ⟨hu, Or.inr hns⟩

/-! ## Compact Frame Invariant `AddGeState` Across All 25 Calls -/

private def AddGeFrame672Saved (s : State) (sp0 x29 x30 x28 x26 x25 x24 x23 x22 x21 x20 x19 : BitVec 64) : Prop :=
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

private structure AddGeState (s₀ : State) (rPtr aPtr bPtr : BitVec 64) (s : State) : Prop where
  walk  : Walks (seeReset s₀) (seeReset s)
  sp    : s.regs.SP_EL0 = s₀.regs.SP_EL0 - 672#64
  x19   : gprAt s 19 = rPtr
  x20   : gprAt s 20 = aPtr
  x21   : gprAt s 21 = bPtr
  x29   : gprAt s 29 = s₀.regs.SP_EL0 - 96#64
  frame : AddGeFrame672Saved s s₀.regs.SP_EL0 (gprAt s₀ 29) (gprAt s₀ 30) (gprAt s₀ 28)
            (gprAt s₀ 26) (gprAt s₀ 25) (gprAt s₀ 24) (gprAt s₀ 23) (gprAt s₀ 22)
            (gprAt s₀ 21) (gprAt s₀ 20) (gprAt s₀ 19)
  cs27  : gprAt s 27 = gprAt s₀ 27

private theorem addGeFrame_of_memAgree {s₀ s t : State} {P : BitVec 64 → Prop}
    (hFr : AddGeFrame672Saved s s₀.regs.SP_EL0 (gprAt s₀ 29) (gprAt s₀ 30) (gprAt s₀ 28)
            (gprAt s₀ 26) (gprAt s₀ 25) (gprAt s₀ 24) (gprAt s₀ 23) (gprAt s₀ 22)
            (gprAt s₀ 21) (gprAt s₀ 20) (gprAt s₀ 19))
    (hAg : MemAgreeOn P s t)
    (hIn : ∀ va, InRange (s₀.regs.SP_EL0 - 96#64) 96 va → P va) :
    AddGeFrame672Saved t s₀.regs.SP_EL0 (gprAt s₀ 29) (gprAt s₀ 30) (gprAt s₀ 28)
      (gprAt s₀ 26) (gprAt s₀ 25) (gprAt s₀ 24) (gprAt s₀ 23) (gprAt s₀ 22)
      (gprAt s₀ 21) (gprAt s₀ 20) (gprAt s₀ 19) := by
  have h1 : ∀ off len, off + len ≤ 96 → ∀ j < len, P (s₀.regs.SP_EL0 - 96#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off len ho j hj; exact hIn _ ⟨off + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [hAg _ (hIn _ ⟨j, by omega, rfl⟩)]; exact hFr.1 j hj
  · rw [hAg _ (by rw [← addge_sp_m96_p16]; exact h1 16 8 (by omega) j hj)]; exact hFr.2.1 j hj
  · rw [hAg _ (by rw [← addge_sp_m96_p32]; exact h1 32 16 (by omega) j hj)]; exact hFr.2.2.1 j hj
  · rw [hAg _ (by rw [← addge_sp_m96_p48]; exact h1 48 16 (by omega) j hj)]; exact hFr.2.2.2.1 j hj
  · rw [hAg _ (by rw [← addge_sp_m96_p64]; exact h1 64 16 (by omega) j hj)]; exact hFr.2.2.2.2.1 j hj
  · rw [hAg _ (by rw [← addge_sp_m96_p80]; exact h1 80 16 (by omega) j hj)]; exact hFr.2.2.2.2.2 j hj

private theorem addge_save_untagged {sp0 : BitVec 64} (hGe : 672 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    {va : BitVec 64} (h : InRange (sp0 - 96#64) 96 va) : Untagged va := by
  have hlow96 : (sp0 - 96#64).toNat + 96 ≤ 2 ^ 55 := by rw [sp_sub_toNat (by omega)]; omega
  exact untagged_of_inRange hlow96 h

private theorem addGeState_step_reg {s₀ s t : State} {rPtr aPtr bPtr : BitVec 64}
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hW : Walks (seeReset s₀) (seeReset t)) (hSp : t.regs.SP_EL0 = s.regs.SP_EL0)
    (h19 : gprAt t 19 = gprAt s 19) (h20 : gprAt t 20 = gprAt s 20) (h21 : gprAt t 21 = gprAt s 21)
    (h27 : gprAt t 27 = gprAt s 27) (h29 : gprAt t 29 = gprAt s 29)
    (hAg : MemAgreeOn (fun q => Untagged q) s t) :
    AddGeState s₀ rPtr aPtr bPtr t :=
  ⟨hW, hSp.trans hSt.sp, h19.trans hSt.x19, h20.trans hSt.x20, h21.trans hSt.x21, h29.trans hSt.x29,
   addGeFrame_of_memAgree hSt.frame hAg (fun _ h => addge_save_untagged hGe hLow h),
   h27.trans hSt.cs27⟩

private theorem addGeState_step_call {s₀ s t : State} {rPtr aPtr bPtr : BitVec 64} {P : BitVec 64 → Prop}
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hW : Walks (seeReset s₀) (seeReset t)) (hSp : t.regs.SP_EL0 = s.regs.SP_EL0)
    (hCS : ∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i)
    (hAg : MemAgreeOn (fun q => Untagged q ∧ P q) s t)
    (hP_save : ∀ va, InRange (s₀.regs.SP_EL0 - 96#64) 96 va → P va) :
    AddGeState s₀ rPtr aPtr bPtr t :=
  ⟨hW, hSp.trans hSt.sp, (hCS 19 (by omega) (by omega)).trans hSt.x19,
   (hCS 20 (by omega) (by omega)).trans hSt.x20, (hCS 21 (by omega) (by omega)).trans hSt.x21,
   (hCS 29 (by omega) (by omega)).trans hSt.x29,
   addGeFrame_of_memAgree hSt.frame hAg (fun _ h => ⟨addge_save_untagged hGe hLow h, hP_save _ h⟩),
   (hCS 27 (by omega) (by omega)).trans hSt.cs27⟩

/-! ## Bitwise & Canonical Helpers -/

private theorem bit01_and1 (x : BitVec 64) : (x &&& 1#64) = 0#64 ∨ (x &&& 1#64) = 1#64 := by
  have hle : (x &&& 1#64).toNat ≤ 1 := Nat.le_trans Nat.and_le_right (by decide)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · left; exact BitVec.eq_of_toNat_eq h0
  · right; exact BitVec.eq_of_toNat_eq h1

private theorem bit01_ite (p : Bool) : (if p then 1#64 else 0#64) = 0#64 ∨ (if p then 1#64 else 0#64) = 1#64 := by
  cases p <;> simp

private theorem addge_xor1_eq_sub1 (b_inf : BitVec 64) (hb : b_inf = 0#64 ∨ b_inf = 1#64) :
    b_inf ^^^ 1#64 = 1#64 - b_inf := by
  rcases hb with rfl | rfl <;> decide

private theorem addge_is_dbl_eq (a_inf b_inf h_zero r_zero : BitVec 64)
    (ha : a_inf = 0#64 ∨ a_inf = 1#64) (hb : b_inf = 0#64 ∨ b_inf = 1#64)
    (hh : h_zero = 0#64 ∨ h_zero = 1#64) (hr : r_zero = 0#64 ∨ r_zero = 1#64) :
    (BitVec.zeroExtend 64 ((BitVec.zeroExtend 64 (h_zero.truncate 32 &&& ~~~(a_inf.truncate 32))).truncate 32 &&& r_zero.truncate 32)) &&& (b_inf ^^^ 1#64) =
    h_zero &&& r_zero &&& (1#64 - a_inf) &&& (1#64 - b_inf) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hh with rfl | rfl <;> rcases hr with rfl | rfl <;> decide

private theorem addge_and1_imm_val (g : Vector (BitVec 64) 31) :
    Sail.BitVec.zeroExtend
      (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_AND 8#5
        ((LogicalImm.masks (⟨1, 1, 0, 0, 8, 22⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 g) 64 =
    g[8] &&& 1#64 := by
  have hgen : ∀ (w : Nat) (hw : w = 64) (m : BitVec w), m.toNat = 1 →
      Sail.BitVec.zeroExtend (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_AND 8#5 m g) 64 = g[8] &&& 1#64 := by
    intro w hw m hm; subst hw
    have hm1 : m = 1#64 := BitVec.eq_of_toNat_eq hm
    rw [hm1]; unfold IsaWitness.Release.Export.KitL1.logicalImmG Sail.BitVec.zeroExtend IsaWitness.Release.Export.KitL1.logicalOperandG
    simp only [BitVec.setWidth_eq]; rfl
  exact hgen _ (by decide) _ (by decide +kernel)

private theorem addge_eor1_imm_val (g : Vector (BitVec 64) 31) :
    Sail.BitVec.zeroExtend
      (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_EOR 22#5
        ((LogicalImm.masks (⟨1, 1, 0, 0, 22, 24⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 g) 64 =
    g[22] ^^^ 1#64 := by
  have hgen : ∀ (w : Nat) (hw : w = 64) (m : BitVec w), m.toNat = 1 →
      Sail.BitVec.zeroExtend (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_EOR 22#5 m g) 64 = g[22] ^^^ 1#64 := by
    intro w hw m hm; subst hw
    have hm1 : m = 1#64 := BitVec.eq_of_toNat_eq hm
    rw [hm1]; unfold IsaWitness.Release.Export.KitL1.logicalImmG Sail.BitVec.zeroExtend IsaWitness.Release.Export.KitL1.logicalOperandG
    simp only [BitVec.setWidth_eq]; rfl
  exact hgen _ (by decide) _ (by decide +kernel)

private theorem addge_bic32_val (g : Vector (BitVec 64) 31) :
    (LogicalShift.result .LogicalOp_AND true (LogicalShift.Bic.operands (⟨0, 0, 23, 0, 24, 8⟩)) (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
    BitVec.zeroExtend 64 (g[24].truncate 32 &&& ~~~(g[23].truncate 32)) := by
  change Sail.BitVec.zeroExtend (BitVec.truncate 32 (IsaWitness.Release.Export.KitL1.rd64G 24#5 g) &&& ~~~(BitVec.truncate 32 (IsaWitness.Release.Export.KitL1.rd64G 23#5 g) <<< (0 : Nat))) 64 = _
  rw [BitVec.shiftLeft_zero]
  simp only [IsaWitness.Release.Export.KitL1.rd64G, Sail.BitVec.zeroExtend, ite_eq_right (by decide : (24#5).toNat ≠ 31),
    ite_eq_right (by decide : (23#5).toNat ≠ 31), Vector.getElem?_eq_getElem (by decide : (24#5).toNat < 31),
    Vector.getElem?_eq_getElem (by decide : (23#5).toNat < 31), Option.getD_some]; rfl

private theorem addge_and32_val (g : Vector (BitVec 64) 31) :
    (LogicalShift.result .LogicalOp_AND false (LogicalShift.And.operands (⟨0, 0, 25, 0, 8, 8⟩)) (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
    BitVec.zeroExtend 64 (g[8].truncate 32 &&& g[25].truncate 32) := by
  change Sail.BitVec.zeroExtend (BitVec.truncate 32 (IsaWitness.Release.Export.KitL1.rd64G 8#5 g) &&& (BitVec.truncate 32 (IsaWitness.Release.Export.KitL1.rd64G 25#5 g) <<< (0 : Nat))) 64 = _
  rw [BitVec.shiftLeft_zero]
  simp only [IsaWitness.Release.Export.KitL1.rd64G, Sail.BitVec.zeroExtend, ite_eq_right (by decide : (8#5).toNat ≠ 31),
    ite_eq_right (by decide : (25#5).toNat ≠ 31), Vector.getElem?_eq_getElem (by decide : (8#5).toNat < 31),
    Vector.getElem?_eq_getElem (by decide : (25#5).toNat < 31), Option.getD_some]; rfl

private theorem addge_and64_val (g : Vector (BitVec 64) 31) :
    (LogicalShift.result .LogicalOp_AND false (LogicalShift.And.operands (⟨1, 0, 24, 0, 8, 2⟩)) (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
    g[8] &&& g[24] :=
  and_val g 24#5 8#5 2#5 (by decide) (by decide)

private theorem gejCanonical_bj {b : GeVal} (hCB : GeCanonical b) :
    GejCanonical { x := b.x, y := b.y, z := { d0 := 1#64 - (b.inf &&& 1#64), d1 := 0#64, d2 := 0#64, d3 := 0#64 } } := by
  refine ⟨hCB.1, hCB.2, ?_⟩
  change Limbs4.val { d0 := 1#64 - (b.inf &&& 1#64), d1 := 0#64, d2 := 0#64, d3 := 0#64 } < secpP
  rcases bit01_and1 b.inf with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide


/-! ## Block 0 Summary (`[0 .. 13)`): 672-Byte Frame Prologue & Call-0 Setup -/

private theorem addge_b0_stpPre_off : LoadStore.StpPre.offset (⟨1, 116, 30, 31, 29⟩) = (0#64 - 96#64) := by decide
private theorem addge_b0_str_off    : LoadStore.StrImmU.offset (⟨1, 2, 31, 28⟩) = 16#64 := by decide
private theorem addge_b0_str_dbytes : IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrImmU.dsz (⟨1, 2, 31, 28⟩)) = 8 := by decide
private theorem addge_b0_stp3_off   : LoadStore.StpOffset.offset (⟨1, 4, 25, 31, 26⟩) = 32#64 := by decide
private theorem addge_b0_stp4_off   : LoadStore.StpOffset.offset (⟨1, 6, 23, 31, 24⟩) = 48#64 := by decide
private theorem addge_b0_stp5_off   : LoadStore.StpOffset.offset (⟨1, 8, 21, 31, 22⟩) = 64#64 := by decide
private theorem addge_b0_stp6_off   : LoadStore.StpOffset.offset (⟨1, 10, 19, 31, 20⟩) = 80#64 := by decide
private theorem addge_sp_m96 (sp0 : BitVec 64) : sp0 + (0#64 - 96#64) = sp0 - 96#64 := by bv_omega

private theorem addge_b0_mem (base sp0 : BitVec 64) (g0 : Vector (BitVec 64) 31)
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
    unfold b0_sp_1; rw [addge_b0_stpPre_off, addge_sp_m96]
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
    simp only [hg3, hsp1, baseOf_sp, addge_b0_stpPre_off, addge_sp_m96, addge_b0_str_off, addge_b0_str_dbytes,
               addge_b0_stp3_off, addge_b0_stp4_off, addge_b0_stp5_off, addge_b0_stp6_off,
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
  · intro j hj; rw [← addge_sp_m96_p16, hV7]
    have hin : InRange (sp0 - 96#64 + BitVec.ofNat 64 16) 8 (sp0 - 96#64 + 16#64 + BitVec.ofNat 64 j) := ⟨j, hj, rfl⟩
    rw [patch_outside (fun h => hD (o1 := 80) (l1 := 16) (o2 := 16) (l2 := 8) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 64) (l1 := 16) (o2 := 16) (l2 := 8) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 48) (l1 := 16) (o2 := 16) (l2 := 8) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 32) (l1 := 16) (o2 := 16) (l2 := 8) (by omega) (by omega) (by omega) _ h hin),
        patch_inside hj (by decide)]
  · intro j hj; rw [← addge_sp_m96_p32, hV7]
    have hin : InRange (sp0 - 96#64 + BitVec.ofNat 64 32) 16 (sp0 - 96#64 + 32#64 + BitVec.ofNat 64 j) := ⟨j, hj, rfl⟩
    rw [patch_outside (fun h => hD (o1 := 80) (l1 := 16) (o2 := 32) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 64) (l1 := 16) (o2 := 32) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 48) (l1 := 16) (o2 := 32) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_inside hj (by decide)]
  · intro j hj; rw [← addge_sp_m96_p48, hV7]
    have hin : InRange (sp0 - 96#64 + BitVec.ofNat 64 48) 16 (sp0 - 96#64 + 48#64 + BitVec.ofNat 64 j) := ⟨j, hj, rfl⟩
    rw [patch_outside (fun h => hD (o1 := 80) (l1 := 16) (o2 := 48) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_outside (fun h => hD (o1 := 64) (l1 := 16) (o2 := 48) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_inside hj (by decide)]
  · intro j hj; rw [← addge_sp_m96_p64, hV7]
    have hin : InRange (sp0 - 96#64 + BitVec.ofNat 64 64) 16 (sp0 - 96#64 + 64#64 + BitVec.ofNat 64 j) := ⟨j, hj, rfl⟩
    rw [patch_outside (fun h => hD (o1 := 80) (l1 := 16) (o2 := 64) (l2 := 16) (by omega) (by omega) (by omega) _ h hin),
        patch_inside hj (by decide)]
  · intro j hj; rw [← addge_sp_m96_p80, hV7]
    rw [patch_inside hj (by decide)]

private theorem addge_b0_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (s₀ : State)
    (hPre : GejAddGePre E stacks pres dblStack cmovStack dblPre cmovPre rPtr aPtr bPtr s₀)
    (hg0 : gprAt s₀ 0 = rPtr) (hg1 : gprAt s₀ 1 = aPtr) (hg2 : gprAt s₀ 2 = bPtr) :
    Contract E (pcAt base 0) (pcAt base 13) (fun s => s = s₀)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addGeSlot s₀.regs.SP_EL0 17 ∧
        gprAt t 1 = aPtr + 64#64 ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InRange (s₀.regs.SP_EL0 - 96#64) 96 q) s₀ t) := by
  intro s hAt heq; subst s
  let g0 := s₀.regs.gpr; let sp0 := s₀.regs.SP_EL0; let V0 := el0ReadByte? (seeReset s₀)
  have hS0 : atState s₀ g0 sp0 none V0 s₀ := atState_of_walk (Walks.refl _)
  have hsp1_eq : b0_sp_1 base g0 sp0 none V0 = sp0 - 96#64 := by
    unfold b0_sp_1; rw [addge_b0_stpPre_off, addge_sp_m96]
  have hOk0 : Block0Ok E s₀ base g0 sp0 none V0 := by
    refine ⟨hPre.spAl0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [addge_b0_stpPre_off, addge_sp_m96]; exact hPre.wrSave0.1
    · rw [addge_b0_stpPre_off, addge_sp_m96]; exact hPre.wrSave0.2
    · rw [hsp1_eq, baseOf_sp, addge_b0_str_off, addge_b0_str_dbytes, addge_sp_m96_p16]; exact hPre.wrSave1.1
    · rw [hsp1_eq, baseOf_sp, addge_b0_str_off, addge_b0_str_dbytes, addge_sp_m96_p16]; exact hPre.wrSave1.2
    · rw [hsp1_eq]; exact stackOK_sp hPre.spAl96
    · rw [hsp1_eq, baseOf_sp, addge_b0_stp3_off]; exact (hPre.wrSave2 32 (by decide)).1
    · rw [hsp1_eq, baseOf_sp, addge_b0_stp3_off]; exact (hPre.wrSave2 32 (by decide)).2
    · rw [hsp1_eq]; exact stackOK_sp hPre.spAl96
    · rw [hsp1_eq, baseOf_sp, addge_b0_stp4_off]; exact (hPre.wrSave2 48 (by decide)).1
    · rw [hsp1_eq, baseOf_sp, addge_b0_stp4_off]; exact (hPre.wrSave2 48 (by decide)).2
    · rw [hsp1_eq]; exact stackOK_sp hPre.spAl96
    · rw [hsp1_eq, baseOf_sp, addge_b0_stp5_off]; exact (hPre.wrSave2 64 (by decide)).1
    · rw [hsp1_eq, baseOf_sp, addge_b0_stp5_off]; exact (hPre.wrSave2 64 (by decide)).2
    · rw [hsp1_eq]; exact stackOK_sp hPre.spAl96
    · rw [hsp1_eq, baseOf_sp, addge_b0_stp6_off]; exact (hPre.wrSave2 80 (by decide)).1
    · rw [hsp1_eq, baseOf_sp, addge_b0_stp6_off]; exact (hPre.wrSave2 80 (by decide)).2
    · rw [hsp1_eq]; exact stackOK_sp hPre.spAl96
  obtain ⟨n0, s1, r0, hAt1, hSt1⟩ := block0 E good det s₀ base g0 sp0 none V0 hCode hOk0 s₀ hAt hS0
  dsimp only [atSnap, block0_out] at hSt1
  have hm := addge_b0_mem base sp0 g0 none V0 hPre.spGe672 hPre.spLow
  have hsp8_eq : b0_sp_8 base g0 sp0 none V0 = sp0 - 672#64 := by
    unfold b0_sp_8; rw [hsp1_eq, subImm_sp_val (pcAt base 7) (sp0 - 96#64) _ 31 576, addge_sp_sub576]
  have h3_29 : (b0_g_3 base g0 sp0 none V0)[29] = sp0 - 96#64 := by
    unfold b0_g_3; rw [getElem_setIfInBounds_eq _ (by decide), hsp1_eq, addImm_sp_val (pcAt base 2) (sp0 - 96#64) g0 29 0, addge_sp_m96_add0]
  have h3_ne : ∀ {i : Nat} (hi : i < 31), i ≠ 29 → (b0_g_3 base g0 sp0 none V0)[i] = g0[i] := by
    intro i hi hne; unfold b0_g_3; exact getElem_setIfInBounds_ne _ hi (by omega) _
  have hg0' : g0[0] = rPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hg0
  have hg1' : g0[1] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hg1
  have hg2' : g0[2] = bPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hg2
  have h9_20 : (b0_g_9 base g0 sp0 none V0)[20] = aPtr := by
    unfold b0_g_9; generalize hg3 : b0_g_3 base g0 sp0 none V0 = g3
    have h3_1 : g3[1] = aPtr := by rw [← hg3, h3_ne (by decide) (by decide), hg1']
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g3 1 20 (by decide)]; exact h3_1
  have h10_19 : (b0_g_10 base g0 sp0 none V0)[19] = rPtr := by
    unfold b0_g_10; generalize hg9 : b0_g_9 base g0 sp0 none V0 = g9
    have h9_0 : g9[0] = rPtr := by rw [← hg9]; unfold b0_g_9; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h3_ne (by decide) (by decide), hg0']
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g9 0 19 (by decide)]; exact h9_0
  have h11_0 : (b0_g_11 base g0 sp0 none V0)[0] = addGeSlot sp0 17 := by
    unfold b0_g_11; generalize hg10 : b0_g_10 base g0 sp0 none V0 = g10
    have h10_29 : g10[29] = sp0 - 96#64 := by
      rw [← hg10]; unfold b0_g_10; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b0_g_9; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h3_29]
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 10) _ g10 0 29 32 (by decide)]
    have h29' : g10[(29 : BitVec 5).toNat] = sp0 - 96#64 := h10_29
    rw [h29', addge_fp_sub32]
  have h12_1 : (b0_g_12 base g0 sp0 none V0)[1] = aPtr + 64#64 := by
    unfold b0_g_12; generalize hg11 : b0_g_11 base g0 sp0 none V0 = g11
    have h11_1 : g11[1] = aPtr := by
      rw [← hg11]; unfold b0_g_11; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b0_g_10; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b0_g_9; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h3_ne (by decide) (by decide), hg1']
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 11) _ g11 1 1 64 (by decide)]
    have h1' : g11[(1 : BitVec 5).toNat] = aPtr := h11_1
    rw [h1', addge_ptr_add64]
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
    exact addge_save_untagged hPre.spGe672 hPre.spLow ⟨off + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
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
  · intro j hj; rw [el0ReadByte_of_atState hSt1 (addge_save_untagged hPre.spGe672 hPre.spLow ⟨j, by omega, rfl⟩)]
    rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]; exact hm.2.1 j hj
  · intro j hj; rw [el0ReadByte_of_atState hSt1 (by rw [← addge_sp_m96_p16]; exact hfrU (off := 16) (len := 8) (by omega) j hj)]
    rw [gprAt_eq_getElem (by decide)]; exact hm.2.2.1 j hj
  · intro j hj; rw [el0ReadByte_of_atState hSt1 (by rw [← addge_sp_m96_p32]; exact hfrU (off := 32) (len := 16) (by omega) j hj)]
    rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]; exact hm.2.2.2.1 j hj
  · intro j hj; rw [el0ReadByte_of_atState hSt1 (by rw [← addge_sp_m96_p48]; exact hfrU (off := 48) (len := 16) (by omega) j hj)]
    rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]; exact hm.2.2.2.2.1 j hj
  · intro j hj; rw [el0ReadByte_of_atState hSt1 (by rw [← addge_sp_m96_p64]; exact hfrU (off := 64) (len := 16) (by omega) j hj)]
    rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]; exact hm.2.2.2.2.2.1 j hj
  · intro j hj; rw [el0ReadByte_of_atState hSt1 (by rw [← addge_sp_m96_p80]; exact hfrU (off := 80) (len := 16) (by omega) j hj)]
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


private theorem addge_b1_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 14) (pcAt base 17) (fun s' => s' = s)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addGeSlot s₀.regs.SP_EL0 16 ∧ gprAt t 1 = bPtr ∧ gprAt t 2 = addGeSlot s₀.regs.SP_EL0 17 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg21 : g[21] = bPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x21
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block1 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block1_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have h0_val : (b1_g_15 base g sp none V)[0] = addGeSlot s₀.regs.SP_EL0 16 := by
    unfold b1_g_15
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 14) sp g 0 29 64 (by decide)]
    have hrn' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hg29
    rw [hrn', addge_fp_sub64]
  have h1_val : (b1_g_16 base g sp none V)[2] = addGeSlot s₀.regs.SP_EL0 17 := by
    unfold b1_g_16
    generalize hg_p : b1_g_15 base g sp none V = gp
    have hrn' : gp[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := by
      rw [← hg_p]
      unfold b1_g_15; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 15) sp gp 2 29 32 (by decide), hrn', addge_fp_sub32]
  have h2_val : (b1_g_17 base g sp none V)[1] = bPtr := by
    unfold b1_g_17
    generalize hg_p : b1_g_16 base g sp none V = gp
    have hrn : gp[21] = bPtr := by
      rw [← hg_p]
      unfold b1_g_16; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b1_g_15; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg21
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val gp 21 1 (by decide)]; exact hrn
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b1_g_17; rw [getElem_setIfInBounds_ne _ hi (by change 1 ≠ i; omega)]
    unfold b1_g_16; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b1_g_15; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    addGeState_step_reg hSt hGe hLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b1_g_17; rw [getElem_setIfInBounds_ne _ (by decide) (by change 1 ≠ 0; omega)]
    unfold b1_g_16; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h0_val
  · rw [gprAt_of_atState hT (by decide)]
    exact h2_val
  · rw [gprAt_of_atState hT (by decide)]
    unfold b1_g_17; rw [getElem_setIfInBounds_ne _ (by decide) (by change 1 ≠ 2; omega)]
    exact h1_val
  · intro i hi
    have hlt : i < 31 := by omega
    exact hUnt hlt (by omega) (by omega) (by omega)


private theorem addge_b2_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 18) (pcAt base 21) (fun s' => s' = s)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addGeSlot s₀.regs.SP_EL0 15 ∧ gprAt t 1 = bPtr + 32#64 ∧ gprAt t 2 = aPtr + 64#64 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg20 : g[20] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x20
  have hg21 : g[21] = bPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x21
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block2 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block2_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have h0_val : (b2_g_19 base g sp none V)[0] = addGeSlot s₀.regs.SP_EL0 15 := by
    unfold b2_g_19
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 18) sp g 0 29 96 (by decide)]
    have hrn' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hg29
    rw [hrn', addge_fp_sub96]
  have h1_val : (b2_g_20 base g sp none V)[1] = bPtr + 32#64 := by
    unfold b2_g_20
    generalize hg_p : b2_g_19 base g sp none V = gp
    have hrn' : gp[(21 : BitVec 5).toNat] = bPtr := by
      rw [← hg_p]
      unfold b2_g_19; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg21
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 19) sp gp 1 21 32 (by decide), hrn', addge_ptr_add32]
  have h2_val : (b2_g_21 base g sp none V)[2] = aPtr + 64#64 := by
    unfold b2_g_21
    generalize hg_p : b2_g_20 base g sp none V = gp
    have hrn' : gp[(20 : BitVec 5).toNat] = aPtr := by
      rw [← hg_p]
      unfold b2_g_20; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b2_g_19; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg20
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 20) sp gp 2 20 64 (by decide), hrn', addge_ptr_add64]
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b2_g_21; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b2_g_20; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b2_g_19; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    addGeState_step_reg hSt hGe hLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b2_g_21; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b2_g_20; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h0_val
  · rw [gprAt_of_atState hT (by decide)]
    unfold b2_g_21; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h1_val
  · rw [gprAt_of_atState hT (by decide)]
    exact h2_val
  · intro i hi
    have hlt : i < 31 := by omega
    exact hUnt hlt (by omega) (by omega) (by omega)


private theorem addge_b3_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 22) (pcAt base 25) (fun s' => s' = s)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addGeSlot s₀.regs.SP_EL0 15 ∧ gprAt t 1 = addGeSlot s₀.regs.SP_EL0 15 ∧ gprAt t 2 = addGeSlot s₀.regs.SP_EL0 17 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block3 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block3_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have h0_val : (b3_g_23 base g sp none V)[0] = addGeSlot s₀.regs.SP_EL0 15 := by
    unfold b3_g_23
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 22) sp g 0 29 96 (by decide)]
    have hrn' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hg29
    rw [hrn', addge_fp_sub96]
  have h1_val : (b3_g_24 base g sp none V)[1] = addGeSlot s₀.regs.SP_EL0 15 := by
    unfold b3_g_24
    generalize hg_p : b3_g_23 base g sp none V = gp
    have hrn' : gp[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := by
      rw [← hg_p]
      unfold b3_g_23; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 23) sp gp 1 29 96 (by decide), hrn', addge_fp_sub96]
  have h2_val : (b3_g_25 base g sp none V)[2] = addGeSlot s₀.regs.SP_EL0 17 := by
    unfold b3_g_25
    generalize hg_p : b3_g_24 base g sp none V = gp
    have hrn' : gp[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := by
      rw [← hg_p]
      unfold b3_g_24; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b3_g_23; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 24) sp gp 2 29 32 (by decide), hrn', addge_fp_sub32]
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b3_g_25; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b3_g_24; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b3_g_23; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    addGeState_step_reg hSt hGe hLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b3_g_25; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_24; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h0_val
  · rw [gprAt_of_atState hT (by decide)]
    unfold b3_g_25; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h1_val
  · rw [gprAt_of_atState hT (by decide)]
    exact h2_val
  · intro i hi
    have hlt : i < 31 := by omega
    exact hUnt hlt (by omega) (by omega) (by omega)


private theorem addge_b4_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 26) (pcAt base 29) (fun s' => s' = s)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addGeSlot s₀.regs.SP_EL0 14 ∧ gprAt t 1 = addGeSlot s₀.regs.SP_EL0 16 ∧ gprAt t 2 = aPtr ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg20 : g[20] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x20
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block4 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block4_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have h0_val : (b4_g_27 base g sp none V)[0] = addGeSlot s₀.regs.SP_EL0 14 := by
    unfold b4_g_27
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 26) sp g 0 29 128 (by decide)]
    have hrn' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hg29
    rw [hrn', addge_fp_sub128]
  have h1_val : (b4_g_28 base g sp none V)[1] = addGeSlot s₀.regs.SP_EL0 16 := by
    unfold b4_g_28
    generalize hg_p : b4_g_27 base g sp none V = gp
    have hrn' : gp[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := by
      rw [← hg_p]
      unfold b4_g_27; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 27) sp gp 1 29 64 (by decide), hrn', addge_fp_sub64]
  have h2_val : (b4_g_29 base g sp none V)[2] = aPtr := by
    unfold b4_g_29
    generalize hg_p : b4_g_28 base g sp none V = gp
    have hrn : gp[20] = aPtr := by
      rw [← hg_p]
      unfold b4_g_28; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b4_g_27; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg20
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val gp 20 2 (by decide)]; exact hrn
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b4_g_29; rw [getElem_setIfInBounds_ne _ hi (by change 2 ≠ i; omega)]
    unfold b4_g_28; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b4_g_27; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    addGeState_step_reg hSt hGe hLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b4_g_29; rw [getElem_setIfInBounds_ne _ (by decide) (by change 2 ≠ 0; omega)]
    unfold b4_g_28; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h0_val
  · rw [gprAt_of_atState hT (by decide)]
    unfold b4_g_29; rw [getElem_setIfInBounds_ne _ (by decide) (by change 2 ≠ 1; omega)]
    exact h1_val
  · rw [gprAt_of_atState hT (by decide)]
    exact h2_val
  · intro i hi
    have hlt : i < 31 := by omega
    exact hUnt hlt (by omega) (by omega) (by omega)


private theorem addge_b5_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 30) (pcAt base 33) (fun s' => s' = s)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addGeSlot s₀.regs.SP_EL0 13 ∧ gprAt t 1 = addGeSlot s₀.regs.SP_EL0 15 ∧ gprAt t 2 = aPtr + 32#64 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg20 : g[20] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x20
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block5 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block5_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have h0_val : (b5_g_31 base g sp none V)[0] = addGeSlot s₀.regs.SP_EL0 13 := by
    unfold b5_g_31
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 30) sp g 0 29 160 (by decide)]
    have hrn' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hg29
    rw [hrn', addge_fp_sub160]
  have h1_val : (b5_g_32 base g sp none V)[1] = addGeSlot s₀.regs.SP_EL0 15 := by
    unfold b5_g_32
    generalize hg_p : b5_g_31 base g sp none V = gp
    have hrn' : gp[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := by
      rw [← hg_p]
      unfold b5_g_31; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 31) sp gp 1 29 96 (by decide), hrn', addge_fp_sub96]
  have h2_val : (b5_g_33 base g sp none V)[2] = aPtr + 32#64 := by
    unfold b5_g_33
    generalize hg_p : b5_g_32 base g sp none V = gp
    have hrn' : gp[(20 : BitVec 5).toNat] = aPtr := by
      rw [← hg_p]
      unfold b5_g_32; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b5_g_31; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg20
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 32) sp gp 2 20 32 (by decide), hrn', addge_ptr_add32]
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b5_g_33; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b5_g_32; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b5_g_31; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    addGeState_step_reg hSt hGe hLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b5_g_33; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b5_g_32; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h0_val
  · rw [gprAt_of_atState hT (by decide)]
    unfold b5_g_33; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h1_val
  · rw [gprAt_of_atState hT (by decide)]
    exact h2_val
  · intro i hi
    have hlt : i < 31 := by omega
    exact hUnt hlt (by omega) (by omega) (by omega)


private theorem addge_b6_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 34) (pcAt base 35) (fun s' => s' = s)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = aPtr + 64#64 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg20 : g[20] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x20
  obtain ⟨n, t, r, hAt', hT⟩ := block6 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block6_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have h0_val : (b6_g_35 base g sp none V)[0] = aPtr + 64#64 := by
    unfold b6_g_35
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 34) sp g 0 20 64 (by decide)]
    have hrn' : g[(20 : BitVec 5).toNat] = aPtr := hg20
    rw [hrn', addge_ptr_add64]
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → gprAt t i = gprAt s i := by
    intro i hi h0
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b6_g_35; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    addGeState_step_reg hSt hGe hLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide))
      (hUnt (by decide) (by decide))
      (hUnt (by decide) (by decide))
      (hUnt (by decide) (by decide))
      (hUnt (by decide) (by decide))
      hAg, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    exact h0_val
  · intro i hi
    have hlt : i < 31 := by omega
    exact hUnt hlt (by omega)


/-! ## Block 7 Summary (`[36 .. 40)`): Load `b.inf`, Save `a_inf` (`x23`) and `b_inf` (`x22`) -/

private theorem addge_b7_ldr_off : LoadStore.LdrImmU.offset (⟨1, 8, 21, 8⟩) = 64#64 := by decide
private theorem addge_b7_ldr_db  : IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 8, 21, 8⟩)) = 8 := by decide

private theorem addge_b7_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr x0In : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State) (b : GeVal)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hbLow : bPtr.toNat + 72 ≤ 2 ^ 55)
    (hbNorm : ∀ j < 72, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (bPtr + BitVec.ofNat 64 j))
    (hbAl : Mem.Store.isAligned (bPtr + 64#64) 8 = true)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) (hB : GeMemAt s bPtr b) (h0In : gprAt s 0 = x0In) :
    Contract E (pcAt base 36) (pcAt base 40) (fun s' => s' = s)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addGeSlot s₀.regs.SP_EL0 14 ∧
        gprAt t 22 = b.inf &&& 1#64 ∧
        gprAt t 23 = x0In ∧
        MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg21 : g[21] = bPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x21
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  have hg0  : g[0]  = x0In := by rw [← gprAt_eq_getElem (by decide)]; exact h0In
  let d36 : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 8, 21, 8⟩)) * 8) :=
    b.inf.cast (by decide)
  have hOk : Block7Ok E s₀ base g sp none V d36 := by
    refine ⟨?_, ?_⟩
    · rw [baseOf_gpr _ _ 21#5 (by decide), show g[(21#5).toNat] = bPtr from hg21, addge_b7_ldr_off]
      refine { low := by rw [addge_b7_ldr_db, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
               normal := fun j hj => by rw [addge_b7_ldr_db] at hj; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hbNorm (64 + j) (by omega)
               bytes := fun j hj => by
                 rw [addge_b7_ldr_db] at hj
                 dsimp only [V]; rw [el0ReadByte_seeReset]
                 have heq_b : b.inf.extractLsb' (8 * j) 8 = d36.extractLsb' (8 * j) 8 := rfl
                 rw [← heq_b]; exact hB.2.2 j hj }
    · rw [baseOf_gpr _ _ 21#5 (by decide), show g[(21#5).toNat] = bPtr from hg21, addge_b7_ldr_off, addge_b7_ldr_db]
      exact hbAl
  obtain ⟨n, t, r, hAt', hT⟩ := block7 E good det s₀ base g sp none V d36 hCode hOk s hAt hS
  dsimp only [atSnap, block7_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have h37_8 : (b7_g_37 base g sp none V d36)[8] = b.inf := by
    unfold b7_g_37; rw [getElem_setIfInBounds_eq _ (by decide)]
    exact loadVal_64_id (d36.cast (by decide))
  have h37_ne : ∀ {i : Nat} (hi : i < 31), i ≠ 8 → (b7_g_37 base g sp none V d36)[i] = g[i] := by
    intro i hi hne; unfold b7_g_37; exact getElem_setIfInBounds_ne _ hi (by omega) _
  have h38_23 : (b7_g_38 base g sp none V d36)[23] = x0In := by
    unfold b7_g_38; generalize hg37 : b7_g_37 base g sp none V d36 = g37
    have h0' : g37[0] = x0In := by rw [← hg37, h37_ne (by decide) (by decide), hg0]
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g37 0 23 (by decide)]; exact h0'
  have h38_ne : ∀ {i : Nat} (hi : i < 31), i ≠ 23 → (b7_g_38 base g sp none V d36)[i] = (b7_g_37 base g sp none V d36)[i] := by
    intro i hi hne; unfold b7_g_38; exact getElem_setIfInBounds_ne _ hi (by change 23 ≠ i; omega) _
  have h39_0 : (b7_g_39 base g sp none V d36)[0] = addGeSlot s₀.regs.SP_EL0 14 := by
    unfold b7_g_39; generalize hg38 : b7_g_38 base g sp none V d36 = g38
    have h29' : g38[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := by
      change g38[29] = _; rw [← hg38, h38_ne (by decide) (by decide), h37_ne (by decide) (by decide), hg29]
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 38) sp g38 0 29 128 (by decide), h29', addge_fp_sub128]
  have h39_ne : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → (b7_g_39 base g sp none V d36)[i] = (b7_g_38 base g sp none V d36)[i] := by
    intro i hi hne; unfold b7_g_39; exact getElem_setIfInBounds_ne _ hi (by omega) _
  have h40_22 : (b7_g_40 base g sp none V d36)[22] = b.inf &&& 1#64 := by
    unfold b7_g_40; generalize hg39 : b7_g_39 base g sp none V d36 = g39
    have h8' : g39[8] = b.inf := by rw [← hg39, h39_ne (by decide) (by decide), h38_ne (by decide) (by decide), h37_8]
    rw [getElem_setIfInBounds_eq _ (by decide), addge_and1_imm_val g39, h8']
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 8 → i ≠ 23 → i ≠ 0 → i ≠ 22 → gprAt t i = gprAt s i := by
    intro i hi h8 h23 h0 h22
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b7_g_40; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    rw [h39_ne hi h0, h38_ne hi h23, h37_ne hi h8]
  refine ⟨n, t, r, hAt',
    addGeState_step_reg hSt hGe hLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide) (by decide)) hAg,
    ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]; unfold b7_g_40; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h39_0]
  · rw [gprAt_of_atState hT (by decide)]; exact h40_22
  · rw [gprAt_of_atState hT (by decide)]; unfold b7_g_40; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h39_ne (by decide) (by decide), h38_23]


private theorem addge_b8_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr x0In : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) (h0In : gprAt s 0 = x0In) :
    Contract E (pcAt base 41) (pcAt base 43) (fun s' => s' = s)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addGeSlot s₀.regs.SP_EL0 13 ∧ gprAt t 24 = x0In ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  have hg0  : g[0]  = x0In := by rw [← gprAt_eq_getElem (by decide)]; exact h0In
  obtain ⟨n, t, r, hAt', hT⟩ := block8 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block8_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have h0_val : (b8_g_42 base g sp none V)[24] = x0In := by
    unfold b8_g_42
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g 0 24 (by decide)]; exact hg0
  have h1_val : (b8_g_43 base g sp none V)[0] = addGeSlot s₀.regs.SP_EL0 13 := by
    unfold b8_g_43
    generalize hg_p : b8_g_42 base g sp none V = gp
    have hrn' : gp[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := by
      rw [← hg_p]
      unfold b8_g_42; rw [getElem_setIfInBounds_ne _ (by decide) (by change 24 ≠ 29; omega)]
      exact hg29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 42) sp gp 0 29 160 (by decide), hrn', addge_fp_sub160]
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → i ≠ 24 → gprAt t i = gprAt s i := by
    intro i hi h0 h24
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b8_g_43; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b8_g_42; rw [getElem_setIfInBounds_ne _ hi (by change 24 ≠ i; omega)]
  refine ⟨n, t, r, hAt',
    addGeState_step_reg hSt hGe hLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide))
      hAg, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    exact h1_val
  · rw [gprAt_of_atState hT (by decide)]
    unfold b8_g_43; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h0_val
  · intro i hi
    have hlt : i < 31 := by omega
    exact hUnt hlt (by omega) (by omega)


private theorem addge_b9_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr x0In : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) (h0In : gprAt s 0 = x0In) :
    Contract E (pcAt base 44) (pcAt base 47) (fun s' => s' = s)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addGeSlot s₀.regs.SP_EL0 12 ∧ gprAt t 1 = addGeSlot s₀.regs.SP_EL0 14 ∧ gprAt t 25 = x0In ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  have hg0  : g[0]  = x0In := by rw [← gprAt_eq_getElem (by decide)]; exact h0In
  obtain ⟨n, t, r, hAt', hT⟩ := block9 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block9_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have h0_val : (b9_g_45 base g sp none V)[25] = x0In := by
    unfold b9_g_45
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g 0 25 (by decide)]; exact hg0
  have h1_val : (b9_g_46 base g sp none V)[0] = addGeSlot s₀.regs.SP_EL0 12 := by
    unfold b9_g_46
    generalize hg_p : b9_g_45 base g sp none V = gp
    have hrn' : gp[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := by
      rw [← hg_p]
      unfold b9_g_45; rw [getElem_setIfInBounds_ne _ (by decide) (by change 25 ≠ 29; omega)]
      exact hg29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 45) sp gp 0 29 192 (by decide), hrn', addge_fp_sub192]
  have h2_val : (b9_g_47 base g sp none V)[1] = addGeSlot s₀.regs.SP_EL0 14 := by
    unfold b9_g_47
    generalize hg_p : b9_g_46 base g sp none V = gp
    have hrn' : gp[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := by
      rw [← hg_p]
      unfold b9_g_46; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b9_g_45; rw [getElem_setIfInBounds_ne _ (by decide) (by change 25 ≠ 29; omega)]
      exact hg29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 46) sp gp 1 29 128 (by decide), hrn', addge_fp_sub128]
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 25 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h25
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b9_g_47; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b9_g_46; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b9_g_45; rw [getElem_setIfInBounds_ne _ hi (by change 25 ≠ i; omega)]
  refine ⟨n, t, r, hAt',
    addGeState_step_reg hSt hGe hLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b9_g_47; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h1_val
  · rw [gprAt_of_atState hT (by decide)]
    exact h2_val
  · rw [gprAt_of_atState hT (by decide)]
    unfold b9_g_47; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b9_g_46; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h0_val
  · intro i hi
    have hlt : i < 31 := by omega
    exact hUnt hlt (by omega) (by omega) (by omega)


private theorem addge_b10_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 48) (pcAt base 51) (fun s' => s' = s)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addGeSlot s₀.regs.SP_EL0 11 ∧ gprAt t 1 = addGeSlot s₀.regs.SP_EL0 14 ∧ gprAt t 2 = addGeSlot s₀.regs.SP_EL0 12 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block10 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block10_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have h0_val : (b10_g_49 base g sp none V)[0] = addGeSlot s₀.regs.SP_EL0 11 := by
    unfold b10_g_49
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 48) sp g 0 29 224 (by decide)]
    have hrn' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hg29
    rw [hrn', addge_fp_sub224]
  have h1_val : (b10_g_50 base g sp none V)[1] = addGeSlot s₀.regs.SP_EL0 14 := by
    unfold b10_g_50
    generalize hg_p : b10_g_49 base g sp none V = gp
    have hrn' : gp[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := by
      rw [← hg_p]
      unfold b10_g_49; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 49) sp gp 1 29 128 (by decide), hrn', addge_fp_sub128]
  have h2_val : (b10_g_51 base g sp none V)[2] = addGeSlot s₀.regs.SP_EL0 12 := by
    unfold b10_g_51
    generalize hg_p : b10_g_50 base g sp none V = gp
    have hrn' : gp[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := by
      rw [← hg_p]
      unfold b10_g_50; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b10_g_49; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 50) sp gp 2 29 192 (by decide), hrn', addge_fp_sub192]
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b10_g_51; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b10_g_50; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b10_g_49; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    addGeState_step_reg hSt hGe hLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b10_g_51; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b10_g_50; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h0_val
  · rw [gprAt_of_atState hT (by decide)]
    unfold b10_g_51; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h1_val
  · rw [gprAt_of_atState hT (by decide)]
    exact h2_val
  · intro i hi
    have hlt : i < 31 := by omega
    exact hUnt hlt (by omega) (by omega) (by omega)


private theorem addge_b11_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 52) (pcAt base 55) (fun s' => s' = s)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addGeSlot s₀.regs.SP_EL0 10 ∧ gprAt t 1 = aPtr ∧ gprAt t 2 = addGeSlot s₀.regs.SP_EL0 12 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg20 : g[20] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x20
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block11 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block11_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have h0_val : (b11_g_53 base g sp none V)[0] = addGeSlot s₀.regs.SP_EL0 10 := by
    unfold b11_g_53
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 52) sp g 0 29 256 (by decide)]
    have hrn' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := hg29
    rw [hrn', addge_fp_sub256]
  have h1_val : (b11_g_54 base g sp none V)[2] = addGeSlot s₀.regs.SP_EL0 12 := by
    unfold b11_g_54
    generalize hg_p : b11_g_53 base g sp none V = gp
    have hrn' : gp[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := by
      rw [← hg_p]
      unfold b11_g_53; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 53) sp gp 2 29 192 (by decide), hrn', addge_fp_sub192]
  have h2_val : (b11_g_55 base g sp none V)[1] = aPtr := by
    unfold b11_g_55
    generalize hg_p : b11_g_54 base g sp none V = gp
    have hrn : gp[20] = aPtr := by
      rw [← hg_p]
      unfold b11_g_54; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b11_g_53; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg20
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val gp 20 1 (by decide)]; exact hrn
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b11_g_55; rw [getElem_setIfInBounds_ne _ hi (by change 1 ≠ i; omega)]
    unfold b11_g_54; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b11_g_53; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    addGeState_step_reg hSt hGe hLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b11_g_55; rw [getElem_setIfInBounds_ne _ (by decide) (by change 1 ≠ 0; omega)]
    unfold b11_g_54; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h0_val
  · rw [gprAt_of_atState hT (by decide)]
    exact h2_val
  · rw [gprAt_of_atState hT (by decide)]
    unfold b11_g_55; rw [getElem_setIfInBounds_ne _ (by decide) (by change 1 ≠ 2; omega)]
    exact h1_val
  · intro i hi
    have hlt : i < 31 := by omega
    exact hUnt hlt (by omega) (by omega) (by omega)


private theorem addge_b12_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 56) (pcAt base 59) (fun s' => s' = s)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addGeSlot s₀.regs.SP_EL0 6 ∧ gprAt t 1 = addGeSlot s₀.regs.SP_EL0 13 ∧ gprAt t 26 = addGeSlot s₀.regs.SP_EL0 6 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block12 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block12_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have h0_val : (b12_g_57 base g sp none V)[0] = addGeSlot s₀.regs.SP_EL0 6 := by
    unfold b12_g_57
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 56) sp _ 0 192]
    dsimp only [sp]; rw [hSt.sp, addge_sp_add192]
  have h1_val : (b12_g_58 base g sp none V)[1] = addGeSlot s₀.regs.SP_EL0 13 := by
    unfold b12_g_58
    generalize hg_p : b12_g_57 base g sp none V = gp
    have hrn' : gp[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := by
      rw [← hg_p]
      unfold b12_g_57; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 57) sp gp 1 29 160 (by decide), hrn', addge_fp_sub160]
  have h2_val : (b12_g_59 base g sp none V)[26] = addGeSlot s₀.regs.SP_EL0 6 := by
    unfold b12_g_59
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 58) sp _ 26 192]
    dsimp only [sp]; rw [hSt.sp, addge_sp_add192]
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 26 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h26
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b12_g_59; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b12_g_58; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b12_g_57; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    addGeState_step_reg hSt hGe hLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b12_g_59; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b12_g_58; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h0_val
  · rw [gprAt_of_atState hT (by decide)]
    unfold b12_g_59; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h1_val
  · rw [gprAt_of_atState hT (by decide)]
    exact h2_val
  · intro i hi
    have hlt : i < 31 := by omega
    exact hUnt hlt (by omega) (by omega) (by omega)


private theorem addge_b13_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 60) (pcAt base 63) (fun s' => s' = s)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addGeSlot s₀.regs.SP_EL0 6 ∧ gprAt t 1 = addGeSlot s₀.regs.SP_EL0 6 ∧ gprAt t 2 = addGeSlot s₀.regs.SP_EL0 11 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block13 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block13_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have h0_val : (b13_g_61 base g sp none V)[0] = addGeSlot s₀.regs.SP_EL0 6 := by
    unfold b13_g_61
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 60) sp _ 0 192]
    dsimp only [sp]; rw [hSt.sp, addge_sp_add192]
  have h1_val : (b13_g_62 base g sp none V)[1] = addGeSlot s₀.regs.SP_EL0 6 := by
    unfold b13_g_62
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 61) sp _ 1 192]
    dsimp only [sp]; rw [hSt.sp, addge_sp_add192]
  have h2_val : (b13_g_63 base g sp none V)[2] = addGeSlot s₀.regs.SP_EL0 11 := by
    unfold b13_g_63
    generalize hg_p : b13_g_62 base g sp none V = gp
    have hrn' : gp[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := by
      rw [← hg_p]
      unfold b13_g_62; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b13_g_61; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 62) sp gp 2 29 224 (by decide), hrn', addge_fp_sub224]
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b13_g_63; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b13_g_62; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b13_g_61; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    addGeState_step_reg hSt hGe hLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b13_g_63; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b13_g_62; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h0_val
  · rw [gprAt_of_atState hT (by decide)]
    unfold b13_g_63; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h1_val
  · rw [gprAt_of_atState hT (by decide)]
    exact h2_val
  · intro i hi
    have hlt : i < 31 := by omega
    exact hUnt hlt (by omega) (by omega) (by omega)


private theorem addge_b14_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 64) (pcAt base 67) (fun s' => s' = s)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addGeSlot s₀.regs.SP_EL0 6 ∧ gprAt t 1 = addGeSlot s₀.regs.SP_EL0 6 ∧ gprAt t 2 = addGeSlot s₀.regs.SP_EL0 10 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block14 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block14_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have h0_val : (b14_g_65 base g sp none V)[0] = addGeSlot s₀.regs.SP_EL0 6 := by
    unfold b14_g_65
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 64) sp _ 0 192]
    dsimp only [sp]; rw [hSt.sp, addge_sp_add192]
  have h1_val : (b14_g_66 base g sp none V)[1] = addGeSlot s₀.regs.SP_EL0 6 := by
    unfold b14_g_66
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 65) sp _ 1 192]
    dsimp only [sp]; rw [hSt.sp, addge_sp_add192]
  have h2_val : (b14_g_67 base g sp none V)[2] = addGeSlot s₀.regs.SP_EL0 10 := by
    unfold b14_g_67
    generalize hg_p : b14_g_66 base g sp none V = gp
    have hrn' : gp[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := by
      rw [← hg_p]
      unfold b14_g_66; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b14_g_65; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 66) sp gp 2 29 256 (by decide), hrn', addge_fp_sub256]
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b14_g_67; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b14_g_66; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b14_g_65; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    addGeState_step_reg hSt hGe hLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b14_g_67; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b14_g_66; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h0_val
  · rw [gprAt_of_atState hT (by decide)]
    unfold b14_g_67; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h1_val
  · rw [gprAt_of_atState hT (by decide)]
    exact h2_val
  · intro i hi
    have hlt : i < 31 := by omega
    exact hUnt hlt (by omega) (by omega) (by omega)


private theorem addge_b15_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 68) (pcAt base 71) (fun s' => s' = s)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addGeSlot s₀.regs.SP_EL0 6 ∧ gprAt t 1 = addGeSlot s₀.regs.SP_EL0 6 ∧ gprAt t 2 = addGeSlot s₀.regs.SP_EL0 10 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block15 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block15_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have h0_val : (b15_g_69 base g sp none V)[0] = addGeSlot s₀.regs.SP_EL0 6 := by
    unfold b15_g_69
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 68) sp _ 0 192]
    dsimp only [sp]; rw [hSt.sp, addge_sp_add192]
  have h1_val : (b15_g_70 base g sp none V)[1] = addGeSlot s₀.regs.SP_EL0 6 := by
    unfold b15_g_70
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 69) sp _ 1 192]
    dsimp only [sp]; rw [hSt.sp, addge_sp_add192]
  have h2_val : (b15_g_71 base g sp none V)[2] = addGeSlot s₀.regs.SP_EL0 10 := by
    unfold b15_g_71
    generalize hg_p : b15_g_70 base g sp none V = gp
    have hrn' : gp[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := by
      rw [← hg_p]
      unfold b15_g_70; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b15_g_69; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 70) sp gp 2 29 256 (by decide), hrn', addge_fp_sub256]
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b15_g_71; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b15_g_70; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b15_g_69; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    addGeState_step_reg hSt hGe hLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b15_g_71; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b15_g_70; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h0_val
  · rw [gprAt_of_atState hT (by decide)]
    unfold b15_g_71; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h1_val
  · rw [gprAt_of_atState hT (by decide)]
    exact h2_val
  · intro i hi
    have hlt : i < 31 := by omega
    exact hUnt hlt (by omega) (by omega) (by omega)


private theorem addge_b16_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 72) (pcAt base 75) (fun s' => s' = s)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addGeSlot s₀.regs.SP_EL0 9 ∧ gprAt t 1 = addGeSlot s₀.regs.SP_EL0 10 ∧ gprAt t 2 = addGeSlot s₀.regs.SP_EL0 6 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block16 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block16_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have h0_val : (b16_g_73 base g sp none V)[0] = addGeSlot s₀.regs.SP_EL0 9 := by
    unfold b16_g_73
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 72) sp _ 0 288]
    dsimp only [sp]; rw [hSt.sp, addge_sp_add288]
  have h1_val : (b16_g_74 base g sp none V)[1] = addGeSlot s₀.regs.SP_EL0 10 := by
    unfold b16_g_74
    generalize hg_p : b16_g_73 base g sp none V = gp
    have hrn' : gp[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := by
      rw [← hg_p]
      unfold b16_g_73; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 73) sp gp 1 29 256 (by decide), hrn', addge_fp_sub256]
  have h2_val : (b16_g_75 base g sp none V)[2] = addGeSlot s₀.regs.SP_EL0 6 := by
    unfold b16_g_75
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 74) sp _ 2 192]
    dsimp only [sp]; rw [hSt.sp, addge_sp_add192]
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b16_g_75; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b16_g_74; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b16_g_73; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    addGeState_step_reg hSt hGe hLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b16_g_75; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b16_g_74; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h0_val
  · rw [gprAt_of_atState hT (by decide)]
    unfold b16_g_75; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h1_val
  · rw [gprAt_of_atState hT (by decide)]
    exact h2_val
  · intro i hi
    have hlt : i < 31 := by omega
    exact hUnt hlt (by omega) (by omega) (by omega)


private theorem addge_b17_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) (h26In : gprAt s 26 = addGeSlot s₀.regs.SP_EL0 6) :
    Contract E (pcAt base 76) (pcAt base 79) (fun s' => s' = s)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addGeSlot s₀.regs.SP_EL0 7 ∧ gprAt t 1 = addGeSlot s₀.regs.SP_EL0 13 ∧ gprAt t 2 = addGeSlot s₀.regs.SP_EL0 9 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  have hg26 : g[26] = addGeSlot s₀.regs.SP_EL0 6 := by rw [← gprAt_eq_getElem (by decide)]; exact h26In
  obtain ⟨n, t, r, hAt', hT⟩ := block17 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block17_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have h0_val : (b17_g_77 base g sp none V)[0] = addGeSlot s₀.regs.SP_EL0 7 := by
    unfold b17_g_77
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 76) sp g 0 26 32 (by decide)]
    have hrn' : g[(26 : BitVec 5).toNat] = addGeSlot s₀.regs.SP_EL0 6 := hg26
    rw [hrn', addge_x26_add32]
  have h1_val : (b17_g_78 base g sp none V)[1] = addGeSlot s₀.regs.SP_EL0 13 := by
    unfold b17_g_78
    generalize hg_p : b17_g_77 base g sp none V = gp
    have hrn' : gp[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := by
      rw [← hg_p]
      unfold b17_g_77; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 77) sp gp 1 29 160 (by decide), hrn', addge_fp_sub160]
  have h2_val : (b17_g_79 base g sp none V)[2] = addGeSlot s₀.regs.SP_EL0 9 := by
    unfold b17_g_79
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 78) sp _ 2 288]
    dsimp only [sp]; rw [hSt.sp, addge_sp_add288]
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b17_g_79; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b17_g_78; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b17_g_77; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    addGeState_step_reg hSt hGe hLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b17_g_79; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b17_g_78; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h0_val
  · rw [gprAt_of_atState hT (by decide)]
    unfold b17_g_79; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h1_val
  · rw [gprAt_of_atState hT (by decide)]
    exact h2_val
  · intro i hi
    have hlt : i < 31 := by omega
    exact hUnt hlt (by omega) (by omega) (by omega)


private theorem addge_b18_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 80) (pcAt base 83) (fun s' => s' = s)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addGeSlot s₀.regs.SP_EL0 9 ∧ gprAt t 1 = aPtr + 32#64 ∧ gprAt t 2 = addGeSlot s₀.regs.SP_EL0 11 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg20 : g[20] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x20
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block18 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block18_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have h0_val : (b18_g_81 base g sp none V)[0] = addGeSlot s₀.regs.SP_EL0 9 := by
    unfold b18_g_81
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 80) sp _ 0 288]
    dsimp only [sp]; rw [hSt.sp, addge_sp_add288]
  have h1_val : (b18_g_82 base g sp none V)[1] = aPtr + 32#64 := by
    unfold b18_g_82
    generalize hg_p : b18_g_81 base g sp none V = gp
    have hrn' : gp[(20 : BitVec 5).toNat] = aPtr := by
      rw [← hg_p]
      unfold b18_g_81; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg20
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 81) sp gp 1 20 32 (by decide), hrn', addge_ptr_add32]
  have h2_val : (b18_g_83 base g sp none V)[2] = addGeSlot s₀.regs.SP_EL0 11 := by
    unfold b18_g_83
    generalize hg_p : b18_g_82 base g sp none V = gp
    have hrn' : gp[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := by
      rw [← hg_p]
      unfold b18_g_82; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b18_g_81; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 82) sp gp 2 29 224 (by decide), hrn', addge_fp_sub224]
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b18_g_83; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b18_g_82; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b18_g_81; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    addGeState_step_reg hSt hGe hLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b18_g_83; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b18_g_82; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h0_val
  · rw [gprAt_of_atState hT (by decide)]
    unfold b18_g_83; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h1_val
  · rw [gprAt_of_atState hT (by decide)]
    exact h2_val
  · intro i hi
    have hlt : i < 31 := by omega
    exact hUnt hlt (by omega) (by omega) (by omega)


private theorem addge_b19_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) (h26In : gprAt s 26 = addGeSlot s₀.regs.SP_EL0 6) :
    Contract E (pcAt base 84) (pcAt base 87) (fun s' => s' = s)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addGeSlot s₀.regs.SP_EL0 7 ∧ gprAt t 1 = addGeSlot s₀.regs.SP_EL0 7 ∧ gprAt t 2 = addGeSlot s₀.regs.SP_EL0 9 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg26 : g[26] = addGeSlot s₀.regs.SP_EL0 6 := by rw [← gprAt_eq_getElem (by decide)]; exact h26In
  obtain ⟨n, t, r, hAt', hT⟩ := block19 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block19_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have h0_val : (b19_g_85 base g sp none V)[0] = addGeSlot s₀.regs.SP_EL0 7 := by
    unfold b19_g_85
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 84) sp g 0 26 32 (by decide)]
    have hrn' : g[(26 : BitVec 5).toNat] = addGeSlot s₀.regs.SP_EL0 6 := hg26
    rw [hrn', addge_x26_add32]
  have h1_val : (b19_g_86 base g sp none V)[1] = addGeSlot s₀.regs.SP_EL0 7 := by
    unfold b19_g_86
    generalize hg_p : b19_g_85 base g sp none V = gp
    have hrn' : gp[(26 : BitVec 5).toNat] = addGeSlot s₀.regs.SP_EL0 6 := by
      rw [← hg_p]
      unfold b19_g_85; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg26
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 85) sp gp 1 26 32 (by decide), hrn', addge_x26_add32]
  have h2_val : (b19_g_87 base g sp none V)[2] = addGeSlot s₀.regs.SP_EL0 9 := by
    unfold b19_g_87
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 86) sp _ 2 288]
    dsimp only [sp]; rw [hSt.sp, addge_sp_add288]
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b19_g_87; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b19_g_86; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b19_g_85; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    addGeState_step_reg hSt hGe hLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b19_g_87; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b19_g_86; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h0_val
  · rw [gprAt_of_atState hT (by decide)]
    unfold b19_g_87; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h1_val
  · rw [gprAt_of_atState hT (by decide)]
    exact h2_val
  · intro i hi
    have hlt : i < 31 := by omega
    exact hUnt hlt (by omega) (by omega) (by omega)


private theorem addge_b20_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) (h26In : gprAt s 26 = addGeSlot s₀.regs.SP_EL0 6) :
    Contract E (pcAt base 88) (pcAt base 91) (fun s' => s' = s)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addGeSlot s₀.regs.SP_EL0 8 ∧ gprAt t 1 = aPtr + 64#64 ∧ gprAt t 2 = addGeSlot s₀.regs.SP_EL0 14 ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg20 : g[20] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x20
  have hg29 : g[29] = s₀.regs.SP_EL0 - 96#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  have hg26 : g[26] = addGeSlot s₀.regs.SP_EL0 6 := by rw [← gprAt_eq_getElem (by decide)]; exact h26In
  obtain ⟨n, t, r, hAt', hT⟩ := block20 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block20_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have h0_val : (b20_g_89 base g sp none V)[0] = addGeSlot s₀.regs.SP_EL0 8 := by
    unfold b20_g_89
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 88) sp g 0 26 64 (by decide)]
    have hrn' : g[(26 : BitVec 5).toNat] = addGeSlot s₀.regs.SP_EL0 6 := hg26
    rw [hrn', addge_x26_add64]
  have h1_val : (b20_g_90 base g sp none V)[1] = aPtr + 64#64 := by
    unfold b20_g_90
    generalize hg_p : b20_g_89 base g sp none V = gp
    have hrn' : gp[(20 : BitVec 5).toNat] = aPtr := by
      rw [← hg_p]
      unfold b20_g_89; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg20
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 89) sp gp 1 20 64 (by decide), hrn', addge_ptr_add64]
  have h2_val : (b20_g_91 base g sp none V)[2] = addGeSlot s₀.regs.SP_EL0 14 := by
    unfold b20_g_91
    generalize hg_p : b20_g_90 base g sp none V = gp
    have hrn' : gp[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 96#64 := by
      rw [← hg_p]
      unfold b20_g_90; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b20_g_89; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 90) sp gp 2 29 128 (by decide), hrn', addge_fp_sub128]
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b20_g_91; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b20_g_90; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b20_g_89; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    addGeState_step_reg hSt hGe hLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b20_g_91; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b20_g_90; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h0_val
  · rw [gprAt_of_atState hT (by decide)]
    unfold b20_g_91; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h1_val
  · rw [gprAt_of_atState hT (by decide)]
    exact h2_val
  · intro i hi
    have hlt : i < 31 := by omega
    exact hUnt hlt (by omega) (by omega) (by omega)


private theorem addge_b21_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) :
    Contract E (pcAt base 92) (pcAt base 94) (fun s' => s' = s)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addGeSlot s₀.regs.SP_EL0 3 ∧ gprAt t 1 = aPtr ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg20 : g[20] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x20
  obtain ⟨n, t, r, hAt', hT⟩ := block21 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block21_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have h0_val : (b21_g_93 base g sp none V)[0] = addGeSlot s₀.regs.SP_EL0 3 := by
    unfold b21_g_93
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 92) sp _ 0 96]
    dsimp only [sp]; rw [hSt.sp, addge_sp_add96]
  have h1_val : (b21_g_94 base g sp none V)[1] = aPtr := by
    unfold b21_g_94
    generalize hg_p : b21_g_93 base g sp none V = gp
    have hrn : gp[20] = aPtr := by
      rw [← hg_p]
      unfold b21_g_93; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg20
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val gp 20 1 (by decide)]; exact hrn
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → i ≠ 1 → gprAt t i = gprAt s i := by
    intro i hi h0 h1
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b21_g_94; rw [getElem_setIfInBounds_ne _ hi (by change 1 ≠ i; omega)]
    unfold b21_g_93; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    addGeState_step_reg hSt hGe hLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide))
      hAg, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b21_g_94; rw [getElem_setIfInBounds_ne _ (by decide) (by change 1 ≠ 0; omega)]
    exact h0_val
  · rw [gprAt_of_atState hT (by decide)]
    exact h1_val
  · intro i hi
    have hlt : i < 31 := by omega
    exact hUnt hlt (by omega) (by omega)


/-! ## Block 22 Summary (`[95 .. 101)`): Compute `is_dbl` (`x2`) & `1 - b_inf` (`x24`) -/

private theorem addge_b22_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr a_inf b_inf h_zero r_zero : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s)
    (ha01 : a_inf = 0#64 ∨ a_inf = 1#64) (hb01 : b_inf = 0#64 ∨ b_inf = 1#64)
    (hh01 : h_zero = 0#64 ∨ h_zero = 1#64) (hr01 : r_zero = 0#64 ∨ r_zero = 1#64)
    (hx22 : gprAt s 22 = b_inf) (hx23 : gprAt s 23 = a_inf)
    (hx24 : gprAt s 24 = h_zero) (hx25 : gprAt s 25 = r_zero) :
    Contract E (pcAt base 95) (pcAt base 101) (fun s' => s' = s)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addGeSlot s₀.regs.SP_EL0 6 ∧
        gprAt t 1 = addGeSlot s₀.regs.SP_EL0 3 ∧
        gprAt t 2 = h_zero &&& r_zero &&& (1#64 - a_inf) &&& (1#64 - b_inf) ∧
        gprAt t 22 = b_inf ∧
        gprAt t 23 = a_inf ∧
        gprAt t 24 = 1#64 - b_inf ∧
        MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg22 : g[22] = b_inf  := by rw [← gprAt_eq_getElem (by decide)]; exact hx22
  have hg23 : g[23] = a_inf  := by rw [← gprAt_eq_getElem (by decide)]; exact hx23
  have hg24 : g[24] = h_zero := by rw [← gprAt_eq_getElem (by decide)]; exact hx24
  have hg25 : g[25] = r_zero := by rw [← gprAt_eq_getElem (by decide)]; exact hx25
  obtain ⟨n, t, r, hAt', hT⟩ := block22 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block22_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have h96_8 : (b22_g_96 base g sp none V)[8] = BitVec.zeroExtend 64 (h_zero.truncate 32 &&& ~~~(a_inf.truncate 32)) := by
    unfold b22_g_96; rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), addge_bic32_val g, hg24, hg23]
  have h96_ne : ∀ {i : Nat} (hi : i < 31), i ≠ 8 → (b22_g_96 base g sp none V)[i] = g[i] := by
    intro i hi hne; unfold b22_g_96; exact getElem_setIfInBounds_ne _ hi (by change 8 ≠ i; omega) _
  have h97_24 : (b22_g_97 base g sp none V)[24] = b_inf ^^^ 1#64 := by
    unfold b22_g_97; generalize hg96 : b22_g_96 base g sp none V = g96
    have h22' : g96[22] = b_inf := by rw [← hg96, h96_ne (by decide) (by decide), hg22]
    rw [getElem_setIfInBounds_eq _ (by decide), addge_eor1_imm_val g96, h22']
  have h97_ne : ∀ {i : Nat} (hi : i < 31), i ≠ 24 → (b22_g_97 base g sp none V)[i] = (b22_g_96 base g sp none V)[i] := by
    intro i hi hne; unfold b22_g_97; exact getElem_setIfInBounds_ne _ hi (by omega) _
  have h98_0 : (b22_g_98 base g sp none V)[0] = addGeSlot s₀.regs.SP_EL0 6 := by
    unfold b22_g_98; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 97) sp _ 0 192]
    dsimp only [sp]; rw [hSt.sp, addge_sp_add192]
  have h98_ne : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → (b22_g_98 base g sp none V)[i] = (b22_g_97 base g sp none V)[i] := by
    intro i hi hne; unfold b22_g_98; exact getElem_setIfInBounds_ne _ hi (by omega) _
  have h99_8 : (b22_g_99 base g sp none V)[8] =
      BitVec.zeroExtend 64 ((BitVec.zeroExtend 64 (h_zero.truncate 32 &&& ~~~(a_inf.truncate 32))).truncate 32 &&& r_zero.truncate 32) := by
    unfold b22_g_99; generalize hg98 : b22_g_98 base g sp none V = g98
    have h8' : g98[8] = BitVec.zeroExtend 64 (h_zero.truncate 32 &&& ~~~(a_inf.truncate 32)) := by
      rw [← hg98, h98_ne (by decide) (by decide), h97_ne (by decide) (by decide), h96_8]
    have h25' : g98[25] = r_zero := by
      rw [← hg98, h98_ne (by decide) (by decide), h97_ne (by decide) (by decide), h96_ne (by decide) (by decide), hg25]
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), addge_and32_val g98, h8', h25']
  have h99_ne : ∀ {i : Nat} (hi : i < 31), i ≠ 8 → (b22_g_99 base g sp none V)[i] = (b22_g_98 base g sp none V)[i] := by
    intro i hi hne; unfold b22_g_99; exact getElem_setIfInBounds_ne _ hi (by change 8 ≠ i; omega) _
  have h100_1 : (b22_g_100 base g sp none V)[1] = addGeSlot s₀.regs.SP_EL0 3 := by
    unfold b22_g_100; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 99) sp _ 1 96]
    dsimp only [sp]; rw [hSt.sp, addge_sp_add96]
  have h100_ne : ∀ {i : Nat} (hi : i < 31), i ≠ 1 → (b22_g_100 base g sp none V)[i] = (b22_g_99 base g sp none V)[i] := by
    intro i hi hne; unfold b22_g_100; exact getElem_setIfInBounds_ne _ hi (by omega) _
  have h101_2 : (b22_g_101 base g sp none V)[2] = h_zero &&& r_zero &&& (1#64 - a_inf) &&& (1#64 - b_inf) := by
    unfold b22_g_101; generalize hg100 : b22_g_100 base g sp none V = g100
    have h8' : g100[8] = BitVec.zeroExtend 64 ((BitVec.zeroExtend 64 (h_zero.truncate 32 &&& ~~~(a_inf.truncate 32))).truncate 32 &&& r_zero.truncate 32) := by
      rw [← hg100, h100_ne (by decide) (by decide), h99_8]
    have h24' : g100[24] = b_inf ^^^ 1#64 := by
      rw [← hg100, h100_ne (by decide) (by decide), h99_ne (by decide) (by decide), h98_ne (by decide) (by decide), h97_24]
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), addge_and64_val g100, h8', h24']
    exact addge_is_dbl_eq a_inf b_inf h_zero r_zero ha01 hb01 hh01 hr01
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 8 → i ≠ 24 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2 h8 h24
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b22_g_101; rw [getElem_setIfInBounds_ne _ hi (by change 2 ≠ i; omega)]
    rw [h100_ne hi h1, h99_ne hi h8, h98_ne hi h0, h97_ne hi h24, h96_ne hi h8]
  refine ⟨n, t, r, hAt',
    addGeState_step_reg hSt hGe hLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hAg,
    ?_, ?_, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]; unfold b22_g_101; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [h100_ne (by decide) (by decide), h99_ne (by decide) (by decide), h98_0]
  · rw [gprAt_of_atState hT (by decide)]; unfold b22_g_101; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h100_1]
  · rw [gprAt_of_atState hT (by decide)]; exact h101_2
  · exact (hUnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx22
  · exact (hUnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx23
  · rw [gprAt_of_atState hT (by decide)]; unfold b22_g_101; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    rw [h100_ne (by decide) (by decide), h99_ne (by decide) (by decide), h98_ne (by decide) (by decide), h97_24]
    exact addge_xor1_eq_sub1 b_inf hb01


/-! ## Block 23 Summary (`[102 .. 115)`): Build `b_j` in `[sp+0, sp+96)` & Setup Call 23 -/

private theorem addge_b23_ldp102 : LoadStore.LdpOffset.offset (⟨1, 0, 9, 21, 8⟩)  = 0#64  := by decide
private theorem addge_b23_ldp109 : LoadStore.LdpOffset.offset (⟨1, 2, 10, 21, 8⟩) = 16#64 := by decide
private theorem addge_b23_ldp111 : LoadStore.LdpOffset.offset (⟨1, 4, 8, 21, 9⟩)  = 32#64 := by decide
private theorem addge_b23_ldp113 : LoadStore.LdpOffset.offset (⟨1, 6, 8, 21, 10⟩) = 48#64 := by decide
private theorem addge_b23_stp106 : LoadStore.StpOffset.offset (⟨1, 10, 31, 31, 31⟩) = 80#64 := by decide
private theorem addge_b23_stp107 : LoadStore.StpOffset.offset (⟨1, 8, 31, 31, 24⟩)  = 64#64 := by decide
private theorem addge_b23_stp108 : LoadStore.StpOffset.offset (⟨1, 0, 9, 31, 8⟩)    = 0#64  := by decide
private theorem addge_b23_stp110 : LoadStore.StpOffset.offset (⟨1, 2, 10, 31, 8⟩)   = 16#64 := by decide
private theorem addge_b23_stp112 : LoadStore.StpOffset.offset (⟨1, 4, 8, 31, 9⟩)    = 32#64 := by decide
private theorem addge_b23_stp114 : LoadStore.StpOffset.offset (⟨1, 6, 8, 31, 10⟩)   = 48#64 := by decide

private theorem addge_b23_regs (base sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113 bPtr a_inf z0 : BitVec 64)
    (hg21 : g[21] = bPtr) (hg23 : g[23] = a_inf) (hg24 : g[24] = z0) :
    let g106 := b23_g_106 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113
    let g110 := b23_g_110 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113
    let g112 := b23_g_112 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113
    let g114 := b23_g_114 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113
    g106[21] = bPtr ∧ g106[24] = z0 ∧ g106[8] = lo102 ∧ g106[9] = hi102 ∧
    g106[0] = sp + BitVec.ofNat 64 (192 : BitVec 12).toNat ∧
    g106[1] = sp + BitVec.ofNat 64 (0 : BitVec 12).toNat ∧
    g106[2] = a_inf ∧
    g110[21] = bPtr ∧ g110[8] = lo109 ∧ g110[10] = hi109 ∧
    g112[21] = bPtr ∧ g112[9] = lo111 ∧ g112[8] = hi111 ∧
    g114[10] = lo113 ∧ g114[8] = hi113 ∧
    g114[0] = sp + BitVec.ofNat 64 (192 : BitVec 12).toNat ∧
    g114[1] = sp + BitVec.ofNat 64 (0 : BitVec 12).toNat ∧
    g114[2] = a_inf ∧
    (∀ {i : Nat} (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 8 → i ≠ 9 → i ≠ 10 → g114[i] = g[i]) := by
  have h103_ne : ∀ {i : Nat} (hi : i < 31), i ≠ 8 → i ≠ 9 → (b23_g_103 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113)[i] = g[i] := by
    intro i hi h8 h9; unfold b23_g_103; rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
  have h104_ne : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → (b23_g_104 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113)[i] = (b23_g_103 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113)[i] := by
    intro i hi h0; unfold b23_g_104; exact getElem_setIfInBounds_ne _ hi (by omega) _
  have h105_ne : ∀ {i : Nat} (hi : i < 31), i ≠ 1 → (b23_g_105 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113)[i] = (b23_g_104 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113)[i] := by
    intro i hi h1; unfold b23_g_105; exact getElem_setIfInBounds_ne _ hi (by omega) _
  have h106_ne : ∀ {i : Nat} (hi : i < 31), i ≠ 2 → (b23_g_106 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113)[i] = (b23_g_105 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113)[i] := by
    intro i hi h2; unfold b23_g_106; exact getElem_setIfInBounds_ne _ hi (by change 2 ≠ i; omega) _
  have h106_0 : (b23_g_106 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113)[0] = sp + BitVec.ofNat 64 (192 : BitVec 12).toNat := by
    rw [h106_ne (by decide) (by decide), h105_ne (by decide) (by decide)]
    unfold b23_g_104; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 103) sp _ 0 192]
  have h106_1 : (b23_g_106 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113)[1] = sp + BitVec.ofNat 64 (0 : BitVec 12).toNat := by
    rw [h106_ne (by decide) (by decide)]
    unfold b23_g_105; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 104) sp _ 1 0]
  have h106_2 : (b23_g_106 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113)[2] = a_inf := by
    unfold b23_g_106; generalize hg105 : b23_g_105 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113 = g105
    have h23' : g105[23] = a_inf := by rw [← hg105, h105_ne (by decide) (by decide), h104_ne (by decide) (by decide), h103_ne (by decide) (by decide) (by decide), hg23]
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g105 23 2 (by decide)]; exact h23'
  have h106_21 : (b23_g_106 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113)[21] = bPtr := by
    rw [h106_ne (by decide) (by decide), h105_ne (by decide) (by decide), h104_ne (by decide) (by decide), h103_ne (by decide) (by decide) (by decide), hg21]
  have h106_24 : (b23_g_106 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113)[24] = z0 := by
    rw [h106_ne (by decide) (by decide), h105_ne (by decide) (by decide), h104_ne (by decide) (by decide), h103_ne (by decide) (by decide) (by decide), hg24]
  have h106_8 : (b23_g_106 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113)[8] = lo102 := by
    rw [h106_ne (by decide) (by decide), h105_ne (by decide) (by decide), h104_ne (by decide) (by decide)]
    unfold b23_g_103; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  have h106_9 : (b23_g_106 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113)[9] = hi102 := by
    rw [h106_ne (by decide) (by decide), h105_ne (by decide) (by decide), h104_ne (by decide) (by decide)]
    unfold b23_g_103; rw [getElem_setIfInBounds_eq _ (by decide)]
  refine ⟨h106_21, h106_24, h106_8, h106_9, h106_0, h106_1, h106_2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold b23_g_110; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h106_21]
  · unfold b23_g_110; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b23_g_110; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b23_g_112; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b23_g_110; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h106_21]
  · unfold b23_g_112; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b23_g_112; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b23_g_114; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b23_g_114; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b23_g_114; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b23_g_112; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b23_g_110; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h106_0]
  · unfold b23_g_114; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b23_g_112; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b23_g_110; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h106_1]
  · unfold b23_g_114; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b23_g_112; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b23_g_110; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h106_2]
  · intro i hi h0 h1 h2 h8 h9 h10
    unfold b23_g_114; rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b23_g_112; rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b23_g_110; rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    rw [h106_ne hi h2, h105_ne hi h1, h104_ne hi h0, h103_ne hi h8 h9]

private theorem addge_b23_mem (base sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113 bPtr a_inf z0 : BitVec 64)
    (hg21 : g[21] = bPtr) (hg23 : g[23] = a_inf) (hg24 : g[24] = z0)
    (hspLow : sp.toNat + 96 ≤ 2 ^ 55) :
    (∀ q, ¬ InRange sp 96 q → b23_V_109 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113 q = V q) ∧
    (∀ q, ¬ InRange sp 96 q → b23_V_111 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113 q = V q) ∧
    (∀ q, ¬ InRange sp 96 q → b23_V_113 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113 q = V q) ∧
    (∀ q, ¬ InRange sp 96 q → b23_V_115 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113 q = V q) ∧
    (∀ j < 16, b23_V_115 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113 (sp + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo102 hi102).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b23_V_115 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113 (sp + 16#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo109 hi109).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b23_V_115 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113 (sp + 32#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo111 hi111).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b23_V_115 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113 (sp + 48#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo113 hi113).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b23_V_115 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113 (sp + 64#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 z0 0#64).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b23_V_115 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113 (sp + 80#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8)) := by
  have hr := addge_b23_regs base sp g fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113 bPtr a_inf z0 hg21 hg23 hg24
  generalize hg106 : b23_g_106 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113 = g106
  generalize hg110 : b23_g_110 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113 = g110
  generalize hg112 : b23_g_112 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113 = g112
  generalize hg114 : b23_g_114 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113 = g114
  rw [hg106, hg110, hg112, hg114] at hr
  have hsub : ∀ {k : Nat}, k < 6 → ∀ q, InRange (sp + BitVec.ofNat 64 (16 * k)) 16 q → InRange sp 96 q :=
    fun {k} hk _ h => inRange_sub (off := 16 * k) (len := 16) (total := 96) (by omega) h
  have hDisj : ∀ {k1 k2 : Nat}, k1 < 6 → k2 < 6 → k1 ≠ k2 →
      DisjointRange (sp + BitVec.ofNat 64 (16 * k1)) 16 (sp + BitVec.ofNat 64 (16 * k2)) 16 :=
    fun {k1 k2} h1 h2 hne => range_sub_disj hspLow (off1 := 16 * k1) (len1 := 16) (off2 := 16 * k2) (len2 := 16) (by omega) (by omega) (by omega)
  have h109_out : ∀ q, ¬ InRange sp 96 q → b23_V_109 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113 q = V q := by
    intro q hq; unfold b23_V_109 b23_V_108 b23_V_107
    simp only [baseOf_sp, addge_b23_stp108, addge_b23_stp107, addge_b23_stp106]
    rw [patch_outside (fun h => hq (hsub (k := 0) (by omega) q h)),
        patch_outside (fun h => hq (hsub (k := 4) (by omega) q h)),
        patch_outside (fun h => hq (hsub (k := 5) (by omega) q h))]
  have h111_out : ∀ q, ¬ InRange sp 96 q → b23_V_111 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113 q = V q := by
    intro q hq; unfold b23_V_111; rw [baseOf_sp, addge_b23_stp110, patch_outside (fun h => hq (hsub (k := 1) (by omega) q h))]; exact h109_out q hq
  have h113_out : ∀ q, ¬ InRange sp 96 q → b23_V_113 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113 q = V q := by
    intro q hq; unfold b23_V_113; rw [baseOf_sp, addge_b23_stp112, patch_outside (fun h => hq (hsub (k := 2) (by omega) q h))]; exact h111_out q hq
  have h115_out : ∀ q, ¬ InRange sp 96 q → b23_V_115 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113 q = V q := by
    intro q hq; unfold b23_V_115; rw [baseOf_sp, addge_b23_stp114, patch_outside (fun h => hq (hsub (k := 3) (by omega) q h))]; exact h113_out q hq
  have h115 : ∀ q, b23_V_115 base g sp fl V lo102 hi102 lo109 hi109 lo111 hi111 lo113 hi113 q =
      patch (patch (patch (patch (patch (patch V
        (sp + 80#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8))
        (sp + 64#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 z0 0#64).extractLsb' (8 * j) 8))
        (sp + 0#64)  16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo102 hi102).extractLsb' (8 * j) 8))
        (sp + 16#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo109 hi109).extractLsb' (8 * j) 8))
        (sp + 32#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo111 hi111).extractLsb' (8 * j) 8))
        (sp + 48#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo113 hi113).extractLsb' (8 * j) 8) q := by
    intro q
    unfold b23_V_115 b23_V_113 b23_V_111 b23_V_109 b23_V_108 b23_V_107
    simp only [hg114, hg112, hg110, hg106, baseOf_sp,
               addge_b23_stp114, addge_b23_stp112, addge_b23_stp110, addge_b23_stp108, addge_b23_stp107, addge_b23_stp106,
               fun g => storeData_64_onGpr g 8#5 (by decide),
               fun g => storeData_64_onGpr g 9#5 (by decide),
               fun g => storeData_64_onGpr g 10#5 (by decide),
               fun g => storeData_64_onGpr g 24#5 (by decide),
               storeData_64_xzr, stpLE_eq_pair16]
    have e106_24 : g106[(24#5).toNat] = z0    := hr.2.1
    have e106_8  : g106[(8#5).toNat]  = lo102 := hr.2.2.1
    have e106_9  : g106[(9#5).toNat]  = hi102 := hr.2.2.2.1
    have e110_8  : g110[(8#5).toNat]  = lo109 := hr.2.2.2.2.2.2.2.2.1
    have e110_10 : g110[(10#5).toNat] = hi109 := hr.2.2.2.2.2.2.2.2.2.1
    have e112_9  : g112[(9#5).toNat]  = lo111 := hr.2.2.2.2.2.2.2.2.2.2.2.1
    have e112_8  : g112[(8#5).toNat]  = hi111 := hr.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e114_10 : g114[(10#5).toNat] = lo113 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e114_8  : g114[(8#5).toNat]  = hi113 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [e106_24, e106_8, e106_9, e110_8, e110_10, e112_9, e112_8, e114_10, e114_8]; rfl
  refine ⟨h109_out, h111_out, h113_out, h115_out, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; rw [h115]
    have hq : ∀ {k}, k < 6 → k ≠ 0 → ¬ InRange (sp + BitVec.ofNat 64 (16 * k)) 16 (sp + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisj hk (by omega) hne _ h ⟨j, hj, by rw [Nat.mul_zero, BitVec.add_zero]⟩
    rw [patch_outside (hq (k := 3) (by omega) (by omega)), patch_outside (hq (k := 2) (by omega) (by omega)),
        patch_outside (hq (k := 1) (by omega) (by omega)), BitVec.add_zero, patch_inside hj (by decide)]
  · intro j hj; rw [h115]
    have hq : ∀ {k}, k < 6 → k ≠ 1 → ¬ InRange (sp + BitVec.ofNat 64 (16 * k)) 16 (sp + 16#64 + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisj hk (by omega) hne _ h ⟨j, hj, rfl⟩
    rw [patch_outside (hq (k := 3) (by omega) (by omega)), patch_outside (hq (k := 2) (by omega) (by omega)),
        patch_inside hj (by decide)]
  · intro j hj; rw [h115]
    have hq : ∀ {k}, k < 6 → k ≠ 2 → ¬ InRange (sp + BitVec.ofNat 64 (16 * k)) 16 (sp + 32#64 + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisj hk (by omega) hne _ h ⟨j, hj, rfl⟩
    rw [patch_outside (hq (k := 3) (by omega) (by omega)), patch_inside hj (by decide)]
  · intro j hj; rw [h115]; rw [patch_inside hj (by decide)]
  · intro j hj; rw [h115]
    have hq : ∀ {k}, k < 6 → k ≠ 4 → ¬ InRange (sp + BitVec.ofNat 64 (16 * k)) 16 (sp + 64#64 + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisj hk (by omega) hne _ h ⟨j, hj, rfl⟩
    rw [patch_outside (hq (k := 3) (by omega) (by omega)), patch_outside (hq (k := 2) (by omega) (by omega)),
        patch_outside (hq (k := 1) (by omega) (by omega)), patch_outside (hq (k := 0) (by omega) (by omega)),
        patch_inside hj (by decide)]
  · intro j hj; rw [h115]
    have hq : ∀ {k}, k < 6 → k ≠ 5 → ¬ InRange (sp + BitVec.ofNat 64 (16 * k)) 16 (sp + 80#64 + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisj hk (by omega) hne _ h ⟨j, hj, rfl⟩
    rw [patch_outside (hq (k := 3) (by omega) (by omega)), patch_outside (hq (k := 2) (by omega) (by omega)),
        patch_outside (hq (k := 1) (by omega) (by omega)), patch_outside (hq (k := 0) (by omega) (by omega)),
        patch_outside (hq (k := 4) (by omega) (by omega)), patch_inside hj (by decide)]

private theorem addge_b23_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr a_inf b_inf z0 : BitVec 64} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (s₀ s : State) (b : GeVal)
    (hPre : GejAddGePre E stacks pres dblStack cmovStack dblPre cmovPre rPtr aPtr bPtr s₀)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) (hB : GeMemAt s bPtr b)
    (hx22 : gprAt s 22 = b_inf) (hx23 : gprAt s 23 = a_inf) (hx24 : gprAt s 24 = z0) :
    Contract E (pcAt base 102) (pcAt base 115) (fun s' => s' = s)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        GejMemAt t (addGeSlot s₀.regs.SP_EL0 0) { x := b.x, y := b.y, z := { d0 := z0, d1 := 0#64, d2 := 0#64, d3 := 0#64 } } ∧
        gprAt t 0 = addGeSlot s₀.regs.SP_EL0 6 ∧
        gprAt t 1 = addGeSlot s₀.regs.SP_EL0 0 ∧
        gprAt t 2 = a_inf ∧
        gprAt t 22 = b_inf ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InRange (addGeSlot s₀.regs.SP_EL0 0) 96 q) s t) := by
  intro s' hAt heq; subst s'
  let sp0 := s₀.regs.SP_EL0; let sp := sp0 - 672#64
  let g := s.regs.gpr; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := by dsimp only [sp, sp0]; rw [← hSt.sp]; exact atState_of_walk hSt.walk
  have hg21 : g[21] = bPtr  := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x21
  have hg23 : g[23] = a_inf := by rw [← gprAt_eq_getElem (by decide)]; exact hx23
  have hg24 : g[24] = z0    := by rw [← gprAt_eq_getElem (by decide)]; exact hx24
  have hspLow : sp.toNat + 96 ≤ 2 ^ 55 := by
    dsimp only [sp]; rw [sp_sub_toNat hPre.spGe672]; have := hPre.spLow; omega
  have hr := addge_b23_regs base sp g none V b.x.d0 b.x.d1 b.x.d2 b.x.d3 b.y.d0 b.y.d1 b.y.d2 b.y.d3 bPtr a_inf z0 hg21 hg23 hg24
  have hm := addge_b23_mem base sp g none V b.x.d0 b.x.d1 b.x.d2 b.x.d3 b.y.d0 b.y.d1 b.y.d2 b.y.d3 bPtr a_inf z0 hg21 hg23 hg24 hspLow
  have hbNotBj : ∀ q, InRange bPtr 72 q → ¬ InRange sp 96 q := fun q hq hsp =>
    hPre.bDisjFrame q hq (inRange_sub (off := 0) (len := 96) (total := 672) (by omega) (by simpa using hsp))
  have hReadB : ∀ (V' : Bytes), (∀ q, ¬ InRange sp 96 q → V' q = V q) →
      ∀ (off : Nat) (ho : off + 16 ≤ 64) (lo hi : BitVec 64),
      (∀ j < 16, el0ReadByte? s (bPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 lo hi).extractLsb' (8 * j) 8)) →
      ReadOK s₀ V' (bPtr + BitVec.ofNat 64 off) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo hi) := by
    intro V' hV' off ho lo hi hmem
    refine { low := by rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hPre.bLow; omega)]; have := hPre.bLow; omega
             normal := fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hPre.bNormal (off + j) (by omega)
             bytes := fun j hj => by
               have hinB : InRange bPtr 72 (bPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 j) :=
                 ⟨off + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
               rw [hV' _ (hbNotBj _ hinB)]; dsimp only [V]; rw [el0ReadByte_seeReset]; exact hmem j hj }
  have hbxP := pair16_of_feMemAt hB.1
  have hbyP := pair16_of_feMemAt hB.2.1
  have hOk : Block23Ok E s₀ base g sp none V b.x.d0 b.x.d1 b.x.d2 b.x.d3 b.y.d0 b.y.d1 b.y.d2 b.y.d3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [baseOf_gpr _ _ 21#5 (by decide), show g[(21#5).toNat] = bPtr from hg21, addge_b23_ldp102]
      exact hReadB V (fun _ _ => rfl) 0 (by omega) b.x.d0 b.x.d1 (fun j hj => by rw [BitVec.add_zero]; exact hbxP.1 j hj)
    · rw [baseOf_sp, addge_b23_stp106]; exact (hPre.wrBj 80 (by decide)).1
    · rw [baseOf_sp, addge_b23_stp106]; exact (hPre.wrBj 80 (by decide)).2
    · exact stackOK_sp hPre.spAl672
    · rw [baseOf_sp, addge_b23_stp107]; exact (hPre.wrBj 64 (by decide)).1
    · rw [baseOf_sp, addge_b23_stp107]; exact (hPre.wrBj 64 (by decide)).2
    · exact stackOK_sp hPre.spAl672
    · rw [baseOf_sp, addge_b23_stp108]; exact (hPre.wrBj 0 (by decide)).1
    · rw [baseOf_sp, addge_b23_stp108]; exact (hPre.wrBj 0 (by decide)).2
    · exact stackOK_sp hPre.spAl672
    · rw [baseOf_gpr _ _ 21#5 (by decide), show (b23_g_106 _ _ _ _ _ _ _ _ _ _ _ _ _)[(21#5).toNat] = bPtr from hr.1, addge_b23_ldp109]
      exact hReadB _ hm.1 16 (by omega) b.x.d2 b.x.d3 (fun j hj => hbxP.2 j hj)
    · rw [baseOf_sp, addge_b23_stp110]; exact (hPre.wrBj 16 (by decide)).1
    · rw [baseOf_sp, addge_b23_stp110]; exact (hPre.wrBj 16 (by decide)).2
    · exact stackOK_sp hPre.spAl672
    · rw [baseOf_gpr _ _ 21#5 (by decide), show (b23_g_110 _ _ _ _ _ _ _ _ _ _ _ _ _)[(21#5).toNat] = bPtr from hr.2.2.2.2.2.2.2.1, addge_b23_ldp111]
      exact hReadB _ hm.2.1 32 (by omega) b.y.d0 b.y.d1 (fun j hj => hbyP.1 j hj)
    · rw [baseOf_sp, addge_b23_stp112]; exact (hPre.wrBj 32 (by decide)).1
    · rw [baseOf_sp, addge_b23_stp112]; exact (hPre.wrBj 32 (by decide)).2
    · exact stackOK_sp hPre.spAl672
    · rw [baseOf_gpr _ _ 21#5 (by decide), show (b23_g_112 _ _ _ _ _ _ _ _ _ _ _ _ _)[(21#5).toNat] = bPtr from hr.2.2.2.2.2.2.2.2.2.2.1, addge_b23_ldp113]
      exact hReadB _ hm.2.2.1 48 (by omega) b.y.d2 b.y.d3 (fun j hj => by rw [← addge_r32_16]; exact hbyP.2 j hj)
    · rw [baseOf_sp, addge_b23_stp114]; exact (hPre.wrBj 48 (by decide)).1
    · rw [baseOf_sp, addge_b23_stp114]; exact (hPre.wrBj 48 (by decide)).2
    · exact stackOK_sp hPre.spAl672
  obtain ⟨n, t, r, hAt', hT⟩ := block23 E good det s₀ base g sp none V b.x.d0 b.x.d1 b.x.d2 b.x.d3 b.y.d0 b.y.d1 b.y.d2 b.y.d3 hCode hOk s hAt hS
  dsimp only [atSnap, block23_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q ∧ ¬ InRange (addGeSlot sp0 0) 96 q) s t := by
    intro q ⟨hu, hq⟩
    rw [el0ReadByte_of_atState hT hu, hm.2.2.2.1 q (by dsimp only [sp]; rwa [← addge_slot0_0])]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 8 → i ≠ 9 → i ≠ 10 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2 h8 h9 h10
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hi h0 h1 h2 h8 h9 h10
  have hSaveDisj : ∀ va, InRange (sp0 - 96#64) 96 va → ¬ InRange (addGeSlot sp0 0) 96 va := by
    intro va hva hbj
    have hFrLow : (sp0 - 672#64).toNat + 672 ≤ 2 ^ 55 := by rw [sp_sub_toNat hPre.spGe672]; have := hPre.spLow; omega
    obtain ⟨j, hj, rfl⟩ := hva
    have h576 : sp0 - 672#64 + BitVec.ofNat 64 576 = sp0 - 96#64 := by bv_omega
    exact range_sub_disj hFrLow (off1 := 0) (len1 := 96) (off2 := 576) (len2 := 96)
      (by omega) (by omega) (by omega) _ hbj ⟨j, hj, by rw [h576]⟩
  have hBjU : ∀ {off : Nat}, off + 16 ≤ 96 → ∀ j < 16, Untagged (sp + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off ho j hj; exact untagged_of_inRange hspLow ⟨off + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  refine ⟨n, t, r, hAt',
    ⟨hT.1, hT.2.2.1,
     (hUnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hSt.x19,
     (hUnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hSt.x20,
     (hUnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hSt.x21,
     (hUnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hSt.x29,
     addGeFrame_of_memAgree hSt.frame hAg (fun va hva => ⟨addge_save_untagged hPre.spGe672 hPre.spLow hva, hSaveDisj va hva⟩),
     (hUnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hSt.cs27⟩,
    ⟨feMemAt_of_pair16
      (fun j hj => by rw [addge_slot0_0, el0ReadByte_of_atState hT (untagged_of_inRange hspLow ⟨j, by omega, rfl⟩)]; exact hm.2.2.2.2.1 j hj)
      (fun j hj => by rw [addge_slot0_16, el0ReadByte_of_atState hT (hBjU (off := 16) (by omega) j hj)]; exact hm.2.2.2.2.2.1 j hj),
     feMemAt_of_pair16
      (fun j hj => by rw [addge_slot1_0, el0ReadByte_of_atState hT (hBjU (off := 32) (by omega) j hj)]; exact hm.2.2.2.2.2.2.1 j hj)
      (fun j hj => by rw [addge_slot1_16, el0ReadByte_of_atState hT (hBjU (off := 48) (by omega) j hj)]; exact hm.2.2.2.2.2.2.2.1 j hj),
     feMemAt_of_pair16
      (fun j hj => by rw [addge_slot2_0, el0ReadByte_of_atState hT (hBjU (off := 64) (by omega) j hj)]; exact hm.2.2.2.2.2.2.2.2.1 j hj)
      (fun j hj => by rw [addge_slot2_16, el0ReadByte_of_atState hT (hBjU (off := 80) (by omega) j hj)]; exact hm.2.2.2.2.2.2.2.2.2 j hj)⟩,
    ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide), hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, addge_sp_add192]
  · rw [gprAt_of_atState hT (by decide), hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, addge_sp_add0]
  · rw [gprAt_of_atState hT (by decide), hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  · exact (hUnt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx22


private theorem addge_b24_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr x22In : BitVec 64}
    (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 672 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s) (h22In : gprAt s 22 = x22In) :
    Contract E (pcAt base 116) (pcAt base 119) (fun s' => s' = s)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        gprAt t 0 = addGeSlot s₀.regs.SP_EL0 6 ∧ gprAt t 1 = aPtr ∧ gprAt t 2 = x22In ∧ (∀ i, (i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26) → gprAt t i = gprAt s i) ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg20 : g[20] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x20
  have hg22 : g[22] = x22In := by rw [← gprAt_eq_getElem (by decide)]; exact h22In
  obtain ⟨n, t, r, hAt', hT⟩ := block24 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block24_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := by
    intro q hu; rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have h0_val : (b24_g_117 base g sp none V)[0] = addGeSlot s₀.regs.SP_EL0 6 := by
    unfold b24_g_117
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 116) sp _ 0 192]
    dsimp only [sp]; rw [hSt.sp, addge_sp_add192]
  have h1_val : (b24_g_118 base g sp none V)[1] = aPtr := by
    unfold b24_g_118
    generalize hg_p : b24_g_117 base g sp none V = gp
    have hrn : gp[20] = aPtr := by
      rw [← hg_p]
      unfold b24_g_117; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg20
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val gp 20 1 (by decide)]; exact hrn
  have h2_val : (b24_g_119 base g sp none V)[2] = x22In := by
    unfold b24_g_119
    generalize hg_p : b24_g_118 base g sp none V = gp
    have hrn : gp[22] = x22In := by
      rw [← hg_p]
      unfold b24_g_118; rw [getElem_setIfInBounds_ne _ (by decide) (by change 1 ≠ 22; omega)]
      unfold b24_g_117; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact hg22
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val gp 22 2 (by decide)]; exact hrn
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 0 → i ≠ 1 → i ≠ 2 → gprAt t i = gprAt s i := by
    intro i hi h0 h1 h2
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b24_g_119; rw [getElem_setIfInBounds_ne _ hi (by change 2 ≠ i; omega)]
    unfold b24_g_118; rw [getElem_setIfInBounds_ne _ hi (by change 1 ≠ i; omega)]
    unfold b24_g_117; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    addGeState_step_reg hSt hGe hLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      (hUnt (by decide) (by decide) (by decide) (by decide))
      hAg, ?_, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]
    unfold b24_g_119; rw [getElem_setIfInBounds_ne _ (by decide) (by change 2 ≠ 0; omega)]
    unfold b24_g_118; rw [getElem_setIfInBounds_ne _ (by decide) (by change 1 ≠ 0; omega)]
    exact h0_val
  · rw [gprAt_of_atState hT (by decide)]
    unfold b24_g_119; rw [getElem_setIfInBounds_ne _ (by decide) (by change 2 ≠ 1; omega)]
    exact h1_val
  · rw [gprAt_of_atState hT (by decide)]
    exact h2_val
  · intro i hi
    have hlt : i < 31 := by omega
    exact hUnt hlt (by omega) (by omega) (by omega)


/-! ## Block 25 + `ret` Summary (`[120 .. 139)` + `ret`): Copy `gen` to `rPtr`, Restore, Return -/

private theorem addge_b25_ldp120 : LoadStore.LdpOffset.offset (⟨1, 32, 9, 31, 8⟩)  = 256#64 := by decide
private theorem addge_b25_ldp122 : LoadStore.LdpOffset.offset (⟨1, 34, 10, 31, 8⟩) = 272#64 := by decide
private theorem addge_b25_ldp124 : LoadStore.LdpOffset.offset (⟨1, 28, 8, 31, 9⟩)  = 224#64 := by decide
private theorem addge_b25_ldp126 : LoadStore.LdpOffset.offset (⟨1, 30, 8, 31, 10⟩) = 240#64 := by decide
private theorem addge_b25_ldp128 : LoadStore.LdpOffset.offset (⟨1, 24, 8, 31, 9⟩)  = 192#64 := by decide
private theorem addge_b25_ldp130 : LoadStore.LdpOffset.offset (⟨1, 26, 8, 31, 10⟩) = 208#64 := by decide
private theorem addge_b25_stp121 : LoadStore.StpOffset.offset (⟨1, 8, 9, 19, 8⟩)   = 64#64  := by decide
private theorem addge_b25_stp123 : LoadStore.StpOffset.offset (⟨1, 10, 10, 19, 8⟩) = 80#64  := by decide
private theorem addge_b25_stp125 : LoadStore.StpOffset.offset (⟨1, 4, 8, 19, 9⟩)   = 32#64  := by decide
private theorem addge_b25_stp127 : LoadStore.StpOffset.offset (⟨1, 6, 8, 19, 10⟩)  = 48#64  := by decide
private theorem addge_b25_stp129 : LoadStore.StpOffset.offset (⟨1, 0, 8, 19, 9⟩)   = 0#64   := by decide
private theorem addge_b25_stp131 : LoadStore.StpOffset.offset (⟨1, 2, 8, 19, 10⟩)  = 16#64  := by decide
private theorem addge_b25_ldp133 : LoadStore.LdpOffset.offset (⟨1, 10, 19, 31, 20⟩) = 80#64 := by decide
private theorem addge_b25_ldr134 : LoadStore.LdrImmU.offset   (⟨1, 2, 31, 28⟩)      = 16#64 := by decide
private theorem addge_b25_ldr134_db : IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 2, 31, 28⟩)) = 8 := by decide
private theorem addge_b25_ldp135 : LoadStore.LdpOffset.offset (⟨1, 8, 21, 31, 22⟩)  = 64#64 := by decide
private theorem addge_b25_ldp136 : LoadStore.LdpOffset.offset (⟨1, 6, 23, 31, 24⟩)  = 48#64 := by decide
private theorem addge_b25_ldp137 : LoadStore.LdpOffset.offset (⟨1, 4, 25, 31, 26⟩)  = 32#64 := by decide
private theorem addge_b25_ldp138 : LoadStore.LdpPost.offset   (⟨1, 12, 30, 31, 29⟩) = 96#64 := by decide

private theorem addge_b25_regs (base sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 : BitVec 64)
    (d134 : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 2, 31, 28⟩)) * 8))
    (lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 rPtr : BitVec 64)
    (hg19 : g[19] = rPtr) :
    let g121 := b25_g_121 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138
    let g123 := b25_g_123 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138
    let g125 := b25_g_125 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138
    let g127 := b25_g_127 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138
    let g129 := b25_g_129 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138
    let g131 := b25_g_131 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138
    let g139 := b25_g_139 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138
    g121[19] = rPtr ∧ g121[8] = lo120 ∧ g121[9] = hi120 ∧
    g123[19] = rPtr ∧ g123[8] = lo122 ∧ g123[10] = hi122 ∧
    g125[19] = rPtr ∧ g125[9] = lo124 ∧ g125[8] = hi124 ∧
    g127[19] = rPtr ∧ g127[10] = lo126 ∧ g127[8] = hi126 ∧
    g129[19] = rPtr ∧ g129[9] = lo128 ∧ g129[8] = hi128 ∧
    g131[19] = rPtr ∧ g131[10] = lo130 ∧ g131[8] = hi130 ∧
    g139[19] = hi133 ∧ g139[20] = lo133 ∧ g139[21] = hi135 ∧ g139[22] = lo135 ∧
    g139[23] = hi136 ∧ g139[24] = lo136 ∧ g139[25] = hi137 ∧ g139[26] = lo137 ∧
    g139[27] = g[27] ∧ g139[28] = d134.cast (by decide) ∧ g139[29] = lo138 ∧ g139[30] = hi138 := by
  have h121_19 : (b25_g_121 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138)[19] = rPtr := by
    unfold b25_g_121; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), hg19]
  have h123_19 : (b25_g_123 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138)[19] = rPtr := by
    unfold b25_g_123; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h121_19]
  have h125_19 : (b25_g_125 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138)[19] = rPtr := by
    unfold b25_g_125; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h123_19]
  have h127_19 : (b25_g_127 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138)[19] = rPtr := by
    unfold b25_g_127; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h125_19]
  have h129_19 : (b25_g_129 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138)[19] = rPtr := by
    unfold b25_g_129; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h127_19]
  have h131_19 : (b25_g_131 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138)[19] = rPtr := by
    unfold b25_g_131; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h129_19]
  refine ⟨h121_19, ?_, ?_, h123_19, ?_, ?_, h125_19, ?_, ?_, h127_19, ?_, ?_, h129_19, ?_, ?_, h131_19, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold b25_g_121; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b25_g_121; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b25_g_123; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b25_g_123; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b25_g_125; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b25_g_125; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b25_g_127; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b25_g_127; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b25_g_129; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b25_g_129; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b25_g_131; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b25_g_131; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b25_g_139; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_138; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_137; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_136; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_135; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_134; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b25_g_139; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_138; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_137; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_136; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_135; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_134; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b25_g_139; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_138; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_137; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_136; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b25_g_139; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_138; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_137; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_136; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b25_g_139; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_138; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_137; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b25_g_139; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_138; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_137; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b25_g_139; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_138; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b25_g_139; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_138; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b25_g_139; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_138; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_137; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_136; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_135; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_134; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_131; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_129; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_127; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_125; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_123; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_121; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
  · unfold b25_g_139; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_138; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_137; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_136; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b25_g_135; rw [getElem_setIfInBounds_eq _ (by decide)]
    exact loadVal_64_id (d134.cast (by decide))
  · unfold b25_g_139; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b25_g_139; rw [getElem_setIfInBounds_eq _ (by decide)]

private theorem addge_b25_mem (base sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 : BitVec 64)
    (d134 : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 2, 31, 28⟩)) * 8))
    (lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 rPtr : BitVec 64)
    (hg19 : g[19] = rPtr) (hrLow : rPtr.toNat + 96 ≤ 2 ^ 55) :
    (∀ q, ¬ InRange rPtr 96 q →
      b25_V_132 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 q = V q) ∧
    (∀ j < 16, b25_V_132 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 (rPtr + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo128 hi128).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b25_V_132 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 (rPtr + 16#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo130 hi130).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b25_V_132 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 (rPtr + 32#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo124 hi124).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b25_V_132 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 (rPtr + 48#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo126 hi126).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b25_V_132 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 (rPtr + 64#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo120 hi120).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b25_V_132 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 (rPtr + 80#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo122 hi122).extractLsb' (8 * j) 8)) := by
  have hr := addge_b25_regs base sp g fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 rPtr hg19
  generalize hg121 : b25_g_121 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 = g121
  generalize hg123 : b25_g_123 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 = g123
  generalize hg125 : b25_g_125 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 = g125
  generalize hg127 : b25_g_127 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 = g127
  generalize hg129 : b25_g_129 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 = g129
  generalize hg131 : b25_g_131 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 = g131
  rw [hg121, hg123, hg125, hg127, hg129, hg131] at hr
  have hb121 : baseOf g121 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.1
  have hb123 : baseOf g123 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.1
  have hb125 : baseOf g125 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.1
  have hb127 : baseOf g127 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.1
  have hb129 : baseOf g129 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb131 : baseOf g131 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsubR : ∀ {k : Nat}, k < 6 → ∀ q, InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 q → InRange rPtr 96 q :=
    fun {k} hk _ h => inRange_sub (off := 16 * k) (len := 16) (total := 96) (by omega) h
  have hDisjR : ∀ {k1 k2 : Nat}, k1 < 6 → k2 < 6 → k1 ≠ k2 →
      DisjointRange (rPtr + BitVec.ofNat 64 (16 * k1)) 16 (rPtr + BitVec.ofNat 64 (16 * k2)) 16 :=
    fun {k1 k2} h1 h2 hne => range_sub_disj hrLow (off1 := 16 * k1) (len1 := 16) (off2 := 16 * k2) (len2 := 16) (by omega) (by omega) (by omega)
  have h132 : ∀ q, b25_V_132 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 q =
      patch (patch (patch (patch (patch (patch V
        (rPtr + 64#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo120 hi120).extractLsb' (8 * j) 8))
        (rPtr + 80#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo122 hi122).extractLsb' (8 * j) 8))
        (rPtr + 32#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo124 hi124).extractLsb' (8 * j) 8))
        (rPtr + 48#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo126 hi126).extractLsb' (8 * j) 8))
        (rPtr + 0#64)  16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo128 hi128).extractLsb' (8 * j) 8))
        (rPtr + 16#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo130 hi130).extractLsb' (8 * j) 8) q := by
    intro q
    unfold b25_V_132 b25_V_130 b25_V_128 b25_V_126 b25_V_124 b25_V_122
    simp only [hg131, hg129, hg127, hg125, hg123, hg121, hb131, hb129, hb127, hb125, hb123, hb121,
               addge_b25_stp131, addge_b25_stp129, addge_b25_stp127, addge_b25_stp125, addge_b25_stp123, addge_b25_stp121,
               fun g => storeData_64_onGpr g 8#5 (by decide),
               fun g => storeData_64_onGpr g 9#5 (by decide),
               fun g => storeData_64_onGpr g 10#5 (by decide), stpLE_eq_pair16]
    have e121_8  : g121[(8#5).toNat]  = lo120 := hr.2.1
    have e121_9  : g121[(9#5).toNat]  = hi120 := hr.2.2.1
    have e123_8  : g123[(8#5).toNat]  = lo122 := hr.2.2.2.2.1
    have e123_10 : g123[(10#5).toNat] = hi122 := hr.2.2.2.2.2.1
    have e125_9  : g125[(9#5).toNat]  = lo124 := hr.2.2.2.2.2.2.2.1
    have e125_8  : g125[(8#5).toNat]  = hi124 := hr.2.2.2.2.2.2.2.2.1
    have e127_10 : g127[(10#5).toNat] = lo126 := hr.2.2.2.2.2.2.2.2.2.2.1
    have e127_8  : g127[(8#5).toNat]  = hi126 := hr.2.2.2.2.2.2.2.2.2.2.2.1
    have e129_9  : g129[(9#5).toNat]  = lo128 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e129_8  : g129[(8#5).toNat]  = hi128 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e131_10 : g131[(10#5).toNat] = lo130 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e131_8  : g131[(8#5).toNat]  = hi130 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [e121_8, e121_9, e123_8, e123_10, e125_9, e125_8, e127_10, e127_8, e129_9, e129_8, e131_10, e131_8]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq; rw [h132 q]
    rw [patch_outside (fun h => hq (hsubR (k := 1) (by omega) q h)),
        patch_outside (fun h => hq (hsubR (k := 0) (by omega) q h)),
        patch_outside (fun h => hq (hsubR (k := 3) (by omega) q h)),
        patch_outside (fun h => hq (hsubR (k := 2) (by omega) q h)),
        patch_outside (fun h => hq (hsubR (k := 5) (by omega) q h)),
        patch_outside (fun h => hq (hsubR (k := 4) (by omega) q h))]
  · intro j hj; rw [h132]
    have hq1 : ¬ InRange (rPtr + 16#64) 16 (rPtr + BitVec.ofNat 64 j) :=
      fun h => hDisjR (k1 := 1) (k2 := 0) (by omega) (by omega) (by omega) _ h ⟨j, hj, by rw [Nat.mul_zero, BitVec.add_zero]⟩
    rw [patch_outside hq1, BitVec.add_zero, patch_inside hj (by decide)]
  · intro j hj; rw [h132]; rw [patch_inside hj (by decide)]
  · intro j hj; rw [h132]
    have hq : ∀ {k}, k < 6 → k ≠ 2 → ¬ InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 (rPtr + 32#64 + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisjR hk (by omega) hne _ h ⟨j, hj, rfl⟩
    rw [patch_outside (hq (k := 1) (by omega) (by omega)), patch_outside (hq (k := 0) (by omega) (by omega)),
        patch_outside (hq (k := 3) (by omega) (by omega)), patch_inside hj (by decide)]
  · intro j hj; rw [h132]
    have hq : ∀ {k}, k < 6 → k ≠ 3 → ¬ InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 (rPtr + 48#64 + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisjR hk (by omega) hne _ h ⟨j, hj, rfl⟩
    rw [patch_outside (hq (k := 1) (by omega) (by omega)), patch_outside (hq (k := 0) (by omega) (by omega)),
        patch_inside hj (by decide)]
  · intro j hj; rw [h132]
    have hq : ∀ {k}, k < 6 → k ≠ 4 → ¬ InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 (rPtr + 64#64 + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisjR hk (by omega) hne _ h ⟨j, hj, rfl⟩
    rw [patch_outside (hq (k := 1) (by omega) (by omega)), patch_outside (hq (k := 0) (by omega) (by omega)),
        patch_outside (hq (k := 3) (by omega) (by omega)), patch_outside (hq (k := 2) (by omega) (by omega)),
        patch_outside (hq (k := 5) (by omega) (by omega)), patch_inside hj (by decide)]
  · intro j hj; rw [h132]
    have hq : ∀ {k}, k < 6 → k ≠ 5 → ¬ InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 (rPtr + 80#64 + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisjR hk (by omega) hne _ h ⟨j, hj, rfl⟩
    rw [patch_outside (hq (k := 1) (by omega) (by omega)), patch_outside (hq (k := 0) (by omega) (by omega)),
        patch_outside (hq (k := 3) (by omega) (by omega)), patch_outside (hq (k := 2) (by omega) (by omega)),
        patch_inside hj (by decide)]

private theorem addge_b25_out (base sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 : BitVec 64)
    (d134 : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 2, 31, 28⟩)) * 8))
    (lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 rPtr : BitVec 64)
    (hg19 : g[19] = rPtr) :
    (∀ q, ¬ InRange rPtr 96 q → b25_V_122 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 q = V q) ∧
    (∀ q, ¬ InRange rPtr 96 q → b25_V_124 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 q = V q) ∧
    (∀ q, ¬ InRange rPtr 96 q → b25_V_126 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 q = V q) ∧
    (∀ q, ¬ InRange rPtr 96 q → b25_V_128 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 q = V q) ∧
    (∀ q, ¬ InRange rPtr 96 q → b25_V_130 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 q = V q) := by
  have hr := addge_b25_regs base sp g fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 rPtr hg19
  have hsubR : ∀ {k : Nat}, k < 6 → ∀ q, InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 q → InRange rPtr 96 q :=
    fun {k} hk _ h => inRange_sub (off := 16 * k) (len := 16) (total := 96) (by omega) h
  have h122 : ∀ q, ¬ InRange rPtr 96 q → b25_V_122 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 q = V q := by
    intro q hq; unfold b25_V_122
    have e : (b25_g_121 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138)[(19#5).toNat] = rPtr := hr.1
    rw [baseOf_gpr _ _ 19#5 (by decide), e, addge_b25_stp121]; exact patch_outside (fun h => hq (hsubR (k := 4) (by omega) q h))
  have h124 : ∀ q, ¬ InRange rPtr 96 q → b25_V_124 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 q = V q := by
    intro q hq; unfold b25_V_124
    have e : (b25_g_123 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138)[(19#5).toNat] = rPtr := hr.2.2.2.1
    rw [baseOf_gpr _ _ 19#5 (by decide), e, addge_b25_stp123, patch_outside (fun h => hq (hsubR (k := 5) (by omega) q h))]; exact h122 q hq
  have h126 : ∀ q, ¬ InRange rPtr 96 q → b25_V_126 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 q = V q := by
    intro q hq; unfold b25_V_126
    have e : (b25_g_125 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138)[(19#5).toNat] = rPtr := hr.2.2.2.2.2.2.1
    rw [baseOf_gpr _ _ 19#5 (by decide), e, addge_b25_stp125, patch_outside (fun h => hq (hsubR (k := 2) (by omega) q h))]; exact h124 q hq
  have h128 : ∀ q, ¬ InRange rPtr 96 q → b25_V_128 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 q = V q := by
    intro q hq; unfold b25_V_128
    have e : (b25_g_127 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138)[(19#5).toNat] = rPtr := hr.2.2.2.2.2.2.2.2.2.1
    rw [baseOf_gpr _ _ 19#5 (by decide), e, addge_b25_stp127, patch_outside (fun h => hq (hsubR (k := 3) (by omega) q h))]; exact h126 q hq
  have h130 : ∀ q, ¬ InRange rPtr 96 q → b25_V_130 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138 q = V q := by
    intro q hq; unfold b25_V_130
    have e : (b25_g_129 base g sp fl V lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 lo130 hi130 lo133 hi133 d134 lo135 hi135 lo136 hi136 lo137 hi137 lo138 hi138)[(19#5).toNat] = rPtr := hr.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [baseOf_gpr _ _ 19#5 (by decide), e, addge_b25_stp129, patch_outside (fun h => hq (hsubR (k := 0) (by omega) q h))]; exact h128 q hq
  exact ⟨h122, h124, h126, h128, h130⟩

set_option maxHeartbeats 4000000 in
private theorem addge_b25_ret_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr retPC : BitVec 64} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (hRetCode : E.code (pcAt base 139) 0xd65f03c0#32)
    (s₀ s : State) (res : GejVal)
    (hPre : GejAddGePre E stacks pres dblStack cmovStack dblPre cmovPre rPtr aPtr bPtr s₀)
    (hg30 : gprAt s₀ 30 = retPC)
    (hSt : AddGeState s₀ rPtr aPtr bPtr s)
    (hRes : GejMemAt s (addGeSlot s₀.regs.SP_EL0 6) res) :
    Contract E (pcAt base 120) retPC (fun s' => s' = s)
      (fun t =>
        GejMemAt t rPtr res ∧
        CalleeSavedEq s₀ t ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InRange rPtr 96 q) s t) := by
  intro s' hAt heq; subst s'
  let g0 := s₀.regs.gpr; let sp0 := s₀.regs.SP_EL0
  let g := s.regs.gpr; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g (sp0 - 672#64) none V s := by rw [← hSt.sp]; exact atState_of_walk hSt.walk
  have hg19 : g[19] = rPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x19
  let d28 : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 2, 31, 28⟩)) * 8) :=
    g0[28].cast (by decide)
  have hr := addge_b25_regs base (sp0 - 672#64) g none V
    res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3
    g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30] rPtr hg19
  have hm := addge_b25_mem base (sp0 - 672#64) g none V
    res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3
    g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30] rPtr hg19 hPre.rLow
  have hout := addge_b25_out base (sp0 - 672#64) g none V
    res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3
    g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30] rPtr hg19
  have hb121 : baseOf (b25_g_121 base g (sp0 - 672#64) none V res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30]) (sp0 - 672#64) 19#5 = rPtr := by
    rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.1
  have hb123 : baseOf (b25_g_123 base g (sp0 - 672#64) none V res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30]) (sp0 - 672#64) 19#5 = rPtr := by
    rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.1
  have hb125 : baseOf (b25_g_125 base g (sp0 - 672#64) none V res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30]) (sp0 - 672#64) 19#5 = rPtr := by
    rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.1
  have hb127 : baseOf (b25_g_127 base g (sp0 - 672#64) none V res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30]) (sp0 - 672#64) 19#5 = rPtr := by
    rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.1
  have hb129 : baseOf (b25_g_129 base g (sp0 - 672#64) none V res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30]) (sp0 - 672#64) 19#5 = rPtr := by
    rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb131 : baseOf (b25_g_131 base g (sp0 - 672#64) none V res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30]) (sp0 - 672#64) 19#5 = rPtr := by
    rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsp133 : b25_sp_133 base g (sp0 - 672#64) none V res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30] = sp0 - 96#64 := by
    unfold b25_sp_133; rw [addImm_sp_val (pcAt base 132) (sp0 - 672#64) _ 31 576, addge_sp_add576]
  have hsp139 : b25_sp_139 base g (sp0 - 672#64) none V res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30] = sp0 := by
    unfold b25_sp_139; rw [hsp133, addge_b25_ldp138, addge_sp_restore]
  have hNotR_fr : ∀ {off len : Nat}, off + len ≤ 672 → ∀ j < len, ¬ InRange rPtr 96 (sp0 - 672#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off len ho j hj hrIn
    exact hPre.rDisjFrame _ hrIn ⟨off + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  have hsub672 : (sp0 - 672#64).toNat = sp0.toNat - 672 := sp_sub_toNat hPre.spGe672
  have hsub96  : (sp0 - 96#64).toNat = sp0.toNat - 96 := sp_sub_toNat (by dsimp only [sp0]; have := hPre.spGe672; omega)
  have hReadFr : ∀ (V' : Bytes), (∀ q, ¬ InRange rPtr 96 q → V' q = V q) →
      ∀ (off : Nat) (ho : off + 16 ≤ 672) (lo hi : BitVec 64),
      (∀ j < 16, el0ReadByte? s (sp0 - 672#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 lo hi).extractLsb' (8 * j) 8)) →
      ReadOK s₀ V' (sp0 - 672#64 + BitVec.ofNat 64 off) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo hi) := by
    intro V' hV' off ho lo hi hmem
    refine { low := by rw [BitVec.toNat_add, BitVec.toNat_ofNat, hsub672, Nat.mod_eq_of_lt (by dsimp only [sp0]; have := hPre.spGe672; have := hPre.spLow; omega)]; dsimp only [sp0]; have := hPre.spLow; omega
             normal := fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hPre.frameNormal (off + j) (by omega)
             bytes := fun j hj => by rw [hV' _ (hNotR_fr ho j hj)]; dsimp only [V]; rw [el0ReadByte_seeReset]; exact hmem j hj }
  have hReadSave : ∀ (off : Nat) (ho : off + 16 ≤ 96) (lo hi : BitVec 64),
      (∀ j < 16, el0ReadByte? s (sp0 - 96#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 lo hi).extractLsb' (8 * j) 8)) →
      ReadOK s₀ (b25_V_132 base g (sp0 - 672#64) none V res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30])
        (sp0 - 96#64 + BitVec.ofNat 64 off) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo hi) := by
    intro off ho lo hi hmem
    refine { low := by rw [BitVec.toNat_add, BitVec.toNat_ofNat, hsub96, Nat.mod_eq_of_lt (by dsimp only [sp0]; have := hPre.spGe672; have := hPre.spLow; omega)]; dsimp only [sp0]; have := hPre.spLow; omega
             normal := fun j hj => by rw [← addge_s672_p576, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hPre.frameNormal (576 + off + j) (by omega)
             bytes := fun j hj => by
               have hnr : ¬ InRange rPtr 96 (sp0 - 96#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
                 rw [← addge_s672_p576]; exact hNotR_fr (off := 576 + off) (len := 16) (by omega) j hj
               rw [hm.1 _ hnr]; dsimp only [V]; rw [el0ReadByte_seeReset]; exact hmem j hj }
  have hrxP := pair16_of_feMemAt hRes.1
  have hryP := pair16_of_feMemAt hRes.2.1
  have hrzP := pair16_of_feMemAt hRes.2.2
  have hOk25 : Block25Ok E s₀ base g (sp0 - 672#64) none V
      res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3
      g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [baseOf_sp, addge_b25_ldp120]
      exact hReadFr V (fun _ _ => rfl) 256 (by omega) res.z.d0 res.z.d1 (fun j hj => by rw [← addge_slot8_0]; exact hrzP.1 j hj)
    · exact stackOK_sp hPre.spAl672
    · rw [hb121, addge_b25_stp121]; exact (hPre.rWr 64 (by decide)).1
    · rw [hb121, addge_b25_stp121]; exact (hPre.rWr 64 (by decide)).2
    · rw [baseOf_sp, addge_b25_ldp122]
      exact hReadFr _ hout.1 272 (by omega) res.z.d2 res.z.d3 (fun j hj => by rw [← addge_slot8_16]; exact hrzP.2 j hj)
    · exact stackOK_sp hPre.spAl672
    · rw [hb123, addge_b25_stp123]; exact (hPre.rWr 80 (by decide)).1
    · rw [hb123, addge_b25_stp123]; exact (hPre.rWr 80 (by decide)).2
    · rw [baseOf_sp, addge_b25_ldp124]
      exact hReadFr _ hout.2.1 224 (by omega) res.y.d0 res.y.d1 (fun j hj => by rw [← addge_slot7_0]; exact hryP.1 j hj)
    · exact stackOK_sp hPre.spAl672
    · rw [hb125, addge_b25_stp125]; exact (hPre.rWr 32 (by decide)).1
    · rw [hb125, addge_b25_stp125]; exact (hPre.rWr 32 (by decide)).2
    · rw [baseOf_sp, addge_b25_ldp126]
      exact hReadFr _ hout.2.2.1 240 (by omega) res.y.d2 res.y.d3 (fun j hj => by rw [← addge_slot7_16]; exact hryP.2 j hj)
    · exact stackOK_sp hPre.spAl672
    · rw [hb127, addge_b25_stp127]; exact (hPre.rWr 48 (by decide)).1
    · rw [hb127, addge_b25_stp127]; exact (hPre.rWr 48 (by decide)).2
    · rw [baseOf_sp, addge_b25_ldp128]
      exact hReadFr _ hout.2.2.2.1 192 (by omega) res.x.d0 res.x.d1 (fun j hj => by rw [← addge_slot6_0]; exact hrxP.1 j hj)
    · exact stackOK_sp hPre.spAl672
    · rw [hb129, addge_b25_stp129]; exact (hPre.rWr 0 (by decide)).1
    · rw [hb129, addge_b25_stp129]; exact (hPre.rWr 0 (by decide)).2
    · rw [baseOf_sp, addge_b25_ldp130]
      exact hReadFr _ hout.2.2.2.2 208 (by omega) res.x.d2 res.x.d3 (fun j hj => by rw [← addge_slot6_16]; exact hrxP.2 j hj)
    · exact stackOK_sp hPre.spAl672
    · rw [hb131, addge_b25_stp131]; exact (hPre.rWr 16 (by decide)).1
    · rw [hb131, addge_b25_stp131]; exact (hPre.rWr 16 (by decide)).2
    · rw [baseOf_sp, hsp133, addge_b25_ldp133]
      exact hReadSave 80 (by omega) g0[20] g0[19] (fun j hj => by rw [addge_sp_m96_p80, ← gprAt_eq_getElem (by decide), ← gprAt_eq_getElem (by decide)]; exact hSt.frame.2.2.2.2.2 j hj)
    · rw [hsp133]; exact stackOK_sp hPre.spAl96
    · rw [baseOf_sp, hsp133, addge_b25_ldr134]
      refine { low := by rw [addge_b25_ldr134_db, BitVec.toNat_add, BitVec.toNat_ofNat, hsub96, Nat.mod_eq_of_lt (by dsimp only [sp0]; have := hPre.spGe672; have := hPre.spLow; omega)]; dsimp only [sp0]; have := hPre.spLow; omega
               normal := fun j hj => by rw [addge_b25_ldr134_db] at hj; rw [← addge_s672_p576, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hPre.frameNormal (576 + 16 + j) (by omega)
               bytes := fun j hj => by
                 rw [addge_b25_ldr134_db] at hj
                 have hnr : ¬ InRange rPtr 96 (sp0 - 96#64 + 16#64 + BitVec.ofNat 64 j) := by
                   rw [← addge_s672_p576]; exact hNotR_fr (off := 576 + 16) (len := 8) (by omega) j hj
                 rw [hm.1 _ hnr]; dsimp only [V]; rw [el0ReadByte_seeReset, addge_sp_m96_p16]
                 have hd28 : d28.extractLsb' (8 * j) 8 = (gprAt s₀ 28).extractLsb' (8 * j) 8 := by rw [gprAt_eq_getElem (by decide)]; rfl
                 rw [hd28]; exact hSt.frame.2.1 j hj }
    · rw [baseOf_sp, hsp133, addge_b25_ldr134, addge_b25_ldr134_db, addge_sp_m96_p16]; exact hPre.wrSave1.2
    · rw [hsp133]; exact stackOK_sp hPre.spAl96
    · rw [baseOf_sp, hsp133, addge_b25_ldp135]
      exact hReadSave 64 (by omega) g0[22] g0[21] (fun j hj => by rw [addge_sp_m96_p64, ← gprAt_eq_getElem (by decide), ← gprAt_eq_getElem (by decide)]; exact hSt.frame.2.2.2.2.1 j hj)
    · rw [hsp133]; exact stackOK_sp hPre.spAl96
    · rw [baseOf_sp, hsp133, addge_b25_ldp136]
      exact hReadSave 48 (by omega) g0[24] g0[23] (fun j hj => by rw [addge_sp_m96_p48, ← gprAt_eq_getElem (by decide), ← gprAt_eq_getElem (by decide)]; exact hSt.frame.2.2.2.1 j hj)
    · rw [hsp133]; exact stackOK_sp hPre.spAl96
    · rw [baseOf_sp, hsp133, addge_b25_ldp137]
      exact hReadSave 32 (by omega) g0[26] g0[25] (fun j hj => by rw [addge_sp_m96_p32, ← gprAt_eq_getElem (by decide), ← gprAt_eq_getElem (by decide)]; exact hSt.frame.2.2.1 j hj)
    · rw [hsp133]; exact stackOK_sp hPre.spAl96
    · rw [hsp133]; exact hPre.spAl96
    · rw [hsp133]
      have h0 := hReadSave 0 (by omega) g0[29] g0[30] (fun j hj => by rw [BitVec.add_zero, ← gprAt_eq_getElem (by decide), ← gprAt_eq_getElem (by decide)]; exact hSt.frame.1 j hj)
      rwa [BitVec.add_zero] at h0
  obtain ⟨nb, sb, rb, hAtB, hStB⟩ := block25 E good det s₀ base g (sp0 - 672#64) none V
    res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3
    g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30] hCode hOk25 s hAt hS
  dsimp only [atSnap, block25_out] at hStB
  have hRet30 : (b25_g_139 base g (sp0 - 672#64) none V res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30])[30] = retPC := by
    have h1 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact h1.trans (by rw [← gprAt_eq_getElem (by decide)]; exact hg30)
  obtain ⟨retW, hRetW⟩ : ∃ retW, E.code retPC retW := by rw [← hg30]; exact hPre.retMapped
  have sRet := stepRetSnap good det hRetCode hRetW hRet30
    (s₀ := s₀) (g := b25_g_139 base g (sp0 - 672#64) none V res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30])
    (sp := b25_sp_139 base g (sp0 - 672#64) none V res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30])
    (fl := none)
    (V := b25_V_132 base g (sp0 - 672#64) none V res.z.d0 res.z.d1 res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] d28 g0[22] g0[21] g0[24] g0[23] g0[26] g0[25] g0[29] g0[30])
  obtain ⟨nr, t, rr, hAtRet, hStRet⟩ := sRet sb hAtB hStB
  have hRU : ∀ {off : Nat}, off + 16 ≤ 96 → ∀ j < 16, Untagged (rPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off ho j hj; exact untagged_of_inRange hPre.rLow ⟨off + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  refine ⟨nb + nr, t, rb.append rr, hAtRet,
    ⟨feMemAt_of_pair16
      (fun j hj => by rw [el0ReadByte_of_atState hStRet (untagged_of_inRange hPre.rLow ⟨j, by omega, rfl⟩)]; exact hm.2.1 j hj)
      (fun j hj => by rw [el0ReadByte_of_atState hStRet (hRU (off := 16) (by omega) j hj)]; exact hm.2.2.1 j hj),
     feMemAt_of_pair16
      (fun j hj => by rw [el0ReadByte_of_atState hStRet (hRU (off := 32) (by omega) j hj)]; exact hm.2.2.2.1 j hj)
      (fun j hj => by rw [addge_r32_16, el0ReadByte_of_atState hStRet (hRU (off := 48) (by omega) j hj)]; exact hm.2.2.2.2.1 j hj),
     feMemAt_of_pair16
      (fun j hj => by rw [el0ReadByte_of_atState hStRet (hRU (off := 64) (by omega) j hj)]; exact hm.2.2.2.2.2.1 j hj)
      (fun j hj => by rw [addge_r64_16, el0ReadByte_of_atState hStRet (hRU (off := 80) (by omega) j hj)]; exact hm.2.2.2.2.2.2 j hj)⟩,
    ⟨?_, ?_⟩, ?_⟩
  · intro i hlo hhi
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hStRet hi, gprAt_eq_getElem hi]
    by_cases h19 : i = 19; · subst h19; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h20 : i = 20; · subst h20; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h21 : i = 21; · subst h21; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h22 : i = 22; · subst h22; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h23 : i = 23; · subst h23; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h24 : i = 24; · subst h24; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h25 : i = 25; · subst h25; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h26 : i = 26; · subst h26; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h27 : i = 27; · subst h27; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [← gprAt_eq_getElem (by decide), ← gprAt_eq_getElem (by decide)]; exact hSt.cs27)
    by_cases h28 : i = 28; · subst h28; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h29 : i = 29; · subst h29; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h30 : i = 30 := by clear hsub672 hsub96; omega
    subst h30; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · exact hStRet.2.2.1.trans hsp139
  · intro q ⟨hu, hq⟩; rw [el0ReadByte_of_atState hStRet hu, hm.1 q hq]; dsimp only [V]; rw [el0ReadByte_seeReset]


/-! ## Six Opaque Compositional Phases (`0 → 120`) -/

/-! ### Phase 1 (`0 → 26`): Prologue + `z1z1, u2, s2_0, s2` -/

private theorem addge_phase1 {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr gejDoublePC gejCmovPC : BitVec 64}
    {addrs : FeAddrs} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : GejAddGeSites E base addrs gejDoublePC gejCmovPC)
    (hFe : FeCallees E addrs stacks pres)
    (s₀ : State) (a : GejVal) (b : GeVal)
    (hPre : GejAddGePre E stacks pres dblStack cmovStack dblPre cmovPre rPtr aPtr bPtr s₀)
    (hg0 : gprAt s₀ 0 = rPtr) (hg1 : gprAt s₀ 1 = aPtr) (hg2 : gprAt s₀ 2 = bPtr)
    (hGejA : GejMemAt s₀ aPtr a) (hGeB : GeMemAt s₀ bPtr b) :
    Contract E (pcAt base 0) (pcAt base 26) (fun s => s = s₀)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        GejMemAt t aPtr a ∧ GeMemAt t bPtr b ∧
        (∃ z1z1 u2 s2_0 s2 : Limbs4,
          z1z1.val % secpP = (a.z.val * a.z.val) % secpP ∧
          FeMemAt t (addGeSlot s₀.regs.SP_EL0 16) u2 ∧ FeCanonical u2 ∧ u2.val % secpP = (b.x.val * z1z1.val) % secpP ∧
          s2_0.val % secpP = (b.y.val * a.z.val) % secpP ∧
          FeMemAt t (addGeSlot s₀.regs.SP_EL0 15) s2 ∧ FeCanonical s2 ∧ s2.val % secpP = (s2_0.val * z1z1.val) % secpP) ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + gejAddGeCalleeStack stacks dblStack cmovStack) q) s₀ t) := by
  intro s hAt heq; subst s
  let maxD := gejAddGeCalleeStack stacks dblStack cmovStack
  have hSqrLe : stacks.sqr ≤ maxD := Nat.le_max_left _ _
  have hMulLe : stacks.mul ≤ maxD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hANotS : ∀ q, InRange aPtr 96 q → ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q :=
    fun _ hq => addge_ptr_notStack hPre hPre.aDisjFrame hPre.aDisjScratch hPre.aLow hq
  have hBNotS : ∀ q, InRange bPtr 72 q → ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q :=
    fun _ hq => addge_ptr_notStack hPre hPre.bDisjFrame hPre.bDisjScratch hPre.bLow hq
  -- Block 0 + Call 0: fe_sqr(z1z1 [17], a.z)
  obtain ⟨n0, s0', r0, hAt0', hSt0', hx0_0, hx1_0, hAg0⟩ :=
    addge_b0_summary good det hCode s₀ hPre hg0 hg1 hg2 s₀ hAt rfl
  have hA0' := addge_gejMemAt_of_memAgree hGejA hAg0 (fun q hq => ⟨untagged_of_inRange hPre.aLow hq, fun h96 => hPre.aDisjFrame q hq (by obtain ⟨j, hj, rfl⟩ := h96; exact ⟨576 + j, by omega, (addge_s672_p576 _ j).symm⟩)⟩)
  have hB0' := addge_geMemAt_of_memAgree hGeB hAg0 (fun q hq => ⟨untagged_of_inRange hPre.bLow hq, fun h96 => hPre.bDisjFrame q hq (by obtain ⟨j, hj, rfl⟩ := h96; exact ⟨576 + j, by omega, (addge_s672_p576 _ j).symm⟩)⟩)
  obtain ⟨nc0, s1, rc0, hAt1, hW1, ⟨z1z1, hZ11_1, _, hmZ11⟩, hSp1, hCS1, hAg1⟩ :=
    call_fe_sqr good det sites.bl13 hFe.sqr s₀ s0' (addGeSlot s₀.regs.SP_EL0 17) (aPtr + 64#64) a.z
      (AddGeFrameP s₀.regs.SP_EL0 maxD 17) hSt0'.walk
      (addge_ptr_part_low hPre.aLow (by omega))
      (fun _ h => addge_frameP_notDst (by omega) h hPre.stackSplit) (fun _ h => by rw [hSt0'.sp]; exact addge_frameP_notScr hPre hSqrLe h)
      (fun sp hW hLR hsp => (hPre.fePre sp hW hLR (hsp.trans hSt0'.sp)).1 17 (by omega) _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      hx0_0 hx1_0 hA0'.2.2 s0' hAt0' rfl
  rw [addge_pcAt_step] at hAt1
  have hSt1 := addGeState_step_call hSt0' hPre.spGe672 hPre.spLow hW1 hSp1 hCS1 hAg1 (addge_frameP_save hPre.spGe672 hPre.spLow (by omega))
  have hA1 := addge_gejMemAt_of_memAgree hA0' hAg1 (addge_frameP_ptr hPre.aLow hANotS)
  have hB1 := addge_geMemAt_of_memAgree hB0' hAg1 (addge_frameP_ptr hPre.bLow hBNotS)
  have hE1 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s₀ s1 :=
    fun q hq => (hAg1 q (addge_frameP_ext q hq)).trans (hAg0 q ⟨hq.1, fun h96 => hq.2 (hPre.stackSplit q (by obtain ⟨j, hj, rfl⟩ := h96; exact ⟨576 + j, by omega, (addge_s672_p576 _ j).symm⟩))⟩)
  -- Block 1 + Call 1: fe_mul(u2 [16], b.x, z1z1 [17])
  obtain ⟨nb1, s1', rb1, hAt1', hSt1', hx0_1, hx1_1, hx2_1, _, hAgb1⟩ :=
    addge_b1_summary good det hCode s₀ s1 hPre.spGe672 hPre.spLow hSt1 s1 hAt1 rfl
  have hA1' := addge_gejMemAt_of_memAgree hA1 hAgb1 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB1' := addge_geMemAt_of_memAgree hB1 hAgb1 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hZ11_1' := feMemAt_of_memAgree_all hZ11_1 hAgb1 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc1, s2, rc1, hAt2, hW2, ⟨u2, hU2_2, hCU2, hmU2⟩, hSp2, hCS2, hAg2⟩ :=
    call_fe_mul good det sites.bl17 hFe.mul s₀ s1' (addGeSlot s₀.regs.SP_EL0 16) bPtr (addGeSlot s₀.regs.SP_EL0 17) b.x z1z1
      (AddGeFrameP s₀.regs.SP_EL0 maxD 16) hSt1'.walk
      (by simpa using addge_ptr_part_low hPre.bLow (off := 0) (by omega)) (addge_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addge_frameP_notDst (by omega) h hPre.stackSplit) (fun _ h => by rw [hSt1'.sp]; exact addge_frameP_notScr hPre hMulLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt1'.sp)).2.1 16 (by omega) _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (Or.inl ⟨_, by omega, rfl⟩)).1)
      hx0_1 hx1_1 hx2_1 hB1'.1 hZ11_1' s1' hAt1' rfl
  rw [addge_pcAt_step] at hAt2
  have hSt2 := addGeState_step_call hSt1' hPre.spGe672 hPre.spLow hW2 hSp2 hCS2 hAg2 (addge_frameP_save hPre.spGe672 hPre.spLow (by omega))
  have hA2 := addge_gejMemAt_of_memAgree hA1' hAg2 (addge_frameP_ptr hPre.aLow hANotS)
  have hB2 := addge_geMemAt_of_memAgree hB1' hAg2 (addge_frameP_ptr hPre.bLow hBNotS)
  have hZ11_2 := feMemAt_of_memAgree_all hZ11_1' hAg2 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE2 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s₀ s2 :=
    fun q hq => (hAg2 q (addge_frameP_ext q hq)).trans ((hAgb1 q hq.1).trans (hE1 q hq))
  -- Block 2 + Call 2: fe_mul(s2_0 [15], b.y, a.z)
  obtain ⟨nb2, s2', rb2, hAt2', hSt2', hx0_2, hx1_2, hx2_2, _, hAgb2⟩ :=
    addge_b2_summary good det hCode s₀ s2 hPre.spGe672 hPre.spLow hSt2 s2 hAt2 rfl
  have hA2' := addge_gejMemAt_of_memAgree hA2 hAgb2 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB2' := addge_geMemAt_of_memAgree hB2 hAgb2 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hZ11_2' := feMemAt_of_memAgree_all hZ11_2 hAgb2 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hU2_2' := feMemAt_of_memAgree_all hU2_2 hAgb2 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc2, s3, rc2, hAt3, hW3, ⟨s2_0, hS20_3, _, hmS20⟩, hSp3, hCS3, hAg3⟩ :=
    call_fe_mul good det sites.bl21 hFe.mul s₀ s2' (addGeSlot s₀.regs.SP_EL0 15) (bPtr + 32#64) (aPtr + 64#64) b.y a.z
      (AddGeFrameP s₀.regs.SP_EL0 maxD 15) hSt2'.walk
      (addge_ptr_part_low hPre.bLow (by omega)) (addge_ptr_part_low hPre.aLow (by omega))
      (fun _ h => addge_frameP_notDst (by omega) h hPre.stackSplit) (fun _ h => by rw [hSt2'.sp]; exact addge_frameP_notScr hPre hMulLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt2'.sp)).2.1 15 (by omega) _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).1)
      hx0_2 hx1_2 hx2_2 hB2'.2.1 hA2'.2.2 s2' hAt2' rfl
  rw [addge_pcAt_step] at hAt3
  have hSt3 := addGeState_step_call hSt2' hPre.spGe672 hPre.spLow hW3 hSp3 hCS3 hAg3 (addge_frameP_save hPre.spGe672 hPre.spLow (by omega))
  have hA3 := addge_gejMemAt_of_memAgree hA2' hAg3 (addge_frameP_ptr hPre.aLow hANotS)
  have hB3 := addge_geMemAt_of_memAgree hB2' hAg3 (addge_frameP_ptr hPre.bLow hBNotS)
  have hZ11_3 := feMemAt_of_memAgree_all hZ11_2' hAg3 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hU2_3 := feMemAt_of_memAgree_all hU2_2' hAg3 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE3 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s₀ s3 :=
    fun q hq => (hAg3 q (addge_frameP_ext q hq)).trans ((hAgb2 q hq.1).trans (hE2 q hq))
  -- Block 3 + Call 3: fe_mul(s2 [15], s2_0 [15], z1z1 [17])
  obtain ⟨nb3, s3', rb3, hAt3', hSt3', hx0_3, hx1_3, hx2_3, _, hAgb3⟩ :=
    addge_b3_summary good det hCode s₀ s3 hPre.spGe672 hPre.spLow hSt3 s3 hAt3 rfl
  have hA3' := addge_gejMemAt_of_memAgree hA3 hAgb3 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB3' := addge_geMemAt_of_memAgree hB3 hAgb3 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hZ11_3' := feMemAt_of_memAgree_all hZ11_3 hAgb3 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hU2_3' := feMemAt_of_memAgree_all hU2_3 hAgb3 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hS20_3' := feMemAt_of_memAgree_all hS20_3 hAgb3 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc3, s4, rc3, hAt4, hW4, ⟨s2, hS2_4, hCS2', hmS2⟩, hSp4, hCS4, hAg4⟩ :=
    call_fe_mul good det sites.bl25 hFe.mul s₀ s3' (addGeSlot s₀.regs.SP_EL0 15) (addGeSlot s₀.regs.SP_EL0 15) (addGeSlot s₀.regs.SP_EL0 17) s2_0 z1z1
      (AddGeFrameP s₀.regs.SP_EL0 maxD 15) hSt3'.walk
      (addge_slot_low hPre.spGe672 hPre.spLow (by omega)) (addge_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addge_frameP_notDst (by omega) h hPre.stackSplit) (fun _ h => by rw [hSt3'.sp]; exact addge_frameP_notScr hPre hMulLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt3'.sp)).2.1 15 (by omega) _ _ (Or.inl ⟨_, by omega, rfl⟩) (Or.inl ⟨_, by omega, rfl⟩)).1)
      hx0_3 hx1_3 hx2_3 hS20_3' hZ11_3' s3' hAt3' rfl
  rw [addge_pcAt_step] at hAt4
  have hSt4 := addGeState_step_call hSt3' hPre.spGe672 hPre.spLow hW4 hSp4 hCS4 hAg4 (addge_frameP_save hPre.spGe672 hPre.spLow (by omega))
  have hA4 := addge_gejMemAt_of_memAgree hA3' hAg4 (addge_frameP_ptr hPre.aLow hANotS)
  have hB4 := addge_geMemAt_of_memAgree hB3' hAg4 (addge_frameP_ptr hPre.bLow hBNotS)
  have hU2_4 := feMemAt_of_memAgree_all hU2_3' hAg4 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE4 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s₀ s4 :=
    fun q hq => (hAg4 q (addge_frameP_ext q hq)).trans ((hAgb3 q hq.1).trans (hE3 q hq))
  exact ⟨n0 + nc0 + nb1 + nc1 + nb2 + nc2 + nb3 + nc3, s4,
    (((((((r0.append rc0).append rb1).append rc1).append rb2).append rc2).append rb3).append rc3),
    hAt4, hSt4, hA4, hB4, ⟨z1z1, u2, s2_0, s2, hmZ11, hU2_4, hCU2, hmU2, hmS20, hS2_4, hCS2', hmS2⟩, hE4⟩

/-! ### Phase 2 (`26 → 44`): `h, rr`, `a_inf`, `b_inf`, `h_zero`, `r_zero` -/

private theorem addge_phase2 {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr gejDoublePC gejCmovPC : BitVec 64}
    {addrs : FeAddrs} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : GejAddGeSites E base addrs gejDoublePC gejCmovPC)
    (hFe : FeCallees E addrs stacks pres)
    (s₀ s4 : State) (a : GejVal) (b : GeVal) (hCA : GejCanonical a) (u2 s2 : Limbs4) (hCU2 : FeCanonical u2) (hCS2 : FeCanonical s2)
    (hPre : GejAddGePre E stacks pres dblStack cmovStack dblPre cmovPre rPtr aPtr bPtr s₀)
    (hSt4 : AddGeState s₀ rPtr aPtr bPtr s4)
    (hA4 : GejMemAt s4 aPtr a) (hB4 : GeMemAt s4 bPtr b)
    (hU2_4 : FeMemAt s4 (addGeSlot s₀.regs.SP_EL0 16) u2)
    (hS2_4 : FeMemAt s4 (addGeSlot s₀.regs.SP_EL0 15) s2) :
    Contract E (pcAt base 26) (pcAt base 44) (fun s => s = s4)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        GejMemAt t aPtr a ∧ GeMemAt t bPtr b ∧
        (∃ h rr : Limbs4,
          FeMemAt t (addGeSlot s₀.regs.SP_EL0 14) h ∧ (h.val + a.x.val) % secpP = u2.val % secpP ∧
          FeMemAt t (addGeSlot s₀.regs.SP_EL0 13) rr ∧ (rr.val + a.y.val) % secpP = s2.val % secpP ∧
          gprAt t 22 = b.inf &&& 1#64 ∧
          gprAt t 23 = (if a.z.val % secpP == 0 then 1#64 else 0#64) ∧
          gprAt t 24 = (if h.val % secpP == 0 then 1#64 else 0#64) ∧
          gprAt t 0  = (if rr.val % secpP == 0 then 1#64 else 0#64)) ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + gejAddGeCalleeStack stacks dblStack cmovStack) q) s4 t) := by
  intro s hAt heq; subst s
  let maxD := gejAddGeCalleeStack stacks dblStack cmovStack
  have hSubLe : stacks.sub ≤ maxD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hIzLe  : stacks.isZero ≤ maxD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have hANotS : ∀ q, InRange aPtr 96 q → ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q :=
    fun _ hq => addge_ptr_notStack hPre hPre.aDisjFrame hPre.aDisjScratch hPre.aLow hq
  have hBNotS : ∀ q, InRange bPtr 72 q → ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q :=
    fun _ hq => addge_ptr_notStack hPre hPre.bDisjFrame hPre.bDisjScratch hPre.bLow hq
  -- Block 4 + Call 4: fe_sub(h [14], u2 [16], a.x)
  obtain ⟨nb4, s4', rb4, hAt4', hSt4', hx0_4, hx1_4, hx2_4, _, hAgb4⟩ :=
    addge_b4_summary good det hCode s₀ s4 hPre.spGe672 hPre.spLow hSt4 s4 hAt rfl
  have hA4' := addge_gejMemAt_of_memAgree hA4 hAgb4 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB4' := addge_geMemAt_of_memAgree hB4 hAgb4 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hU2_4' := feMemAt_of_memAgree_all hU2_4 hAgb4 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hS2_4' := feMemAt_of_memAgree_all hS2_4 hAgb4 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc4, s5, rc4, hAt5, hW5, ⟨h, hH_5, _, hmH⟩, hSp5, hCS5, hAg5⟩ :=
    call_fe_sub good det sites.bl29 hFe.sub s₀ s4' (addGeSlot s₀.regs.SP_EL0 14) (addGeSlot s₀.regs.SP_EL0 16) aPtr u2 a.x
      (AddGeFrameP s₀.regs.SP_EL0 maxD 14) hSt4'.walk
      (addge_slot_low hPre.spGe672 hPre.spLow (by omega)) (by simpa using addge_ptr_part_low hPre.aLow (off := 0) (by omega))
      (fun _ h => addge_frameP_notDst (by omega) h hPre.stackSplit) (fun _ h => by rw [hSt4'.sp]; exact addge_frameP_notScr hPre hSubLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt4'.sp)).2.1 14 (by omega) _ _ (Or.inl ⟨_, by omega, rfl⟩) (Or.inr (Or.inl rfl))).2)
      hx0_4 hx1_4 hx2_4 hU2_4' hA4'.1 hCU2 hCA.1 s4' hAt4' rfl
  rw [addge_pcAt_step] at hAt5
  have hSt5 := addGeState_step_call hSt4' hPre.spGe672 hPre.spLow hW5 hSp5 hCS5 hAg5 (addge_frameP_save hPre.spGe672 hPre.spLow (by omega))
  have hA5 := addge_gejMemAt_of_memAgree hA4' hAg5 (addge_frameP_ptr hPre.aLow hANotS)
  have hB5 := addge_geMemAt_of_memAgree hB4' hAg5 (addge_frameP_ptr hPre.bLow hBNotS)
  have hS2_5 := feMemAt_of_memAgree_all hS2_4' hAg5 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE5 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s4 s5 :=
    fun q hq => (hAg5 q (addge_frameP_ext q hq)).trans (hAgb4 q hq.1)
  -- Block 5 + Call 5: fe_sub(rr [13], s2 [15], a.y)
  obtain ⟨nb5, s5', rb5, hAt5', hSt5', hx0_5, hx1_5, hx2_5, _, hAgb5⟩ :=
    addge_b5_summary good det hCode s₀ s5 hPre.spGe672 hPre.spLow hSt5 s5 hAt5 rfl
  have hA5' := addge_gejMemAt_of_memAgree hA5 hAgb5 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB5' := addge_geMemAt_of_memAgree hB5 hAgb5 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hH_5' := feMemAt_of_memAgree_all hH_5 hAgb5 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hS2_5' := feMemAt_of_memAgree_all hS2_5 hAgb5 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc5, s6, rc5, hAt6, hW6, ⟨rr, hRR_6, _, hmRR⟩, hSp6, hCS6, hAg6⟩ :=
    call_fe_sub good det sites.bl33 hFe.sub s₀ s5' (addGeSlot s₀.regs.SP_EL0 13) (addGeSlot s₀.regs.SP_EL0 15) (aPtr + 32#64) s2 a.y
      (AddGeFrameP s₀.regs.SP_EL0 maxD 13) hSt5'.walk
      (addge_slot_low hPre.spGe672 hPre.spLow (by omega)) (addge_ptr_part_low hPre.aLow (by omega))
      (fun _ h => addge_frameP_notDst (by omega) h hPre.stackSplit) (fun _ h => by rw [hSt5'.sp]; exact addge_frameP_notScr hPre hSubLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt5'.sp)).2.1 13 (by omega) _ _ (Or.inl ⟨_, by omega, rfl⟩) (Or.inr (Or.inr (Or.inl rfl)))).2)
      hx0_5 hx1_5 hx2_5 hS2_5' hA5'.2.1 hCS2 hCA.2.1 s5' hAt5' rfl
  rw [addge_pcAt_step] at hAt6
  have hSt6 := addGeState_step_call hSt5' hPre.spGe672 hPre.spLow hW6 hSp6 hCS6 hAg6 (addge_frameP_save hPre.spGe672 hPre.spLow (by omega))
  have hA6 := addge_gejMemAt_of_memAgree hA5' hAg6 (addge_frameP_ptr hPre.aLow hANotS)
  have hB6 := addge_geMemAt_of_memAgree hB5' hAg6 (addge_frameP_ptr hPre.bLow hBNotS)
  have hH_6 := feMemAt_of_memAgree_all hH_5' hAg6 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE6 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s4 s6 :=
    fun q hq => (hAg6 q (addge_frameP_ext q hq)).trans ((hAgb5 q hq.1).trans (hE5 q hq))
  -- Block 6 + Call 6: fe_is_zero(a.z) -> a_inf in x0
  obtain ⟨nb6, s6', rb6, hAt6', hSt6', hx0_6, _, hAgb6⟩ :=
    addge_b6_summary good det hCode s₀ s6 hPre.spGe672 hPre.spLow hSt6 s6 hAt6 rfl
  have hA6' := addge_gejMemAt_of_memAgree hA6 hAgb6 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB6' := addge_geMemAt_of_memAgree hB6 hAgb6 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hH_6' := feMemAt_of_memAgree_all hH_6 hAgb6 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_6' := feMemAt_of_memAgree_all hRR_6 hAgb6 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc6, s7, rc6, hAt7, hW7, haInf, hSp7, hCS7, hAg7⟩ :=
    call_fe_isZero good det sites.bl35 hFe.isZero s₀ s6' (aPtr + 64#64) a.z
      (fun va => InRange (s₀.regs.SP_EL0 - 672#64) 672 va ∨ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) va)
      hSt6'.walk (addge_ptr_part_low hPre.aLow (by omega))
      (fun _ h hin => by rw [hSt6'.sp] at hin; rcases h with hfr | hns; exact hPre.frameDisjScratch _ hfr (inStackScratch_mono hIzLe hin); exact hns (hPre.scratchSplit _ hIzLe _ hin))
      (fun sp hW hLR hsp => (hPre.fePre sp hW hLR (hsp.trans hSt6'.sp)).2.2.1 _ (Or.inr rfl))
      hx0_6 hA6'.2.2 s6' hAt6' rfl
  rw [addge_pcAt_step] at hAt7
  have hSt7 := addGeState_step_call hSt6' hPre.spGe672 hPre.spLow hW7 hSp7 hCS7 hAg7
    (fun _ h => Or.inl (by obtain ⟨j, hj, rfl⟩ := h; exact ⟨576 + j, by omega, (addge_s672_p576 _ j).symm⟩))
  have hA7 := addge_gejMemAt_of_memAgree hA6' hAg7 (fun q hq => ⟨untagged_of_inRange hPre.aLow hq, Or.inr (hANotS q hq)⟩)
  have hB7 := addge_geMemAt_of_memAgree hB6' hAg7 (fun q hq => ⟨untagged_of_inRange hPre.bLow hq, Or.inr (hBNotS q hq)⟩)
  have hH_7 := feMemAt_of_memAgree_all hH_6' hAg7 (fun q hq => ⟨addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) hq, Or.inl (addge_slot_inFrame _ (by omega) hq)⟩)
  have hRR_7 := feMemAt_of_memAgree_all hRR_6' hAg7 (fun q hq => ⟨addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) hq, Or.inl (addge_slot_inFrame _ (by omega) hq)⟩)
  have hE7 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s4 s7 :=
    fun q hq => (hAg7 q ⟨hq.1, Or.inr hq.2⟩).trans ((hAgb6 q hq.1).trans (hE6 q hq))
  -- Block 7 + Call 7: load b.inf -> x22 = b_inf, x23 = a_inf, fe_is_zero(h [14]) -> h_zero in x0
  obtain ⟨nb7, s7', rb7, hAt7', hSt7', hx0_7, hx22_7', hx23_7', hAgb7⟩ :=
    addge_b7_summary good det hCode s₀ s7 b hPre.spGe672 hPre.spLow hPre.bLow hPre.bNormal hPre.bInfAl hSt7 hB7 haInf s7 hAt7 rfl
  have hA7' := addge_gejMemAt_of_memAgree hA7 hAgb7 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB7' := addge_geMemAt_of_memAgree hB7 hAgb7 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hH_7' := feMemAt_of_memAgree_all hH_7 hAgb7 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_7' := feMemAt_of_memAgree_all hRR_7 hAgb7 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc7, s8, rc7, hAt8, hW8, hhZ, hSp8, hCS8, hAg8⟩ :=
    call_fe_isZero good det sites.bl40 hFe.isZero s₀ s7' (addGeSlot s₀.regs.SP_EL0 14) h
      (fun va => InRange (s₀.regs.SP_EL0 - 672#64) 672 va ∨ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) va)
      hSt7'.walk (addge_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h hin => by rw [hSt7'.sp] at hin; rcases h with hfr | hns; exact hPre.frameDisjScratch _ hfr (inStackScratch_mono hIzLe hin); exact hns (hPre.scratchSplit _ hIzLe _ hin))
      (fun sp hW hLR hsp => (hPre.fePre sp hW hLR (hsp.trans hSt7'.sp)).2.2.1 _ (Or.inl ⟨_, by omega, rfl⟩))
      hx0_7 hH_7' s7' hAt7' rfl
  rw [addge_pcAt_step] at hAt8
  have hSt8 := addGeState_step_call hSt7' hPre.spGe672 hPre.spLow hW8 hSp8 hCS8 hAg8
    (fun _ h => Or.inl (by obtain ⟨j, hj, rfl⟩ := h; exact ⟨576 + j, by omega, (addge_s672_p576 _ j).symm⟩))
  have hx22_8 := (hCS8 22 (by omega) (by omega)).trans hx22_7'
  have hx23_8 := (hCS8 23 (by omega) (by omega)).trans hx23_7'
  have hA8 := addge_gejMemAt_of_memAgree hA7' hAg8 (fun q hq => ⟨untagged_of_inRange hPre.aLow hq, Or.inr (hANotS q hq)⟩)
  have hB8 := addge_geMemAt_of_memAgree hB7' hAg8 (fun q hq => ⟨untagged_of_inRange hPre.bLow hq, Or.inr (hBNotS q hq)⟩)
  have hH_8 := feMemAt_of_memAgree_all hH_7' hAg8 (fun q hq => ⟨addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) hq, Or.inl (addge_slot_inFrame _ (by omega) hq)⟩)
  have hRR_8 := feMemAt_of_memAgree_all hRR_7' hAg8 (fun q hq => ⟨addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) hq, Or.inl (addge_slot_inFrame _ (by omega) hq)⟩)
  have hE8 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s4 s8 :=
    fun q hq => (hAg8 q ⟨hq.1, Or.inr hq.2⟩).trans ((hAgb7 q hq.1).trans (hE7 q hq))
  -- Block 8 + Call 8: x24 = h_zero, fe_is_zero(rr [13]) -> r_zero in x0
  obtain ⟨nb8, s8', rb8, hAt8', hSt8', hx0_8, hx24_8', hU8, hAgb8⟩ :=
    addge_b8_summary good det hCode s₀ s8 hPre.spGe672 hPre.spLow hSt8 hhZ s8 hAt8 rfl
  have hx22_8' := (hU8 22 (Or.inl rfl)).trans hx22_8
  have hx23_8' := (hU8 23 (Or.inr (Or.inl rfl))).trans hx23_8
  have hA8' := addge_gejMemAt_of_memAgree hA8 hAgb8 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB8' := addge_geMemAt_of_memAgree hB8 hAgb8 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hH_8' := feMemAt_of_memAgree_all hH_8 hAgb8 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_8' := feMemAt_of_memAgree_all hRR_8 hAgb8 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc8, s9, rc8, hAt9, hW9, hrZ, hSp9, hCS9, hAg9⟩ :=
    call_fe_isZero good det sites.bl43 hFe.isZero s₀ s8' (addGeSlot s₀.regs.SP_EL0 13) rr
      (fun va => InRange (s₀.regs.SP_EL0 - 672#64) 672 va ∨ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) va)
      hSt8'.walk (addge_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h hin => by rw [hSt8'.sp] at hin; rcases h with hfr | hns; exact hPre.frameDisjScratch _ hfr (inStackScratch_mono hIzLe hin); exact hns (hPre.scratchSplit _ hIzLe _ hin))
      (fun sp hW hLR hsp => (hPre.fePre sp hW hLR (hsp.trans hSt8'.sp)).2.2.1 _ (Or.inl ⟨_, by omega, rfl⟩))
      hx0_8 hRR_8' s8' hAt8' rfl
  rw [addge_pcAt_step] at hAt9
  have hSt9 := addGeState_step_call hSt8' hPre.spGe672 hPre.spLow hW9 hSp9 hCS9 hAg9
    (fun _ h => Or.inl (by obtain ⟨j, hj, rfl⟩ := h; exact ⟨576 + j, by omega, (addge_s672_p576 _ j).symm⟩))
  have hx22_9 := (hCS9 22 (by omega) (by omega)).trans hx22_8'
  have hx23_9 := (hCS9 23 (by omega) (by omega)).trans hx23_8'
  have hx24_9 := (hCS9 24 (by omega) (by omega)).trans hx24_8'
  have hA9 := addge_gejMemAt_of_memAgree hA8' hAg9 (fun q hq => ⟨untagged_of_inRange hPre.aLow hq, Or.inr (hANotS q hq)⟩)
  have hB9 := addge_geMemAt_of_memAgree hB8' hAg9 (fun q hq => ⟨untagged_of_inRange hPre.bLow hq, Or.inr (hBNotS q hq)⟩)
  have hH_9 := feMemAt_of_memAgree_all hH_8' hAg9 (fun q hq => ⟨addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) hq, Or.inl (addge_slot_inFrame _ (by omega) hq)⟩)
  have hRR_9 := feMemAt_of_memAgree_all hRR_8' hAg9 (fun q hq => ⟨addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) hq, Or.inl (addge_slot_inFrame _ (by omega) hq)⟩)
  have hE9 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s4 s9 :=
    fun q hq => (hAg9 q ⟨hq.1, Or.inr hq.2⟩).trans ((hAgb8 q hq.1).trans (hE8 q hq))
  exact ⟨nb4 + nc4 + nb5 + nc5 + nb6 + nc6 + nb7 + nc7 + nb8 + nc8, s9,
    (((((((((rb4.append rc4).append rb5).append rc5).append rb6).append rc6).append rb7).append rc7).append rb8).append rc8),
    hAt9, hSt9, hA9, hB9, ⟨h, rr, hH_9, hmH, hRR_9, hmRR, hx22_9, hx23_9, hx24_9, hrZ⟩, hE9⟩

/-! ### Phase 3 (`44 → 76`): `hh, hhh, v, gx0, gx1, gx2, gx3, t1_0` -/

private theorem addge_phase3 {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr gejDoublePC gejCmovPC a_inf b_inf h_zero r_zero : BitVec 64}
    {addrs : FeAddrs} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : GejAddGeSites E base addrs gejDoublePC gejCmovPC)
    (hFe : FeCallees E addrs stacks pres)
    (s₀ s9 : State) (a : GejVal) (b : GeVal) (h rr : Limbs4)
    (hPre : GejAddGePre E stacks pres dblStack cmovStack dblPre cmovPre rPtr aPtr bPtr s₀)
    (hSt9 : AddGeState s₀ rPtr aPtr bPtr s9)
    (hA9 : GejMemAt s9 aPtr a) (hB9 : GeMemAt s9 bPtr b)
    (hH_9 : FeMemAt s9 (addGeSlot s₀.regs.SP_EL0 14) h)
    (hRR_9 : FeMemAt s9 (addGeSlot s₀.regs.SP_EL0 13) rr)
    (hx22 : gprAt s9 22 = b_inf) (hx23 : gprAt s9 23 = a_inf)
    (hx24 : gprAt s9 24 = h_zero) (hx0 : gprAt s9 0 = r_zero) :
    Contract E (pcAt base 44) (pcAt base 76) (fun s => s = s9)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        GejMemAt t aPtr a ∧ GeMemAt t bPtr b ∧
        FeMemAt t (addGeSlot s₀.regs.SP_EL0 14) h ∧
        FeMemAt t (addGeSlot s₀.regs.SP_EL0 13) rr ∧
        gprAt t 22 = b_inf ∧ gprAt t 23 = a_inf ∧ gprAt t 24 = h_zero ∧ gprAt t 25 = r_zero ∧
        gprAt t 26 = addGeSlot s₀.regs.SP_EL0 6 ∧
        (∃ hh hhh v gx0 gx1 gx2 gx3 t1_0 : Limbs4,
          hh.val % secpP = (h.val * h.val) % secpP ∧
          FeMemAt t (addGeSlot s₀.regs.SP_EL0 11) hhh ∧ hhh.val % secpP = (h.val * hh.val) % secpP ∧
          v.val % secpP = (a.x.val * hh.val) % secpP ∧
          gx0.val % secpP = (rr.val * rr.val) % secpP ∧
          (gx1.val + hhh.val) % secpP = gx0.val % secpP ∧
          (gx2.val + v.val) % secpP = gx1.val % secpP ∧
          FeMemAt t (addGeSlot s₀.regs.SP_EL0 6) gx3 ∧ gx3.val < secpP ∧ (gx3.val + v.val) % secpP = gx2.val % secpP ∧
          FeMemAt t (addGeSlot s₀.regs.SP_EL0 9) t1_0 ∧ (t1_0.val + gx3.val) % secpP = v.val % secpP) ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + gejAddGeCalleeStack stacks dblStack cmovStack) q) s9 t) := by
  intro s hAt heq; subst s
  let maxD := gejAddGeCalleeStack stacks dblStack cmovStack
  have hSqrLe : stacks.sqr ≤ maxD := Nat.le_max_left _ _
  have hMulLe : stacks.mul ≤ maxD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hSubLe : stacks.sub ≤ maxD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hANotS : ∀ q, InRange aPtr 96 q → ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q :=
    fun _ hq => addge_ptr_notStack hPre hPre.aDisjFrame hPre.aDisjScratch hPre.aLow hq
  have hBNotS : ∀ q, InRange bPtr 72 q → ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q :=
    fun _ hq => addge_ptr_notStack hPre hPre.bDisjFrame hPre.bDisjScratch hPre.bLow hq
  -- Block 9 + Call 9: x25 = r_zero, fe_sqr(hh [12], h [14])
  obtain ⟨nb9, s9', rb9, hAt9', hSt9', hx0_9, hx1_9, hx25_9', hU9, hAgb9⟩ :=
    addge_b9_summary good det hCode s₀ s9 hPre.spGe672 hPre.spLow hSt9 hx0 s9 hAt rfl
  have hx22_9' := (hU9 22 (Or.inl rfl)).trans hx22
  have hx23_9' := (hU9 23 (Or.inr (Or.inl rfl))).trans hx23
  have hx24_9' := (hU9 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24
  have hA9' := addge_gejMemAt_of_memAgree hA9 hAgb9 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB9' := addge_geMemAt_of_memAgree hB9 hAgb9 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hH_9' := feMemAt_of_memAgree_all hH_9 hAgb9 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_9' := feMemAt_of_memAgree_all hRR_9 hAgb9 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc9, s10, rc9, hAt10, hW10, ⟨hh, hHH_10, _, hmHH⟩, hSp10, hCS10, hAg10⟩ :=
    call_fe_sqr good det sites.bl47 hFe.sqr s₀ s9' (addGeSlot s₀.regs.SP_EL0 12) (addGeSlot s₀.regs.SP_EL0 14) h
      (AddGeFrameP s₀.regs.SP_EL0 maxD 12) hSt9'.walk
      (addge_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addge_frameP_notDst (by omega) h hPre.stackSplit) (fun _ h => by rw [hSt9'.sp]; exact addge_frameP_notScr hPre hSqrLe h)
      (fun sp hW hLR hsp => (hPre.fePre sp hW hLR (hsp.trans hSt9'.sp)).1 12 (by omega) _ (Or.inl ⟨_, by omega, rfl⟩))
      hx0_9 hx1_9 hH_9' s9' hAt9' rfl
  rw [addge_pcAt_step] at hAt10
  have hSt10 := addGeState_step_call hSt9' hPre.spGe672 hPre.spLow hW10 hSp10 hCS10 hAg10 (addge_frameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx22_10 := (hCS10 22 (by omega) (by omega)).trans hx22_9'
  have hx23_10 := (hCS10 23 (by omega) (by omega)).trans hx23_9'
  have hx24_10 := (hCS10 24 (by omega) (by omega)).trans hx24_9'
  have hx25_10 := (hCS10 25 (by omega) (by omega)).trans hx25_9'
  have hA10 := addge_gejMemAt_of_memAgree hA9' hAg10 (addge_frameP_ptr hPre.aLow hANotS)
  have hB10 := addge_geMemAt_of_memAgree hB9' hAg10 (addge_frameP_ptr hPre.bLow hBNotS)
  have hH_10 := feMemAt_of_memAgree_all hH_9' hAg10 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hRR_10 := feMemAt_of_memAgree_all hRR_9' hAg10 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE10 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s9 s10 :=
    fun q hq => (hAg10 q (addge_frameP_ext q hq)).trans (hAgb9 q hq.1)
  -- Block 10 + Call 10: fe_mul(hhh [11], h [14], hh [12])
  obtain ⟨nb10, s10', rb10, hAt10', hSt10', hx0_10, hx1_10, hx2_10, hU10, hAgb10⟩ :=
    addge_b10_summary good det hCode s₀ s10 hPre.spGe672 hPre.spLow hSt10 s10 hAt10 rfl
  have hx22_10' := (hU10 22 (Or.inl rfl)).trans hx22_10
  have hx23_10' := (hU10 23 (Or.inr (Or.inl rfl))).trans hx23_10
  have hx24_10' := (hU10 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24_10
  have hx25_10' := (hU10 25 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx25_10
  have hA10' := addge_gejMemAt_of_memAgree hA10 hAgb10 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB10' := addge_geMemAt_of_memAgree hB10 hAgb10 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hH_10' := feMemAt_of_memAgree_all hH_10 hAgb10 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_10' := feMemAt_of_memAgree_all hRR_10 hAgb10 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hHH_10' := feMemAt_of_memAgree_all hHH_10 hAgb10 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc10, s11, rc10, hAt11, hW11, ⟨hhh, hHHH_11, hCHHH, hmHHH⟩, hSp11, hCS11, hAg11⟩ :=
    call_fe_mul good det sites.bl51 hFe.mul s₀ s10' (addGeSlot s₀.regs.SP_EL0 11) (addGeSlot s₀.regs.SP_EL0 14) (addGeSlot s₀.regs.SP_EL0 12) h hh
      (AddGeFrameP s₀.regs.SP_EL0 maxD 11) hSt10'.walk
      (addge_slot_low hPre.spGe672 hPre.spLow (by omega)) (addge_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addge_frameP_notDst (by omega) h hPre.stackSplit) (fun _ h => by rw [hSt10'.sp]; exact addge_frameP_notScr hPre hMulLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt10'.sp)).2.1 11 (by omega) _ _ (Or.inl ⟨_, by omega, rfl⟩) (Or.inl ⟨_, by omega, rfl⟩)).1)
      hx0_10 hx1_10 hx2_10 hH_10' hHH_10' s10' hAt10' rfl
  rw [addge_pcAt_step] at hAt11
  have hSt11 := addGeState_step_call hSt10' hPre.spGe672 hPre.spLow hW11 hSp11 hCS11 hAg11 (addge_frameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx22_11 := (hCS11 22 (by omega) (by omega)).trans hx22_10'
  have hx23_11 := (hCS11 23 (by omega) (by omega)).trans hx23_10'
  have hx24_11 := (hCS11 24 (by omega) (by omega)).trans hx24_10'
  have hx25_11 := (hCS11 25 (by omega) (by omega)).trans hx25_10'
  have hA11 := addge_gejMemAt_of_memAgree hA10' hAg11 (addge_frameP_ptr hPre.aLow hANotS)
  have hB11 := addge_geMemAt_of_memAgree hB10' hAg11 (addge_frameP_ptr hPre.bLow hBNotS)
  have hH_11 := feMemAt_of_memAgree_all hH_10' hAg11 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hRR_11 := feMemAt_of_memAgree_all hRR_10' hAg11 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hHH_11 := feMemAt_of_memAgree_all hHH_10' hAg11 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE11 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s9 s11 :=
    fun q hq => (hAg11 q (addge_frameP_ext q hq)).trans ((hAgb10 q hq.1).trans (hE10 q hq))
  -- Block 11 + Call 11: fe_mul(v [10], a.x, hh [12])
  obtain ⟨nb11, s11', rb11, hAt11', hSt11', hx0_11, hx1_11, hx2_11, hU11, hAgb11⟩ :=
    addge_b11_summary good det hCode s₀ s11 hPre.spGe672 hPre.spLow hSt11 s11 hAt11 rfl
  have hx22_11' := (hU11 22 (Or.inl rfl)).trans hx22_11
  have hx23_11' := (hU11 23 (Or.inr (Or.inl rfl))).trans hx23_11
  have hx24_11' := (hU11 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24_11
  have hx25_11' := (hU11 25 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx25_11
  have hA11' := addge_gejMemAt_of_memAgree hA11 hAgb11 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB11' := addge_geMemAt_of_memAgree hB11 hAgb11 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hH_11' := feMemAt_of_memAgree_all hH_11 hAgb11 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_11' := feMemAt_of_memAgree_all hRR_11 hAgb11 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hHH_11' := feMemAt_of_memAgree_all hHH_11 hAgb11 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hHHH_11' := feMemAt_of_memAgree_all hHHH_11 hAgb11 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc11, s12, rc11, hAt12, hW12, ⟨v, hV_12, hCV, hmV⟩, hSp12, hCS12, hAg12⟩ :=
    call_fe_mul good det sites.bl55 hFe.mul s₀ s11' (addGeSlot s₀.regs.SP_EL0 10) aPtr (addGeSlot s₀.regs.SP_EL0 12) a.x hh
      (AddGeFrameP s₀.regs.SP_EL0 maxD 10) hSt11'.walk
      (by simpa using addge_ptr_part_low hPre.aLow (off := 0) (by omega)) (addge_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addge_frameP_notDst (by omega) h hPre.stackSplit) (fun _ h => by rw [hSt11'.sp]; exact addge_frameP_notScr hPre hMulLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt11'.sp)).2.1 10 (by omega) _ _ (Or.inr (Or.inl rfl)) (Or.inl ⟨_, by omega, rfl⟩)).1)
      hx0_11 hx1_11 hx2_11 hA11'.1 hHH_11' s11' hAt11' rfl
  rw [addge_pcAt_step] at hAt12
  have hSt12 := addGeState_step_call hSt11' hPre.spGe672 hPre.spLow hW12 hSp12 hCS12 hAg12 (addge_frameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx22_12 := (hCS12 22 (by omega) (by omega)).trans hx22_11'
  have hx23_12 := (hCS12 23 (by omega) (by omega)).trans hx23_11'
  have hx24_12 := (hCS12 24 (by omega) (by omega)).trans hx24_11'
  have hx25_12 := (hCS12 25 (by omega) (by omega)).trans hx25_11'
  have hA12 := addge_gejMemAt_of_memAgree hA11' hAg12 (addge_frameP_ptr hPre.aLow hANotS)
  have hB12 := addge_geMemAt_of_memAgree hB11' hAg12 (addge_frameP_ptr hPre.bLow hBNotS)
  have hH_12 := feMemAt_of_memAgree_all hH_11' hAg12 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hRR_12 := feMemAt_of_memAgree_all hRR_11' hAg12 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hHHH_12 := feMemAt_of_memAgree_all hHHH_11' hAg12 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE12 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s9 s12 :=
    fun q hq => (hAg12 q (addge_frameP_ext q hq)).trans ((hAgb11 q hq.1).trans (hE11 q hq))
  -- Block 12 + Call 12: x26 = addGeSlot 6, fe_sqr(gx0 [6], rr [13])
  obtain ⟨nb12, s12', rb12, hAt12', hSt12', hx0_12, hx1_12, hx26_12', hU12, hAgb12⟩ :=
    addge_b12_summary good det hCode s₀ s12 hPre.spGe672 hPre.spLow hSt12 s12 hAt12 rfl
  have hx22_12' := (hU12 22 (Or.inl rfl)).trans hx22_12
  have hx23_12' := (hU12 23 (Or.inr (Or.inl rfl))).trans hx23_12
  have hx24_12' := (hU12 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24_12
  have hx25_12' := (hU12 25 (Or.inr (Or.inr (Or.inr rfl)))).trans hx25_12
  have hA12' := addge_gejMemAt_of_memAgree hA12 hAgb12 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB12' := addge_geMemAt_of_memAgree hB12 hAgb12 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hH_12' := feMemAt_of_memAgree_all hH_12 hAgb12 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_12' := feMemAt_of_memAgree_all hRR_12 hAgb12 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hHHH_12' := feMemAt_of_memAgree_all hHHH_12 hAgb12 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hV_12' := feMemAt_of_memAgree_all hV_12 hAgb12 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc12, s13, rc12, hAt13, hW13, ⟨gx0, hGX0_13, hCGX0, hmGX0⟩, hSp13, hCS13, hAg13⟩ :=
    call_fe_sqr good det sites.bl59 hFe.sqr s₀ s12' (addGeSlot s₀.regs.SP_EL0 6) (addGeSlot s₀.regs.SP_EL0 13) rr
      (AddGeFrameP s₀.regs.SP_EL0 maxD 6) hSt12'.walk
      (addge_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addge_frameP_notDst (by omega) h hPre.stackSplit) (fun _ h => by rw [hSt12'.sp]; exact addge_frameP_notScr hPre hSqrLe h)
      (fun sp hW hLR hsp => (hPre.fePre sp hW hLR (hsp.trans hSt12'.sp)).1 6 (by omega) _ (Or.inl ⟨_, by omega, rfl⟩))
      hx0_12 hx1_12 hRR_12' s12' hAt12' rfl
  rw [addge_pcAt_step] at hAt13
  have hSt13 := addGeState_step_call hSt12' hPre.spGe672 hPre.spLow hW13 hSp13 hCS13 hAg13 (addge_frameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx22_13 := (hCS13 22 (by omega) (by omega)).trans hx22_12'
  have hx23_13 := (hCS13 23 (by omega) (by omega)).trans hx23_12'
  have hx24_13 := (hCS13 24 (by omega) (by omega)).trans hx24_12'
  have hx25_13 := (hCS13 25 (by omega) (by omega)).trans hx25_12'
  have hx26_13 := (hCS13 26 (by omega) (by omega)).trans hx26_12'
  have hA13 := addge_gejMemAt_of_memAgree hA12' hAg13 (addge_frameP_ptr hPre.aLow hANotS)
  have hB13 := addge_geMemAt_of_memAgree hB12' hAg13 (addge_frameP_ptr hPre.bLow hBNotS)
  have hH_13 := feMemAt_of_memAgree_all hH_12' hAg13 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hRR_13 := feMemAt_of_memAgree_all hRR_12' hAg13 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hHHH_13 := feMemAt_of_memAgree_all hHHH_12' hAg13 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hV_13 := feMemAt_of_memAgree_all hV_12' hAg13 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE13 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s9 s13 :=
    fun q hq => (hAg13 q (addge_frameP_ext q hq)).trans ((hAgb12 q hq.1).trans (hE12 q hq))
  -- Block 13 + Call 13: fe_sub(gx1 [6], gx0 [6], hhh [11])
  obtain ⟨nb13, s13', rb13, hAt13', hSt13', hx0_13, hx1_13, hx2_13, hU13, hAgb13⟩ :=
    addge_b13_summary good det hCode s₀ s13 hPre.spGe672 hPre.spLow hSt13 s13 hAt13 rfl
  have hx22_13' := (hU13 22 (Or.inl rfl)).trans hx22_13
  have hx23_13' := (hU13 23 (Or.inr (Or.inl rfl))).trans hx23_13
  have hx24_13' := (hU13 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24_13
  have hx25_13' := (hU13 25 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx25_13
  have hx26_13' := (hU13 26 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hx26_13
  have hA13' := addge_gejMemAt_of_memAgree hA13 hAgb13 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB13' := addge_geMemAt_of_memAgree hB13 hAgb13 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hH_13' := feMemAt_of_memAgree_all hH_13 hAgb13 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_13' := feMemAt_of_memAgree_all hRR_13 hAgb13 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hHHH_13' := feMemAt_of_memAgree_all hHHH_13 hAgb13 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hV_13' := feMemAt_of_memAgree_all hV_13 hAgb13 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hGX0_13' := feMemAt_of_memAgree_all hGX0_13 hAgb13 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc13, s14, rc13, hAt14, hW14, ⟨gx1, hGX1_14, hCGX1, hmGX1⟩, hSp14, hCS14, hAg14⟩ :=
    call_fe_sub good det sites.bl63 hFe.sub s₀ s13' (addGeSlot s₀.regs.SP_EL0 6) (addGeSlot s₀.regs.SP_EL0 6) (addGeSlot s₀.regs.SP_EL0 11) gx0 hhh
      (AddGeFrameP s₀.regs.SP_EL0 maxD 6) hSt13'.walk
      (addge_slot_low hPre.spGe672 hPre.spLow (by omega)) (addge_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addge_frameP_notDst (by omega) h hPre.stackSplit) (fun _ h => by rw [hSt13'.sp]; exact addge_frameP_notScr hPre hSubLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt13'.sp)).2.1 6 (by omega) _ _ (Or.inl ⟨_, by omega, rfl⟩) (Or.inl ⟨_, by omega, rfl⟩)).2)
      hx0_13 hx1_13 hx2_13 hGX0_13' hHHH_13' hCGX0 hCHHH s13' hAt13' rfl
  rw [addge_pcAt_step] at hAt14
  have hSt14 := addGeState_step_call hSt13' hPre.spGe672 hPre.spLow hW14 hSp14 hCS14 hAg14 (addge_frameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx22_14 := (hCS14 22 (by omega) (by omega)).trans hx22_13'
  have hx23_14 := (hCS14 23 (by omega) (by omega)).trans hx23_13'
  have hx24_14 := (hCS14 24 (by omega) (by omega)).trans hx24_13'
  have hx25_14 := (hCS14 25 (by omega) (by omega)).trans hx25_13'
  have hx26_14 := (hCS14 26 (by omega) (by omega)).trans hx26_13'
  have hA14 := addge_gejMemAt_of_memAgree hA13' hAg14 (addge_frameP_ptr hPre.aLow hANotS)
  have hB14 := addge_geMemAt_of_memAgree hB13' hAg14 (addge_frameP_ptr hPre.bLow hBNotS)
  have hH_14 := feMemAt_of_memAgree_all hH_13' hAg14 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hRR_14 := feMemAt_of_memAgree_all hRR_13' hAg14 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hHHH_14 := feMemAt_of_memAgree_all hHHH_13' hAg14 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hV_14 := feMemAt_of_memAgree_all hV_13' hAg14 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE14 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s9 s14 :=
    fun q hq => (hAg14 q (addge_frameP_ext q hq)).trans ((hAgb13 q hq.1).trans (hE13 q hq))
  -- Block 14 + Call 14: fe_sub(gx2 [6], gx1 [6], v [10])
  obtain ⟨nb14, s14', rb14, hAt14', hSt14', hx0_14, hx1_14, hx2_14, hU14, hAgb14⟩ :=
    addge_b14_summary good det hCode s₀ s14 hPre.spGe672 hPre.spLow hSt14 s14 hAt14 rfl
  have hx22_14' := (hU14 22 (Or.inl rfl)).trans hx22_14
  have hx23_14' := (hU14 23 (Or.inr (Or.inl rfl))).trans hx23_14
  have hx24_14' := (hU14 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24_14
  have hx25_14' := (hU14 25 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx25_14
  have hx26_14' := (hU14 26 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hx26_14
  have hA14' := addge_gejMemAt_of_memAgree hA14 hAgb14 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB14' := addge_geMemAt_of_memAgree hB14 hAgb14 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hH_14' := feMemAt_of_memAgree_all hH_14 hAgb14 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_14' := feMemAt_of_memAgree_all hRR_14 hAgb14 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hHHH_14' := feMemAt_of_memAgree_all hHHH_14 hAgb14 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hV_14' := feMemAt_of_memAgree_all hV_14 hAgb14 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hGX1_14' := feMemAt_of_memAgree_all hGX1_14 hAgb14 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc14, s15, rc14, hAt15, hW15, ⟨gx2, hGX2_15, hCGX2, hmGX2⟩, hSp15, hCS15, hAg15⟩ :=
    call_fe_sub good det sites.bl67 hFe.sub s₀ s14' (addGeSlot s₀.regs.SP_EL0 6) (addGeSlot s₀.regs.SP_EL0 6) (addGeSlot s₀.regs.SP_EL0 10) gx1 v
      (AddGeFrameP s₀.regs.SP_EL0 maxD 6) hSt14'.walk
      (addge_slot_low hPre.spGe672 hPre.spLow (by omega)) (addge_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addge_frameP_notDst (by omega) h hPre.stackSplit) (fun _ h => by rw [hSt14'.sp]; exact addge_frameP_notScr hPre hSubLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt14'.sp)).2.1 6 (by omega) _ _ (Or.inl ⟨_, by omega, rfl⟩) (Or.inl ⟨_, by omega, rfl⟩)).2)
      hx0_14 hx1_14 hx2_14 hGX1_14' hV_14' hCGX1 hCV s14' hAt14' rfl
  rw [addge_pcAt_step] at hAt15
  have hSt15 := addGeState_step_call hSt14' hPre.spGe672 hPre.spLow hW15 hSp15 hCS15 hAg15 (addge_frameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx22_15 := (hCS15 22 (by omega) (by omega)).trans hx22_14'
  have hx23_15 := (hCS15 23 (by omega) (by omega)).trans hx23_14'
  have hx24_15 := (hCS15 24 (by omega) (by omega)).trans hx24_14'
  have hx25_15 := (hCS15 25 (by omega) (by omega)).trans hx25_14'
  have hx26_15 := (hCS15 26 (by omega) (by omega)).trans hx26_14'
  have hA15 := addge_gejMemAt_of_memAgree hA14' hAg15 (addge_frameP_ptr hPre.aLow hANotS)
  have hB15 := addge_geMemAt_of_memAgree hB14' hAg15 (addge_frameP_ptr hPre.bLow hBNotS)
  have hH_15 := feMemAt_of_memAgree_all hH_14' hAg15 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hRR_15 := feMemAt_of_memAgree_all hRR_14' hAg15 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hHHH_15 := feMemAt_of_memAgree_all hHHH_14' hAg15 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hV_15 := feMemAt_of_memAgree_all hV_14' hAg15 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE15 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s9 s15 :=
    fun q hq => (hAg15 q (addge_frameP_ext q hq)).trans ((hAgb14 q hq.1).trans (hE14 q hq))
  -- Block 15 + Call 15: fe_sub(gx3 [6], gx2 [6], v [10])
  obtain ⟨nb15, s15', rb15, hAt15', hSt15', hx0_15, hx1_15, hx2_15, hU15, hAgb15⟩ :=
    addge_b15_summary good det hCode s₀ s15 hPre.spGe672 hPre.spLow hSt15 s15 hAt15 rfl
  have hx22_15' := (hU15 22 (Or.inl rfl)).trans hx22_15
  have hx23_15' := (hU15 23 (Or.inr (Or.inl rfl))).trans hx23_15
  have hx24_15' := (hU15 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24_15
  have hx25_15' := (hU15 25 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx25_15
  have hx26_15' := (hU15 26 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hx26_15
  have hA15' := addge_gejMemAt_of_memAgree hA15 hAgb15 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB15' := addge_geMemAt_of_memAgree hB15 hAgb15 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hH_15' := feMemAt_of_memAgree_all hH_15 hAgb15 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_15' := feMemAt_of_memAgree_all hRR_15 hAgb15 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hHHH_15' := feMemAt_of_memAgree_all hHHH_15 hAgb15 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hV_15' := feMemAt_of_memAgree_all hV_15 hAgb15 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hGX2_15' := feMemAt_of_memAgree_all hGX2_15 hAgb15 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc15, s16, rc15, hAt16, hW16, ⟨gx3, hGX3_16, _hCGX3, hmGX3⟩, hSp16, hCS16, hAg16⟩ :=
    call_fe_sub good det sites.bl71 hFe.sub s₀ s15' (addGeSlot s₀.regs.SP_EL0 6) (addGeSlot s₀.regs.SP_EL0 6) (addGeSlot s₀.regs.SP_EL0 10) gx2 v
      (AddGeFrameP s₀.regs.SP_EL0 maxD 6) hSt15'.walk
      (addge_slot_low hPre.spGe672 hPre.spLow (by omega)) (addge_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addge_frameP_notDst (by omega) h hPre.stackSplit) (fun _ h => by rw [hSt15'.sp]; exact addge_frameP_notScr hPre hSubLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt15'.sp)).2.1 6 (by omega) _ _ (Or.inl ⟨_, by omega, rfl⟩) (Or.inl ⟨_, by omega, rfl⟩)).2)
      hx0_15 hx1_15 hx2_15 hGX2_15' hV_15' hCGX2 hCV s15' hAt15' rfl
  rw [addge_pcAt_step] at hAt16
  have hSt16 := addGeState_step_call hSt15' hPre.spGe672 hPre.spLow hW16 hSp16 hCS16 hAg16 (addge_frameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx22_16 := (hCS16 22 (by omega) (by omega)).trans hx22_15'
  have hx23_16 := (hCS16 23 (by omega) (by omega)).trans hx23_15'
  have hx24_16 := (hCS16 24 (by omega) (by omega)).trans hx24_15'
  have hx25_16 := (hCS16 25 (by omega) (by omega)).trans hx25_15'
  have hx26_16 := (hCS16 26 (by omega) (by omega)).trans hx26_15'
  have hA16 := addge_gejMemAt_of_memAgree hA15' hAg16 (addge_frameP_ptr hPre.aLow hANotS)
  have hB16 := addge_geMemAt_of_memAgree hB15' hAg16 (addge_frameP_ptr hPre.bLow hBNotS)
  have hH_16 := feMemAt_of_memAgree_all hH_15' hAg16 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hRR_16 := feMemAt_of_memAgree_all hRR_15' hAg16 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hHHH_16 := feMemAt_of_memAgree_all hHHH_15' hAg16 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hV_16 := feMemAt_of_memAgree_all hV_15' hAg16 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE16 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s9 s16 :=
    fun q hq => (hAg16 q (addge_frameP_ext q hq)).trans ((hAgb15 q hq.1).trans (hE15 q hq))
  -- Block 16 + Call 16: fe_sub(t1_0 [9], v [10], gx3 [6])
  obtain ⟨nb16, s16', rb16, hAt16', hSt16', hx0_16, hx1_16, hx2_16, hU16, hAgb16⟩ :=
    addge_b16_summary good det hCode s₀ s16 hPre.spGe672 hPre.spLow hSt16 s16 hAt16 rfl
  have hx22_16' := (hU16 22 (Or.inl rfl)).trans hx22_16
  have hx23_16' := (hU16 23 (Or.inr (Or.inl rfl))).trans hx23_16
  have hx24_16' := (hU16 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24_16
  have hx25_16' := (hU16 25 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx25_16
  have hx26_16' := (hU16 26 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hx26_16
  have hA16' := addge_gejMemAt_of_memAgree hA16 hAgb16 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB16' := addge_geMemAt_of_memAgree hB16 hAgb16 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hH_16' := feMemAt_of_memAgree_all hH_16 hAgb16 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_16' := feMemAt_of_memAgree_all hRR_16 hAgb16 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hHHH_16' := feMemAt_of_memAgree_all hHHH_16 hAgb16 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hV_16' := feMemAt_of_memAgree_all hV_16 hAgb16 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hGX3_16' := feMemAt_of_memAgree_all hGX3_16 hAgb16 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc16, s17, rc16, hAt17, hW17, ⟨t1_0, hT10_17, _, hmT10⟩, hSp17, hCS17, hAg17⟩ :=
    call_fe_sub good det sites.bl75 hFe.sub s₀ s16' (addGeSlot s₀.regs.SP_EL0 9) (addGeSlot s₀.regs.SP_EL0 10) (addGeSlot s₀.regs.SP_EL0 6) v gx3
      (AddGeFrameP s₀.regs.SP_EL0 maxD 9) hSt16'.walk
      (addge_slot_low hPre.spGe672 hPre.spLow (by omega)) (addge_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addge_frameP_notDst (by omega) h hPre.stackSplit) (fun _ h => by rw [hSt16'.sp]; exact addge_frameP_notScr hPre hSubLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt16'.sp)).2.1 9 (by omega) _ _ (Or.inl ⟨_, by omega, rfl⟩) (Or.inl ⟨_, by omega, rfl⟩)).2)
      hx0_16 hx1_16 hx2_16 hV_16' hGX3_16' hCV _hCGX3 s16' hAt16' rfl
  rw [addge_pcAt_step] at hAt17
  have hSt17 := addGeState_step_call hSt16' hPre.spGe672 hPre.spLow hW17 hSp17 hCS17 hAg17 (addge_frameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx22_17 := (hCS17 22 (by omega) (by omega)).trans hx22_16'
  have hx23_17 := (hCS17 23 (by omega) (by omega)).trans hx23_16'
  have hx24_17 := (hCS17 24 (by omega) (by omega)).trans hx24_16'
  have hx25_17 := (hCS17 25 (by omega) (by omega)).trans hx25_16'
  have hx26_17 := (hCS17 26 (by omega) (by omega)).trans hx26_16'
  have hA17 := addge_gejMemAt_of_memAgree hA16' hAg17 (addge_frameP_ptr hPre.aLow hANotS)
  have hB17 := addge_geMemAt_of_memAgree hB16' hAg17 (addge_frameP_ptr hPre.bLow hBNotS)
  have hH_17 := feMemAt_of_memAgree_all hH_16' hAg17 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hRR_17 := feMemAt_of_memAgree_all hRR_16' hAg17 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hHHH_17 := feMemAt_of_memAgree_all hHHH_16' hAg17 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hGX3_17 := feMemAt_of_memAgree_all hGX3_16' hAg17 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE17 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s9 s17 :=
    fun q hq => (hAg17 q (addge_frameP_ext q hq)).trans ((hAgb16 q hq.1).trans (hE16 q hq))
  exact ⟨nb9 + nc9 + nb10 + nc10 + nb11 + nc11 + nb12 + nc12 + nb13 + nc13 + nb14 + nc14 + nb15 + nc15 + nb16 + nc16, s17,
    (((((((((((((((rb9.append rc9).append rb10).append rc10).append rb11).append rc11).append rb12).append rc12).append rb13).append rc13).append rb14).append rc14).append rb15).append rc15).append rb16).append rc16),
    hAt17, hSt17, hA17, hB17, hH_17, hRR_17, hx22_17, hx23_17, hx24_17, hx25_17, hx26_17,
    ⟨hh, hhh, v, gx0, gx1, gx2, gx3, t1_0, hmHH, hHHH_17, hmHHH, hmV, hmGX0, hmGX1, hmGX2, hGX3_17, _hCGX3, hmGX3, hT10_17, hmT10⟩, hE17⟩

/-! ### Phase 4 (`76 → 95`): `gy0, t1_1, gy1, gz, dbl` -/

private theorem addge_phase4 {E : Env} [FL : FieldLaw Fp] (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr gejDoublePC gejCmovPC a_inf b_inf h_zero r_zero : BitVec 64}
    {addrs : FeAddrs} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : GejAddGeSites E base addrs gejDoublePC gejCmovPC)
    (hFe : FeCallees E addrs stacks pres)
    (hDbl : GejDoubleCalleeContract E gejDoublePC dblStack dblPre)
    (s₀ s17 : State) (a : GejVal) (b : GeVal) (hCA : GejCanonical a)
    (h rr hhh gx3 t1_0 : Limbs4) (_hCGX3 : gx3.val < secpP)
    (hPre : GejAddGePre E stacks pres dblStack cmovStack dblPre cmovPre rPtr aPtr bPtr s₀)
    (hSt17 : AddGeState s₀ rPtr aPtr bPtr s17)
    (hA17 : GejMemAt s17 aPtr a) (hB17 : GeMemAt s17 bPtr b)
    (hH_17 : FeMemAt s17 (addGeSlot s₀.regs.SP_EL0 14) h)
    (hRR_17 : FeMemAt s17 (addGeSlot s₀.regs.SP_EL0 13) rr)
    (hHHH_17 : FeMemAt s17 (addGeSlot s₀.regs.SP_EL0 11) hhh)
    (hGX3_17 : FeMemAt s17 (addGeSlot s₀.regs.SP_EL0 6) gx3)
    (hT10_17 : FeMemAt s17 (addGeSlot s₀.regs.SP_EL0 9) t1_0)
    (hx22 : gprAt s17 22 = b_inf) (hx23 : gprAt s17 23 = a_inf)
    (hx24 : gprAt s17 24 = h_zero) (hx25 : gprAt s17 25 = r_zero)
    (hx26 : gprAt s17 26 = addGeSlot s₀.regs.SP_EL0 6) :
    Contract E (pcAt base 76) (pcAt base 95) (fun s => s = s17)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        GejMemAt t aPtr a ∧ GeMemAt t bPtr b ∧
        gprAt t 22 = b_inf ∧ gprAt t 23 = a_inf ∧ gprAt t 24 = h_zero ∧ gprAt t 25 = r_zero ∧
        (∃ gy0 t1_1 gy1 gz : Limbs4, ∃ dbl : GejVal,
          gy0.val % secpP = (rr.val * t1_0.val) % secpP ∧
          t1_1.val % secpP = (a.y.val * hhh.val) % secpP ∧
          gy1.val < secpP ∧ (gy1.val + t1_1.val) % secpP = gy0.val % secpP ∧
          gz.val < secpP ∧ gz.val % secpP = (a.z.val * h.val) % secpP ∧
          GejMemAt t (addGeSlot s₀.regs.SP_EL0 6) { x := gx3, y := gy1, z := gz } ∧
          GejMemAt t (addGeSlot s₀.regs.SP_EL0 3) dbl ∧ GejCanonical dbl ∧ dbl.toJacPt = jacDouble a.toJacPt) ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + gejAddGeCalleeStack stacks dblStack cmovStack) q) s17 t) := by
  intro s hAt heq; subst s
  let maxD := gejAddGeCalleeStack stacks dblStack cmovStack
  have hMulLe : stacks.mul ≤ maxD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hSubLe : stacks.sub ≤ maxD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hDblLe : dblStack ≤ maxD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
  have hANotS : ∀ q, InRange aPtr 96 q → ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q :=
    fun _ hq => addge_ptr_notStack hPre hPre.aDisjFrame hPre.aDisjScratch hPre.aLow hq
  have hBNotS : ∀ q, InRange bPtr 72 q → ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q :=
    fun _ hq => addge_ptr_notStack hPre hPre.bDisjFrame hPre.bDisjScratch hPre.bLow hq
  -- Block 17 + Call 17: fe_mul(gy0 [7], rr [13], t1_0 [9])
  obtain ⟨nb17, s17', rb17, hAt17', hSt17', hx0_17, hx1_17, hx2_17, hU17, hAgb17⟩ :=
    addge_b17_summary good det hCode s₀ s17 hPre.spGe672 hPre.spLow hSt17 hx26 s17 hAt rfl
  have hx22_17' := (hU17 22 (Or.inl rfl)).trans hx22
  have hx23_17' := (hU17 23 (Or.inr (Or.inl rfl))).trans hx23
  have hx24_17' := (hU17 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24
  have hx25_17' := (hU17 25 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx25
  have hx26_17' := (hU17 26 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hx26
  have hA17' := addge_gejMemAt_of_memAgree hA17 hAgb17 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB17' := addge_geMemAt_of_memAgree hB17 hAgb17 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hH_17' := feMemAt_of_memAgree_all hH_17 hAgb17 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hRR_17' := feMemAt_of_memAgree_all hRR_17 hAgb17 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hHHH_17' := feMemAt_of_memAgree_all hHHH_17 hAgb17 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hGX3_17' := feMemAt_of_memAgree_all hGX3_17 hAgb17 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hT10_17' := feMemAt_of_memAgree_all hT10_17 hAgb17 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc17, s18, rc17, hAt18, hW18, ⟨gy0, hGY0_18, hCGY0, hmGY0⟩, hSp18, hCS18, hAg18⟩ :=
    call_fe_mul good det sites.bl79 hFe.mul s₀ s17' (addGeSlot s₀.regs.SP_EL0 7) (addGeSlot s₀.regs.SP_EL0 13) (addGeSlot s₀.regs.SP_EL0 9) rr t1_0
      (AddGeFrameP s₀.regs.SP_EL0 maxD 7) hSt17'.walk
      (addge_slot_low hPre.spGe672 hPre.spLow (by omega)) (addge_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addge_frameP_notDst (by omega) h hPre.stackSplit) (fun _ h => by rw [hSt17'.sp]; exact addge_frameP_notScr hPre hMulLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt17'.sp)).2.1 7 (by omega) _ _ (Or.inl ⟨_, by omega, rfl⟩) (Or.inl ⟨_, by omega, rfl⟩)).1)
      hx0_17 hx1_17 hx2_17 hRR_17' hT10_17' s17' hAt17' rfl
  rw [addge_pcAt_step] at hAt18
  have hSt18 := addGeState_step_call hSt17' hPre.spGe672 hPre.spLow hW18 hSp18 hCS18 hAg18 (addge_frameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx22_18 := (hCS18 22 (by omega) (by omega)).trans hx22_17'
  have hx23_18 := (hCS18 23 (by omega) (by omega)).trans hx23_17'
  have hx24_18 := (hCS18 24 (by omega) (by omega)).trans hx24_17'
  have hx25_18 := (hCS18 25 (by omega) (by omega)).trans hx25_17'
  have hx26_18 := (hCS18 26 (by omega) (by omega)).trans hx26_17'
  have hA18 := addge_gejMemAt_of_memAgree hA17' hAg18 (addge_frameP_ptr hPre.aLow hANotS)
  have hB18 := addge_geMemAt_of_memAgree hB17' hAg18 (addge_frameP_ptr hPre.bLow hBNotS)
  have hH_18 := feMemAt_of_memAgree_all hH_17' hAg18 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hHHH_18 := feMemAt_of_memAgree_all hHHH_17' hAg18 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hGX3_18 := feMemAt_of_memAgree_all hGX3_17' hAg18 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE18 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s17 s18 :=
    fun q hq => (hAg18 q (addge_frameP_ext q hq)).trans (hAgb17 q hq.1)
  -- Block 18 + Call 18: fe_mul(t1_1 [9], a.y, hhh [11])
  obtain ⟨nb18, s18', rb18, hAt18', hSt18', hx0_18, hx1_18, hx2_18, hU18, hAgb18⟩ :=
    addge_b18_summary good det hCode s₀ s18 hPre.spGe672 hPre.spLow hSt18 s18 hAt18 rfl
  have hx22_18' := (hU18 22 (Or.inl rfl)).trans hx22_18
  have hx23_18' := (hU18 23 (Or.inr (Or.inl rfl))).trans hx23_18
  have hx24_18' := (hU18 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24_18
  have hx25_18' := (hU18 25 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx25_18
  have hx26_18' := (hU18 26 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hx26_18
  have hA18' := addge_gejMemAt_of_memAgree hA18 hAgb18 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB18' := addge_geMemAt_of_memAgree hB18 hAgb18 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hH_18' := feMemAt_of_memAgree_all hH_18 hAgb18 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hHHH_18' := feMemAt_of_memAgree_all hHHH_18 hAgb18 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hGX3_18' := feMemAt_of_memAgree_all hGX3_18 hAgb18 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hGY0_18' := feMemAt_of_memAgree_all hGY0_18 hAgb18 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc18, s19, rc18, hAt19, hW19, ⟨t1_1, hT11_19, hCT11, hmT11⟩, hSp19, hCS19, hAg19⟩ :=
    call_fe_mul good det sites.bl83 hFe.mul s₀ s18' (addGeSlot s₀.regs.SP_EL0 9) (aPtr + 32#64) (addGeSlot s₀.regs.SP_EL0 11) a.y hhh
      (AddGeFrameP s₀.regs.SP_EL0 maxD 9) hSt18'.walk
      (addge_ptr_part_low hPre.aLow (by omega)) (addge_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addge_frameP_notDst (by omega) h hPre.stackSplit) (fun _ h => by rw [hSt18'.sp]; exact addge_frameP_notScr hPre hMulLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt18'.sp)).2.1 9 (by omega) _ _ (Or.inr (Or.inr (Or.inl rfl))) (Or.inl ⟨_, by omega, rfl⟩)).1)
      hx0_18 hx1_18 hx2_18 hA18'.2.1 hHHH_18' s18' hAt18' rfl
  rw [addge_pcAt_step] at hAt19
  have hSt19 := addGeState_step_call hSt18' hPre.spGe672 hPre.spLow hW19 hSp19 hCS19 hAg19 (addge_frameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx22_19 := (hCS19 22 (by omega) (by omega)).trans hx22_18'
  have hx23_19 := (hCS19 23 (by omega) (by omega)).trans hx23_18'
  have hx24_19 := (hCS19 24 (by omega) (by omega)).trans hx24_18'
  have hx25_19 := (hCS19 25 (by omega) (by omega)).trans hx25_18'
  have hx26_19 := (hCS19 26 (by omega) (by omega)).trans hx26_18'
  have hA19 := addge_gejMemAt_of_memAgree hA18' hAg19 (addge_frameP_ptr hPre.aLow hANotS)
  have hB19 := addge_geMemAt_of_memAgree hB18' hAg19 (addge_frameP_ptr hPre.bLow hBNotS)
  have hH_19 := feMemAt_of_memAgree_all hH_18' hAg19 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hGX3_19 := feMemAt_of_memAgree_all hGX3_18' hAg19 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hGY0_19 := feMemAt_of_memAgree_all hGY0_18' hAg19 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE19 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s17 s19 :=
    fun q hq => (hAg19 q (addge_frameP_ext q hq)).trans ((hAgb18 q hq.1).trans (hE18 q hq))
  -- Block 19 + Call 19: fe_sub(gy1 [7], gy0 [7], t1_1 [9])
  obtain ⟨nb19, s19', rb19, hAt19', hSt19', hx0_19, hx1_19, hx2_19, hU19, hAgb19⟩ :=
    addge_b19_summary good det hCode s₀ s19 hPre.spGe672 hPre.spLow hSt19 hx26_19 s19 hAt19 rfl
  have hx22_19' := (hU19 22 (Or.inl rfl)).trans hx22_19
  have hx23_19' := (hU19 23 (Or.inr (Or.inl rfl))).trans hx23_19
  have hx24_19' := (hU19 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24_19
  have hx25_19' := (hU19 25 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx25_19
  have hx26_19' := (hU19 26 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hx26_19
  have hA19' := addge_gejMemAt_of_memAgree hA19 hAgb19 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB19' := addge_geMemAt_of_memAgree hB19 hAgb19 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hH_19' := feMemAt_of_memAgree_all hH_19 hAgb19 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hGX3_19' := feMemAt_of_memAgree_all hGX3_19 hAgb19 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hGY0_19' := feMemAt_of_memAgree_all hGY0_19 hAgb19 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hT11_19' := feMemAt_of_memAgree_all hT11_19 hAgb19 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc19, s20, rc19, hAt20, hW20, ⟨gy1, hGY1_20, hCGY1, hmGY1⟩, hSp20, hCS20, hAg20⟩ :=
    call_fe_sub good det sites.bl87 hFe.sub s₀ s19' (addGeSlot s₀.regs.SP_EL0 7) (addGeSlot s₀.regs.SP_EL0 7) (addGeSlot s₀.regs.SP_EL0 9) gy0 t1_1
      (AddGeFrameP s₀.regs.SP_EL0 maxD 7) hSt19'.walk
      (addge_slot_low hPre.spGe672 hPre.spLow (by omega)) (addge_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addge_frameP_notDst (by omega) h hPre.stackSplit) (fun _ h => by rw [hSt19'.sp]; exact addge_frameP_notScr hPre hSubLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt19'.sp)).2.1 7 (by omega) _ _ (Or.inl ⟨_, by omega, rfl⟩) (Or.inl ⟨_, by omega, rfl⟩)).2)
      hx0_19 hx1_19 hx2_19 hGY0_19' hT11_19' hCGY0 hCT11 s19' hAt19' rfl
  rw [addge_pcAt_step] at hAt20
  have hSt20 := addGeState_step_call hSt19' hPre.spGe672 hPre.spLow hW20 hSp20 hCS20 hAg20 (addge_frameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx22_20 := (hCS20 22 (by omega) (by omega)).trans hx22_19'
  have hx23_20 := (hCS20 23 (by omega) (by omega)).trans hx23_19'
  have hx24_20 := (hCS20 24 (by omega) (by omega)).trans hx24_19'
  have hx25_20 := (hCS20 25 (by omega) (by omega)).trans hx25_19'
  have hx26_20 := (hCS20 26 (by omega) (by omega)).trans hx26_19'
  have hA20 := addge_gejMemAt_of_memAgree hA19' hAg20 (addge_frameP_ptr hPre.aLow hANotS)
  have hB20 := addge_geMemAt_of_memAgree hB19' hAg20 (addge_frameP_ptr hPre.bLow hBNotS)
  have hH_20 := feMemAt_of_memAgree_all hH_19' hAg20 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hGX3_20 := feMemAt_of_memAgree_all hGX3_19' hAg20 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE20 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s17 s20 :=
    fun q hq => (hAg20 q (addge_frameP_ext q hq)).trans ((hAgb19 q hq.1).trans (hE19 q hq))
  -- Block 20 + Call 20: fe_mul(gz [8], a.z, h [14])
  obtain ⟨nb20, s20', rb20, hAt20', hSt20', hx0_20, hx1_20, hx2_20, hU20, hAgb20⟩ :=
    addge_b20_summary good det hCode s₀ s20 hPre.spGe672 hPre.spLow hSt20 hx26_20 s20 hAt20 rfl
  have hx22_20' := (hU20 22 (Or.inl rfl)).trans hx22_20
  have hx23_20' := (hU20 23 (Or.inr (Or.inl rfl))).trans hx23_20
  have hx24_20' := (hU20 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24_20
  have hx25_20' := (hU20 25 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx25_20
  have hA20' := addge_gejMemAt_of_memAgree hA20 hAgb20 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB20' := addge_geMemAt_of_memAgree hB20 hAgb20 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hH_20' := feMemAt_of_memAgree_all hH_20 hAgb20 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hGX3_20' := feMemAt_of_memAgree_all hGX3_20 hAgb20 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hGY1_20' := feMemAt_of_memAgree_all hGY1_20 hAgb20 (fun _ h => addge_slot_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc20, s21, rc20, hAt21, hW21, ⟨gz, hGZ_21, hCGZ, hmGZ⟩, hSp21, hCS21, hAg21⟩ :=
    call_fe_mul good det sites.bl91 hFe.mul s₀ s20' (addGeSlot s₀.regs.SP_EL0 8) (aPtr + 64#64) (addGeSlot s₀.regs.SP_EL0 14) a.z h
      (AddGeFrameP s₀.regs.SP_EL0 maxD 8) hSt20'.walk
      (addge_ptr_part_low hPre.aLow (by omega)) (addge_slot_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addge_frameP_notDst (by omega) h hPre.stackSplit) (fun _ h => by rw [hSt20'.sp]; exact addge_frameP_notScr hPre hMulLe h)
      (fun sp hW hLR hsp => ((hPre.fePre sp hW hLR (hsp.trans hSt20'.sp)).2.1 8 (by omega) _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inl ⟨_, by omega, rfl⟩)).1)
      hx0_20 hx1_20 hx2_20 hA20'.2.2 hH_20' s20' hAt20' rfl
  rw [addge_pcAt_step] at hAt21
  have hSt21 := addGeState_step_call hSt20' hPre.spGe672 hPre.spLow hW21 hSp21 hCS21 hAg21 (addge_frameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx22_21 := (hCS21 22 (by omega) (by omega)).trans hx22_20'
  have hx23_21 := (hCS21 23 (by omega) (by omega)).trans hx23_20'
  have hx24_21 := (hCS21 24 (by omega) (by omega)).trans hx24_20'
  have hx25_21 := (hCS21 25 (by omega) (by omega)).trans hx25_20'
  have hA21 := addge_gejMemAt_of_memAgree hA20' hAg21 (addge_frameP_ptr hPre.aLow hANotS)
  have hB21 := addge_geMemAt_of_memAgree hB20' hAg21 (addge_frameP_ptr hPre.bLow hBNotS)
  have hGX3_21 := feMemAt_of_memAgree_all hGX3_20' hAg21 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hGY1_21 := feMemAt_of_memAgree_all hGY1_20' hAg21 (addge_frameP_slot hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hGen0_21 : GejMemAt s21 (addGeSlot s₀.regs.SP_EL0 6) { x := gx3, y := gy1, z := gz } :=
    ⟨hGX3_21,
     by rw [show addGeSlot s₀.regs.SP_EL0 6 + 32#64 = addGeSlot s₀.regs.SP_EL0 7 by unfold addGeSlot; bv_omega]; exact hGY1_21,
     by rw [show addGeSlot s₀.regs.SP_EL0 6 + 64#64 = addGeSlot s₀.regs.SP_EL0 8 by unfold addGeSlot; bv_omega]; exact hGZ_21⟩
  have hE21 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s17 s21 :=
    fun q hq => (hAg21 q (addge_frameP_ext q hq)).trans ((hAgb20 q hq.1).trans (hE20 q hq))
  -- Block 21 + Call 21: ct_gej_double(dbl [3..5], a)
  obtain ⟨nb21, s21', rb21, hAt21', hSt21', hx0_21, hx1_21, hU21, hAgb21⟩ :=
    addge_b21_summary good det hCode s₀ s21 hPre.spGe672 hPre.spLow hSt21 s21 hAt21 rfl
  have hx22_21' := (hU21 22 (Or.inl rfl)).trans hx22_21
  have hx23_21' := (hU21 23 (Or.inr (Or.inl rfl))).trans hx23_21
  have hx24_21' := (hU21 24 (Or.inr (Or.inr (Or.inl rfl)))).trans hx24_21
  have hx25_21' := (hU21 25 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx25_21
  have hA21' := addge_gejMemAt_of_memAgree hA21 hAgb21 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB21' := addge_geMemAt_of_memAgree hB21 hAgb21 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hGen0_21' := addge_gejMemAt_of_memAgree hGen0_21 hAgb21 (fun _ h => addge_gej_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc21, s22, rc21, hAt22, hW22, ⟨dbl, hDbl_22, hCDbl, hmDbl⟩, hSp22, hCS22, hAg22⟩ :=
    call_gej_double good det sites.bl94 hDbl s₀ s21' (addGeSlot s₀.regs.SP_EL0 3) aPtr a hCA
      (AddGeGejFrameP s₀.regs.SP_EL0 maxD 3) hSt21'.walk
      (addge_gej_low hPre.spGe672 hPre.spLow (by omega)) hPre.aLow
      (fun _ h => addge_gejFrameP_notDst (by omega) h hPre.stackSplit) (fun _ h => by rw [hSt21'.sp]; exact addge_gejFrameP_notScr hPre hDblLe h)
      (fun sp hW hLR hsp => (hPre.fePre sp hW hLR (hsp.trans hSt21'.sp)).2.2.2.1)
      hx0_21 hx1_21 hA21' s21' hAt21' rfl
  rw [addge_pcAt_step] at hAt22
  have hSt22 := addGeState_step_call hSt21' hPre.spGe672 hPre.spLow hW22 hSp22 hCS22 hAg22 (addge_gejFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx22_22 := (hCS22 22 (by omega) (by omega)).trans hx22_21'
  have hx23_22 := (hCS22 23 (by omega) (by omega)).trans hx23_21'
  have hx24_22 := (hCS22 24 (by omega) (by omega)).trans hx24_21'
  have hx25_22 := (hCS22 25 (by omega) (by omega)).trans hx25_21'
  have hA22 := addge_gejMemAt_of_memAgree hA21' hAg22 (addge_gejFrameP_ptr hPre.aLow hANotS)
  have hB22 := addge_geMemAt_of_memAgree hB21' hAg22 (addge_gejFrameP_ptr hPre.bLow hBNotS)
  have hGen0_22 := addge_gejMemAt_of_memAgree hGen0_21' hAg22 (addge_gejFrameP_gej hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega))
  have hE22 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s17 s22 :=
    fun q hq => (hAg22 q (addge_gejFrameP_ext q hq)).trans ((hAgb21 q hq.1).trans (hE21 q hq))
  exact ⟨nb17 + nc17 + nb18 + nc18 + nb19 + nc19 + nb20 + nc20 + nb21 + nc21, s22,
    (((((((((rb17.append rc17).append rb18).append rc18).append rb19).append rc19).append rb20).append rc20).append rb21).append rc21),
    hAt22, hSt22, hA22, hB22, hx22_22, hx23_22, hx24_22, hx25_22,
    ⟨gy0, t1_1, gy1, gz, dbl, hmGY0, hmT11, hCGY1, hmGY1, hCGZ, hmGZ, hGen0_22, hDbl_22, hCDbl, hmDbl⟩, hE22⟩

/-! ### Phase 5 (`95 → 120`): Three `ct_gej_cmov` Calls (`dbl`, `b_j`, `a`) -/

private theorem addge_phase5 {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr bPtr gejDoublePC gejCmovPC a_inf b_inf h_zero r_zero : BitVec 64}
    {addrs : FeAddrs} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : GejAddGeSites E base addrs gejDoublePC gejCmovPC)
    (hCmov : GejCmovCalleeContract E gejCmovPC cmovStack cmovPre)
    (s₀ s22 : State) (a : GejVal) (b : GeVal) (gen0 dbl : GejVal)
    (hPre : GejAddGePre E stacks pres dblStack cmovStack dblPre cmovPre rPtr aPtr bPtr s₀)
    (hSt22 : AddGeState s₀ rPtr aPtr bPtr s22)
    (hA22 : GejMemAt s22 aPtr a) (hB22 : GeMemAt s22 bPtr b)
    (hGen0_22 : GejMemAt s22 (addGeSlot s₀.regs.SP_EL0 6) gen0)
    (hDbl_22  : GejMemAt s22 (addGeSlot s₀.regs.SP_EL0 3) dbl)
    (ha01 : a_inf = 0#64 ∨ a_inf = 1#64) (hb01 : b_inf = 0#64 ∨ b_inf = 1#64)
    (hh01 : h_zero = 0#64 ∨ h_zero = 1#64) (hr01 : r_zero = 0#64 ∨ r_zero = 1#64)
    (hx22 : gprAt s22 22 = b_inf) (hx23 : gprAt s22 23 = a_inf)
    (hx24 : gprAt s22 24 = h_zero) (hx25 : gprAt s22 25 = r_zero) :
    Contract E (pcAt base 95) (pcAt base 120) (fun s => s = s22)
      (fun t => AddGeState s₀ rPtr aPtr bPtr t ∧
        GejMemAt t (addGeSlot s₀.regs.SP_EL0 6)
          (gejCmovVal (gejCmovVal (gejCmovVal gen0 dbl (h_zero &&& r_zero &&& (1#64 - a_inf) &&& (1#64 - b_inf)))
            { x := b.x, y := b.y, z := { d0 := 1#64 - b_inf, d1 := 0#64, d2 := 0#64, d3 := 0#64 } } a_inf) a b_inf) ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + gejAddGeCalleeStack stacks dblStack cmovStack) q) s22 t) := by
  intro s hAt heq; subst s
  let maxD := gejAddGeCalleeStack stacks dblStack cmovStack
  have hCmovLe : cmovStack ≤ maxD := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
  have hANotS : ∀ q, InRange aPtr 96 q → ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q :=
    fun _ hq => addge_ptr_notStack hPre hPre.aDisjFrame hPre.aDisjScratch hPre.aLow hq
  have hBNotS : ∀ q, InRange bPtr 72 q → ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q :=
    fun _ hq => addge_ptr_notStack hPre hPre.bDisjFrame hPre.bDisjScratch hPre.bLow hq
  -- Block 22 + Call 22: ct_gej_cmov(gen [6], dbl [3], is_dbl)
  obtain ⟨nb22, s22', rb22, hAt22', hSt22', hx0_22, hx1_22, hx2_22, hx22_22', hx23_22', hx24_22', hAgb22⟩ :=
    addge_b22_summary good det hCode s₀ s22 hPre.spGe672 hPre.spLow hSt22 ha01 hb01 hh01 hr01 hx22 hx23 hx24 hx25 s22 hAt rfl
  have hA22' := addge_gejMemAt_of_memAgree hA22 hAgb22 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hB22' := addge_geMemAt_of_memAgree hB22 hAgb22 (fun _ h => untagged_of_inRange hPre.bLow h)
  have hGen0_22' := addge_gejMemAt_of_memAgree hGen0_22 hAgb22 (fun _ h => addge_gej_untagged hPre.spGe672 hPre.spLow (by omega) h)
  have hDbl_22'  := addge_gejMemAt_of_memAgree hDbl_22  hAgb22 (fun _ h => addge_gej_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc22, s23, rc22, hAt23, hW23, hGen1_23, hSp23, hCS23, hAg23⟩ :=
    call_gej_cmov good det sites.bl101 hCmov s₀ s22' (addGeSlot s₀.regs.SP_EL0 6) (addGeSlot s₀.regs.SP_EL0 3)
      (h_zero &&& r_zero &&& (1#64 - a_inf) &&& (1#64 - b_inf)) gen0 dbl
      (AddGeGejFrameP s₀.regs.SP_EL0 maxD 6) hSt22'.walk
      (addge_gej_low hPre.spGe672 hPre.spLow (by omega)) (addge_gej_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addge_gejFrameP_notDst (by omega) h hPre.stackSplit) (fun _ h => by rw [hSt22'.sp]; exact addge_gejFrameP_notScr hPre hCmovLe h)
      (fun sp hW hLR hsp => (hPre.fePre sp hW hLR (hsp.trans hSt22'.sp)).2.2.2.2.1)
      hx0_22 hx1_22 hx2_22 hGen0_22' hDbl_22' s22' hAt22' rfl
  rw [addge_pcAt_step] at hAt23
  have hSt23 := addGeState_step_call hSt22' hPre.spGe672 hPre.spLow hW23 hSp23 hCS23 hAg23 (addge_gejFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx22_23 := (hCS23 22 (by omega) (by omega)).trans hx22_22'
  have hx23_23 := (hCS23 23 (by omega) (by omega)).trans hx23_22'
  have hx24_23 := (hCS23 24 (by omega) (by omega)).trans hx24_22'
  have hA23 := addge_gejMemAt_of_memAgree hA22' hAg23 (addge_gejFrameP_ptr hPre.aLow hANotS)
  have hB23 := addge_geMemAt_of_memAgree hB22' hAg23 (addge_gejFrameP_ptr hPre.bLow hBNotS)
  have hE23 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s22 s23 :=
    fun q hq => (hAg23 q (addge_gejFrameP_ext q hq)).trans (hAgb22 q hq.1)
  -- Block 23 + Call 23: build b_j in [0..2], ct_gej_cmov(gen [6], b_j [0], a_inf)
  obtain ⟨nb23, s23', rb23, hAt23', hSt23', hBj_23', hx0_23, hx1_23, hx2_23, hx22_23', hAgb23⟩ :=
    addge_b23_summary good det hCode s₀ s23 b hPre hSt23 hB23 hx22_23 hx23_23 hx24_23 s23 hAt23 rfl
  have hA23' := addge_gejMemAt_of_memAgree hA23 hAgb23 (fun q hq => ⟨untagged_of_inRange hPre.aLow hq, fun h0 => hPre.aDisjFrame q hq (addge_gej_inFrame _ (by omega) h0)⟩)
  have hGen1_23' := addge_gejMemAt_of_memAgree hGen1_23 hAgb23 (fun q hq => ⟨addge_gej_untagged hPre.spGe672 hPre.spLow (by omega) hq, fun h0 => addge_gej_disj_gej hPre.spGe672 hPre.spLow (by omega) (by omega) (by omega) q hq h0⟩)
  obtain ⟨nc23, s24, rc23, hAt24, hW24, hGen2_24, hSp24, hCS24, hAg24⟩ :=
    call_gej_cmov good det sites.bl115 hCmov s₀ s23' (addGeSlot s₀.regs.SP_EL0 6) (addGeSlot s₀.regs.SP_EL0 0) a_inf _ _
      (AddGeGejFrameP s₀.regs.SP_EL0 maxD 6) hSt23'.walk
      (addge_gej_low hPre.spGe672 hPre.spLow (by omega)) (addge_gej_low hPre.spGe672 hPre.spLow (by omega))
      (fun _ h => addge_gejFrameP_notDst (by omega) h hPre.stackSplit) (fun _ h => by rw [hSt23'.sp]; exact addge_gejFrameP_notScr hPre hCmovLe h)
      (fun sp hW hLR hsp => (hPre.fePre sp hW hLR (hsp.trans hSt23'.sp)).2.2.2.2.2.1)
      hx0_23 hx1_23 hx2_23 hGen1_23' hBj_23' s23' hAt23' rfl
  rw [addge_pcAt_step] at hAt24
  have hSt24 := addGeState_step_call hSt23' hPre.spGe672 hPre.spLow hW24 hSp24 hCS24 hAg24 (addge_gejFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hx22_24 := (hCS24 22 (by omega) (by omega)).trans hx22_23'
  have hA24 := addge_gejMemAt_of_memAgree hA23' hAg24 (addge_gejFrameP_ptr hPre.aLow hANotS)
  have hE24 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s22 s24 :=
    fun q hq => (hAg24 q (addge_gejFrameP_ext q hq)).trans ((hAgb23 q ⟨hq.1, fun h0 => hq.2 (hPre.stackSplit q (addge_gej_inFrame _ (by omega) h0))⟩).trans (hE23 q hq))
  -- Block 24 + Call 24: ct_gej_cmov(gen [6], a, b_inf)
  obtain ⟨nb24, s24', rb24, hAt24', hSt24', hx0_24, hx1_24, hx2_24, _, hAgb24⟩ :=
    addge_b24_summary good det hCode s₀ s24 hPre.spGe672 hPre.spLow hSt24 hx22_24 s24 hAt24 rfl
  have hA24' := addge_gejMemAt_of_memAgree hA24 hAgb24 (fun _ h => untagged_of_inRange hPre.aLow h)
  have hGen2_24' := addge_gejMemAt_of_memAgree hGen2_24 hAgb24 (fun _ h => addge_gej_untagged hPre.spGe672 hPre.spLow (by omega) h)
  obtain ⟨nc24, s25, rc24, hAt25, hW25, hGen3_25, hSp25, hCS25, hAg25⟩ :=
    call_gej_cmov good det sites.bl119 hCmov s₀ s24' (addGeSlot s₀.regs.SP_EL0 6) aPtr b_inf _ a
      (AddGeGejFrameP s₀.regs.SP_EL0 maxD 6) hSt24'.walk
      (addge_gej_low hPre.spGe672 hPre.spLow (by omega)) hPre.aLow
      (fun _ h => addge_gejFrameP_notDst (by omega) h hPre.stackSplit) (fun _ h => by rw [hSt24'.sp]; exact addge_gejFrameP_notScr hPre hCmovLe h)
      (fun sp hW hLR hsp => (hPre.fePre sp hW hLR (hsp.trans hSt24'.sp)).2.2.2.2.2.2)
      hx0_24 hx1_24 hx2_24 hGen2_24' hA24' s24' hAt24' rfl
  rw [addge_pcAt_step] at hAt25
  have hSt25 := addGeState_step_call hSt24' hPre.spGe672 hPre.spLow hW25 hSp25 hCS25 hAg25 (addge_gejFrameP_save hPre.spGe672 hPre.spLow (by omega))
  have hE25 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (672 + maxD) q) s22 s25 :=
    fun q hq => (hAg25 q (addge_gejFrameP_ext q hq)).trans ((hAgb24 q hq.1).trans (hE24 q hq))
  exact ⟨nb22 + nc22 + nb23 + nc23 + nb24 + nc24, s25,
    (((((rb22.append rc22).append rb23).append rc23).append rb24).append rc24),
    hAt25, hSt25, hGen3_25, hE25⟩

/-! ## Main Theorem: `ct_gej_add_ge_contract` -/

/-- Binary→math functional correctness of `ct_gej_add_ge` (140 words):
links `CtGejAddGeBlocks.block0..block25`, 21 `FeCallees` calls, 1 `ct_gej_double`,
and 3 `ct_gej_cmov` calls into `GejAddGeContract` via `ctGejAddGe_chain`. -/
theorem ct_gej_add_ge_contract {E : Env} [FL : FieldLaw Fp] (hc : FpCompat FL)
    (good : E.Safe) (det : CodeDet E.code)
    {base gejDoublePC gejCmovPC : BitVec 64}
    {addrs : FeAddrs} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (hRetCode : E.code (pcAt base 139) 0xd65f03c0#32)
    (sites : GejAddGeSites E base addrs gejDoublePC gejCmovPC)
    (hFe : FeCallees E addrs stacks pres)
    (hDbl : GejDoubleCalleeContract E gejDoublePC dblStack dblPre)
    (hCmov : GejCmovCalleeContract E gejCmovPC cmovStack cmovPre) :
    GejAddGeContract E (pcAt base 0) (672 + gejAddGeCalleeStack stacks dblStack cmovStack)
      (GejAddGePre E stacks pres dblStack cmovStack dblPre cmovPre) := by
  intro s₀ retPC rPtr aPtr bPtr a b P hCA hCB hP_unt hP_r hP_scr s hAt ⟨heq, hPre, hg0, hg1, hg2, hg30, hGejA, hGeB⟩
  subst s
  obtain ⟨n1, s4, r1, hAt4, hSt4, hA4, hB4,
          ⟨z1z1, u2, s2_0, s2, hmZ11, hU2_4, hCU2, hmU2, hmS20, hS2_4, hCS2, hmS2⟩, hE1⟩ :=
    addge_phase1 good det hCode sites hFe s₀ a b hPre hg0 hg1 hg2 hGejA hGeB s₀ hAt rfl
  obtain ⟨n2, s9, r2, hAt9, hSt9, hA9, hB9,
          ⟨h, rr, hH_9, hmH, hRR_9, hmRR, hx22, hx23, hx24, hx0⟩, hE2⟩ :=
    addge_phase2 good det hCode sites hFe s₀ s4 a b hCA u2 s2 hCU2 hCS2 hPre hSt4 hA4 hB4 hU2_4 hS2_4 s4 hAt4 rfl
  obtain ⟨n3, s17, r3, hAt17, hSt17, hA17, hB17, hH_17, hRR_17, hx22_3, hx23_3, hx24_3, hx25_3, hx26_3,
          ⟨hh, hhh, v, gx0, gx1, gx2, gx3, t1_0, hmHH, hHHH_17, hmHHH, hmV, hmGX0, hmGX1, hmGX2, hGX3_17, _hCGX3, hmGX3, hT10_17, hmT10⟩, hE3⟩ :=
    addge_phase3 good det hCode sites hFe s₀ s9 a b h rr hPre hSt9 hA9 hB9 hH_9 hRR_9 hx22 hx23 hx24 hx0 s9 hAt9 rfl
  obtain ⟨n4, s22, r4, hAt22, hSt22, hA22, hB22, hx22_4, hx23_4, hx24_4, hx25_4,
          ⟨gy0, t1_1, gy1, gz, dbl, hmGY0, hmT11, hCGY1, hmGY1, hCGZ, hmGZ, hGen0_22, hDbl_22, hCDbl, hmDbl⟩, hE4⟩ :=
    addge_phase4 good det hCode sites hFe hDbl s₀ s17 a b hCA h rr hhh gx3 t1_0 _hCGX3 hPre hSt17 hA17 hB17 hH_17 hRR_17 hHHH_17 hGX3_17 hT10_17 hx22_3 hx23_3 hx24_3 hx25_3 hx26_3 s17 hAt17 rfl
  obtain ⟨n5, s25, r5, hAt25, hSt25, hRes25, hE5⟩ :=
    addge_phase5 good det hCode sites hCmov s₀ s22 a b { x := gx3, y := gy1, z := gz } dbl hPre hSt22 hA22 hB22 hGen0_22 hDbl_22
      (bit01_ite _) (bit01_and1 _) (bit01_ite _) (bit01_ite _) hx22_4 hx23_4 hx24_4 hx25_4 s22 hAt22 rfl
  obtain ⟨n6, t, r6, hAtRet, hGejR, hCS, hAgRet⟩ :=
    addge_b25_ret_summary good det hCode hRetCode s₀ s25 _ hPre hg30 hSt25 hRes25 s25 hAt25 rfl
  refine ⟨n1 + n2 + n3 + n4 + n5 + n6, t,
    (((((r1.append r2).append r3).append r4).append r5).append r6),
    hAtRet, ⟨_, hGejR, ?_, ?_⟩, hCS, ?_⟩
  · exact gejCanonical_cmov (gejCanonical_cmov (gejCanonical_cmov ⟨_hCGX3, hCGY1, hCGZ⟩ hCDbl) (gejCanonical_bj hCB)) hCA
  · exact ctGejAddGe_chain hc a b z1z1 u2 s2_0 s2 h rr hh hhh v
      gx0 gx1 gx2 gx3 t1_0 gy0 t1_1 gy1 gz dbl
      hmZ11 hmU2 hmS20 hmS2 hmH hmRR hmHH hmHHH hmV
      hmGX0 hmGX1 hmGX2 hmGX3 hmT10 hmGY0 hmT11 hmGY1 hmGZ hmDbl
  · intro q hq
    have hu := hP_unt q hq
    have hns : ¬ InStackScratch s₀.regs.SP_EL0 (672 + gejAddGeCalleeStack stacks dblStack cmovStack) q := hP_scr q hq
    exact (hAgRet q ⟨hu, hP_r q hq⟩).trans
      ((hE5 q ⟨hu, hns⟩).trans ((hE4 q ⟨hu, hns⟩).trans ((hE3 q ⟨hu, hns⟩).trans
        ((hE2 q ⟨hu, hns⟩).trans (hE1 q ⟨hu, hns⟩)))))

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
