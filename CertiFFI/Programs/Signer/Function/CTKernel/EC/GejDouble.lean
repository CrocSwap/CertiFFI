/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Values
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.BlockGlue
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtGejDoubleBlocks

/-!
# Binary→Math Functional Proof: `ct_gej_double` (94 words)

Proves that the compiled AArch64 code of `ct_gej_double` (`CtGejDoubleBlocks.block0..block19`,
19 linked `bl` sites to `FeCallees` (`mul`×3, `sqr`×4, `add`×8, `sub`×4), 96-byte struct copy
to `rPtr` in block 19, and `ret` at index 93) inhabits `GejDoubleCalleeContract` (supporting
both disjoint `rPtr`/`aPtr` and in-place `rPtr = aPtr`) with stack depth
`224 + gejDoubleFeStack stacks`.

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
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtGejDouble
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtGejDoubleBlocks
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser

set_option autoImplicit false
set_option maxHeartbeats 1500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-! ## Entry Precondition, Linked Sites, & 224-Byte Frame Layout -/

/-- The 7 32-byte slots inside `[sp0 - 224, sp0)`:
0=`z3`, 1=`y3`, 2=`x3`, 3=`t3`, 4=`t2`, 5=`t1`, 6=saved `(x29,x30,x20,x19)`. -/
def dblSlot (sp0 : BitVec 64) (k : Nat) : BitVec 64 :=
  sp0 - 224#64 + BitVec.ofNat 64 (32 * k)

/-- Linked `bl` call sites of `ct_gej_double` (19 FE calls). -/
structure GejDoubleSites (E : Env) (base : BitVec 64) (addrs : FeAddrs) where
  bl9  : BlSite E (pcAt base 9)  addrs.mul
  bl13 : BlSite E (pcAt base 13) addrs.add
  bl16 : BlSite E (pcAt base 16) addrs.sqr
  bl20 : BlSite E (pcAt base 20) addrs.mul
  bl24 : BlSite E (pcAt base 24) addrs.add
  bl28 : BlSite E (pcAt base 28) addrs.add
  bl31 : BlSite E (pcAt base 31) addrs.sqr
  bl35 : BlSite E (pcAt base 35) addrs.add
  bl39 : BlSite E (pcAt base 39) addrs.add
  bl42 : BlSite E (pcAt base 42) addrs.sqr
  bl46 : BlSite E (pcAt base 46) addrs.sub
  bl50 : BlSite E (pcAt base 50) addrs.sub
  bl54 : BlSite E (pcAt base 54) addrs.sub
  bl58 : BlSite E (pcAt base 58) addrs.mul
  bl61 : BlSite E (pcAt base 61) addrs.sqr
  bl65 : BlSite E (pcAt base 65) addrs.add
  bl69 : BlSite E (pcAt base 69) addrs.add
  bl73 : BlSite E (pcAt base 73) addrs.add
  bl77 : BlSite E (pcAt base 77) addrs.sub

/-- Saved callee-save slots in `[sp0 - 32, sp0)` (`dblSlot sp0 6`). -/
def DblFrame224Saved (s : State) (sp0 x29 x30 x20 x19 : BitVec 64) : Prop :=
  (∀ j < 16, el0ReadByte? s (sp0 - 32#64 + BitVec.ofNat 64 j) =
    some ((IsaWitness.Release.Export.SvebM1b.pair16 x29 x30).extractLsb' (8 * j) 8)) ∧
  (∀ j < 16, el0ReadByte? s (sp0 - 16#64 + BitVec.ofNat 64 j) =
    some ((IsaWitness.Release.Export.SvebM1b.pair16 x20 x19).extractLsb' (8 * j) 8))

/-- Maximum FE callee stack depth across `mul`, `sqr`, `add`, `sub`. -/
def gejDoubleFeStack (stacks : FeStacks) : Nat :=
  max stacks.mul (max stacks.sqr (max stacks.add stacks.sub))

/-- Total-correctness entry precondition for `ct_gej_double` (`224 + gejDoubleFeStack` bytes).
Supports both disjoint `rPtr`/`aPtr` and in-place `rPtr = aPtr`. -/
structure GejDoublePre (E : Env) (stacks : FeStacks) (pres : FePres)
    (rPtr aPtr : BitVec 64) (s₀ : State) : Prop where
  sp224Align : ((s₀.regs.SP_EL0 - 224#64) != ArmFull.Functions.Align_bits (s₀.regs.SP_EL0 - 224#64) 16) = false
  spGe224 : 224 ≤ s₀.regs.SP_EL0.toNat
  spLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55
  wrSave20 : WriteNormalOK E s₀ (s₀.regs.SP_EL0 - 16#64) 16
  alSave20 : Mem.Store.isAligned (s₀.regs.SP_EL0 - 16#64) 8 = true
  wrSave29 : WriteNormalOK E s₀ (s₀.regs.SP_EL0 - 32#64) 16
  alSave29 : Mem.Store.isAligned (s₀.regs.SP_EL0 - 32#64) 8 = true
  frameNormal : ∀ j < 224,
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀)
      (s₀.regs.SP_EL0 - 224#64 + BitVec.ofNat 64 j)
  rLow : rPtr.toNat + 96 ≤ 2 ^ 55
  aLow : aPtr.toNat + 96 ≤ 2 ^ 55
  rWr : ∀ k < 6, WriteNormalOK E s₀ (rPtr + BitVec.ofNat 64 (16 * k)) 16
  rAl : ∀ k < 6, Mem.Store.isAligned (rPtr + BitVec.ofNat 64 (16 * k)) 8 = true
  rDisjFrame : DisjointRange rPtr 96 (s₀.regs.SP_EL0 - 224#64) 224
  aDisjFrame : DisjointRange aPtr 96 (s₀.regs.SP_EL0 - 224#64) 224
  aDisjScratch : ∀ d ≤ gejDoubleFeStack stacks,
    DisjointRange aPtr 96 (s₀.regs.SP_EL0 - 224#64 - BitVec.ofNat 64 d) d
  frameDisjScratch : ∀ d ≤ gejDoubleFeStack stacks,
    DisjointRange (s₀.regs.SP_EL0 - 224#64) 224 (s₀.regs.SP_EL0 - 224#64 - BitVec.ofNat 64 d) d
  fePreMul : ∀ s, Walks (seeReset s₀) (seeReset s) → (∃ w, E.code (gprAt s 30) w) →
    s.regs.SP_EL0 = s₀.regs.SP_EL0 - 224#64 →
    ∀ k < 6, ∀ x y,
      ((∃ m < 6, x = dblSlot s₀.regs.SP_EL0 m) ∨ x = aPtr ∨ x = aPtr + 32#64 ∨ x = aPtr + 64#64) →
      ((∃ m < 6, y = dblSlot s₀.regs.SP_EL0 m) ∨ y = aPtr ∨ y = aPtr + 32#64 ∨ y = aPtr + 64#64) →
      pres.mul (dblSlot s₀.regs.SP_EL0 k) x y s
  fePreSqr : ∀ s, Walks (seeReset s₀) (seeReset s) → (∃ w, E.code (gprAt s 30) w) →
    s.regs.SP_EL0 = s₀.regs.SP_EL0 - 224#64 →
    ∀ k < 6, ∀ x,
      ((∃ m < 6, x = dblSlot s₀.regs.SP_EL0 m) ∨ x = aPtr ∨ x = aPtr + 32#64 ∨ x = aPtr + 64#64) →
      pres.sqr (dblSlot s₀.regs.SP_EL0 k) x s
  fePreAdd : ∀ s, Walks (seeReset s₀) (seeReset s) → (∃ w, E.code (gprAt s 30) w) →
    s.regs.SP_EL0 = s₀.regs.SP_EL0 - 224#64 →
    ∀ k < 6, ∀ x y,
      ((∃ m < 6, x = dblSlot s₀.regs.SP_EL0 m) ∨ x = aPtr ∨ x = aPtr + 32#64 ∨ x = aPtr + 64#64) →
      ((∃ m < 6, y = dblSlot s₀.regs.SP_EL0 m) ∨ y = aPtr ∨ y = aPtr + 32#64 ∨ y = aPtr + 64#64) →
      pres.add (dblSlot s₀.regs.SP_EL0 k) x y s
  fePreSub : ∀ s, Walks (seeReset s₀) (seeReset s) → (∃ w, E.code (gprAt s 30) w) →
    s.regs.SP_EL0 = s₀.regs.SP_EL0 - 224#64 →
    ∀ k < 6, ∀ x y,
      ((∃ m < 6, x = dblSlot s₀.regs.SP_EL0 m) ∨ x = aPtr ∨ x = aPtr + 32#64 ∨ x = aPtr + 64#64) →
      ((∃ m < 6, y = dblSlot s₀.regs.SP_EL0 m) ∨ y = aPtr ∨ y = aPtr + 32#64 ∨ y = aPtr + 64#64) →
      pres.sub (dblSlot s₀.regs.SP_EL0 k) x y s
  retMapped : ∃ retW, E.code (gprAt s₀ 30) retW
  stackSplit : ∀ va, InRange (s₀.regs.SP_EL0 - 224#64) 224 va →
    InStackScratch s₀.regs.SP_EL0 (224 + gejDoubleFeStack stacks) va
  scratchSplit : ∀ d ≤ gejDoubleFeStack stacks, ∀ va,
    InStackScratch (s₀.regs.SP_EL0 - 224#64) d va →
    InStackScratch s₀.regs.SP_EL0 (224 + gejDoubleFeStack stacks) va

/-! ## Top-Level BitVec & Slot Arithmetic Helpers (Zero Inline `bv_omega`!) -/

private theorem dbl_pcAt_step (base : BitVec 64) (i : Nat) :
    pcAt base i + 4#64 = pcAt base (i + 1) := by
  unfold pcAt; rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem dbl_slot_0 (sp0 : BitVec 64) : dblSlot sp0 0 = sp0 - 224#64 := by unfold dblSlot; bv_omega
private theorem dbl_slot_1 (sp0 : BitVec 64) : dblSlot sp0 1 = sp0 - 192#64 := by unfold dblSlot; bv_omega
private theorem dbl_slot_2 (sp0 : BitVec 64) : dblSlot sp0 2 = sp0 - 160#64 := by unfold dblSlot; bv_omega
private theorem dbl_slot_3 (sp0 : BitVec 64) : dblSlot sp0 3 = sp0 - 128#64 := by unfold dblSlot; bv_omega
private theorem dbl_slot_4 (sp0 : BitVec 64) : dblSlot sp0 4 = sp0 - 96#64  := by unfold dblSlot; bv_omega
private theorem dbl_slot_5 (sp0 : BitVec 64) : dblSlot sp0 5 = sp0 - 64#64  := by unfold dblSlot; bv_omega
private theorem dbl_slot_6 (sp0 : BitVec 64) : dblSlot sp0 6 = sp0 - 32#64  := by unfold dblSlot; bv_omega

private theorem dbl_sp_add0   (sp0 : BitVec 64) : sp0 - 224#64 + BitVec.ofNat 64 (0 : BitVec 12).toNat   = dblSlot sp0 0 := by unfold dblSlot; bv_omega
private theorem dbl_sp_add32  (sp0 : BitVec 64) : sp0 - 224#64 + 32#64  = dblSlot sp0 1 := by unfold dblSlot; bv_omega
private theorem dbl_sp_add64  (sp0 : BitVec 64) : sp0 - 224#64 + 64#64  = dblSlot sp0 2 := by unfold dblSlot; bv_omega
private theorem dbl_sp_add96  (sp0 : BitVec 64) : sp0 - 224#64 + 96#64  = dblSlot sp0 3 := by unfold dblSlot; bv_omega
private theorem dbl_sp_add192 (sp0 : BitVec 64) : sp0 - 224#64 + 192#64 = sp0 - 32#64   := by bv_omega
private theorem dbl_sp_add192' (sp0 : BitVec 64) : sp0 - 224#64 + BitVec.ofNat 64 (192 : BitVec 12).toNat = sp0 - 32#64 := by bv_omega
private theorem dbl_sp_add208 (sp0 : BitVec 64) : sp0 - 224#64 + 208#64 = sp0 - 16#64   := by bv_omega
private theorem dbl_fp_sub32  (sp0 : BitVec 64) : sp0 - 32#64 - 32#64   = dblSlot sp0 5 := by unfold dblSlot; bv_omega
private theorem dbl_fp_sub64  (sp0 : BitVec 64) : sp0 - 32#64 - 64#64   = dblSlot sp0 4 := by unfold dblSlot; bv_omega
private theorem dbl_s32_add16 (sp0 : BitVec 64) : sp0 - 32#64 + 16#64   = sp0 - 16#64   := by bv_omega
private theorem dbl_slot0_16  (sp0 : BitVec 64) : sp0 - 224#64 + 0#64 + 16#64  = sp0 - 224#64 + 16#64 := by bv_omega
private theorem dbl_slot1_16  (sp0 : BitVec 64) : sp0 - 224#64 + 32#64 + 16#64 = sp0 - 224#64 + 48#64 := by bv_omega
private theorem dbl_slot2_16  (sp0 : BitVec 64) : sp0 - 224#64 + 64#64 + 16#64 = sp0 - 224#64 + 80#64 := by bv_omega
private theorem dbl_r32_16    (r : BitVec 64)   : r + 32#64 + 16#64 = r + 48#64 := by bv_omega
private theorem dbl_r64_16    (r : BitVec 64)   : r + 64#64 + 16#64 = r + 80#64 := by bv_omega
private theorem dbl_sp_restore (sp0 : BitVec 64) : sp0 - 224#64 + BitVec.ofNat 64 (224 : BitVec 12).toNat = sp0 := by bv_omega

private theorem dbl_slot_inFrame (sp0 : BitVec 64) {k : Nat} (hk : k < 7) {q : BitVec 64}
    (hq : InRange (dblSlot sp0 k) 32 q) : InRange (sp0 - 224#64) 224 q :=
  inRange_sub (off := 32 * k) (len := 32) (total := 224) (by omega) hq

private theorem dbl_slot_disj {sp0 : BitVec 64} (hGe : 224 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    {k1 k2 : Nat} (hk1 : k1 < 7) (hk2 : k2 < 7) (hne : k1 ≠ k2) :
    DisjointRange (dblSlot sp0 k1) 32 (dblSlot sp0 k2) 32 := by
  have hFrLow : (sp0 - 224#64).toNat + 224 ≤ 2 ^ 55 := by rw [sp_sub_toNat hGe]; omega
  exact range_sub_disj hFrLow (off1 := 32 * k1) (len1 := 32) (off2 := 32 * k2) (len2 := 32)
    (by omega) (by omega) (by omega)

private theorem dbl_slot_low {sp0 : BitVec 64} (hGe : 224 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    {k : Nat} (hk : k < 7) : (dblSlot sp0 k).toNat + 32 ≤ 2 ^ 55 := by
  unfold dblSlot
  have hsub := sp_sub_toNat hGe
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hsub]
  have hlt : 32 * k < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

private theorem dbl_slot_untagged {sp0 : BitVec 64} (hGe : 224 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    {k : Nat} (hk : k < 7) {va : BitVec 64} (h : InRange (dblSlot sp0 k) 32 va) : Untagged va :=
  untagged_of_inRange (dbl_slot_low hGe hLow hk) h

/-! ## Compact Frame Invariant `DblState` Across All 19 Calls -/

/-- Invariant threaded across all 19 FE calls in `ct_gej_double`:
holds `Walks`, `SP = sp0 - 224`, `x19 = rPtr`, `x20 = aPtr`, `x29 = sp0 - 32`,
callee-saved `x21..x28`, saved `(x29,x30,x20,x19)`, and untouched memory outside frame+scratch. -/
structure DblState (s₀ : State) (rPtr aPtr : BitVec 64) (maxD : Nat) (s : State) : Prop where
  walk : Walks (seeReset s₀) (seeReset s)
  sp : s.regs.SP_EL0 = s₀.regs.SP_EL0 - 224#64
  x19 : gprAt s 19 = rPtr
  x20 : gprAt s 20 = aPtr
  x29 : gprAt s 29 = s₀.regs.SP_EL0 - 32#64
  cs : ∀ i, 21 ≤ i → i ≤ 28 → gprAt s i = gprAt s₀ i
  frame : DblFrame224Saved s s₀.regs.SP_EL0 (gprAt s₀ 29) (gprAt s₀ 30) (gprAt s₀ 20) (gprAt s₀ 19)
  out : MemAgreeOn (fun q => Untagged q ∧ ¬ InRange (s₀.regs.SP_EL0 - 224#64) 224 q ∧
    ∀ d ≤ maxD, ¬ InStackScratch (s₀.regs.SP_EL0 - 224#64) d q) s₀ s

private theorem dblState_a {E : Env} {stacks : FeStacks} {pres : FePres}
    {rPtr aPtr : BitVec 64} {s₀ s : State} {a : GejVal}
    (hPre : GejDoublePre E stacks pres rPtr aPtr s₀) (hA : GejMemAt s₀ aPtr a)
    (hSt : DblState s₀ rPtr aPtr (gejDoubleFeStack stacks) s) :
    FeMemAt s aPtr a.x ∧ FeMemAt s (aPtr + 32#64) a.y ∧ FeMemAt s (aPtr + 64#64) a.z := by
  have hUnt := fun va (h : InRange aPtr 96 va) => untagged_of_inRange hPre.aLow h
  refine ⟨feMemAt_of_memAgree_all hA.1 hSt.out (fun va h => ?_),
          feMemAt_of_memAgree_all hA.2.1 hSt.out (fun va h => ?_),
          feMemAt_of_memAgree_all hA.2.2 hSt.out (fun va h => ?_)⟩
  · have h96 : InRange aPtr 96 va := inRange_sub (off := 0) (len := 32) (total := 96) (by omega) (by simpa using h)
    exact ⟨hUnt va h96, hPre.aDisjFrame va h96, fun d hd => hPre.aDisjScratch d hd va h96⟩
  · have h96 : InRange aPtr 96 va := inRange_sub (off := 32) (len := 32) (total := 96) (by omega) h
    exact ⟨hUnt va h96, hPre.aDisjFrame va h96, fun d hd => hPre.aDisjScratch d hd va h96⟩
  · have h96 : InRange aPtr 96 va := inRange_sub (off := 64) (len := 32) (total := 96) (by omega) h
    exact ⟨hUnt va h96, hPre.aDisjFrame va h96, fun d hd => hPre.aDisjScratch d hd va h96⟩

private theorem dblState_step_reg {s₀ s t : State} {rPtr aPtr : BitVec 64} {maxD : Nat}
    (hSt : DblState s₀ rPtr aPtr maxD s)
    (hGe : 224 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hW : Walks (seeReset s₀) (seeReset t)) (hsp : t.regs.SP_EL0 = s.regs.SP_EL0)
    (hcs : ∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i)
    (hAg : MemAgreeOn (fun q => Untagged q) s t) :
    DblState s₀ rPtr aPtr maxD t := by
  have hUnt6 := fun va (h : InRange (dblSlot s₀.regs.SP_EL0 6) 32 va) => dbl_slot_untagged hGe hLow (by omega) h
  refine ⟨hW, hsp.trans hSt.sp, (hcs 19 (by omega) (by omega)).trans hSt.x19,
    (hcs 20 (by omega) (by omega)).trans hSt.x20, (hcs 29 (by omega) (by omega)).trans hSt.x29,
    fun i h1 h2 => (hcs i (by omega) (by omega)).trans (hSt.cs i h1 h2), ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    have hu : Untagged (s₀.regs.SP_EL0 - 32#64 + BitVec.ofNat 64 j) :=
      hUnt6 _ (by rw [dbl_slot_6]; exact ⟨j, by omega, rfl⟩)
    rw [hAg _ hu]; exact hSt.frame.1 j hj
  · intro j hj
    have hu : Untagged (s₀.regs.SP_EL0 - 16#64 + BitVec.ofNat 64 j) :=
      hUnt6 _ (by rw [dbl_slot_6]; exact ⟨16 + j, by omega, bv_sub_add s₀.regs.SP_EL0 (frame := 32) (dbl_s32_add16 s₀.regs.SP_EL0) j⟩)
    rw [hAg _ hu]; exact hSt.frame.2 j hj
  · intro q ⟨hu, hfr, hscr⟩; rw [hAg q hu]; exact hSt.out q ⟨hu, hfr, hscr⟩

private theorem dblState_step_slot {E : Env} {stacks : FeStacks} {pres : FePres}
    {rPtr aPtr : BitVec 64} {s₀ s t : State} {k d : Nat}
    (hPre : GejDoublePre E stacks pres rPtr aPtr s₀)
    (hSt : DblState s₀ rPtr aPtr (gejDoubleFeStack stacks) s)
    (hk : k < 6) (hd : d ≤ gejDoubleFeStack stacks)
    (hW : Walks (seeReset s₀) (seeReset t)) (hsp : t.regs.SP_EL0 = s.regs.SP_EL0)
    (hcs : ∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i)
    (hAg : MemAgreeOn (fun q => Untagged q ∧ ¬ InRange (dblSlot s₀.regs.SP_EL0 k) 32 q ∧
      ¬ InStackScratch (s₀.regs.SP_EL0 - 224#64) d q) s t) :
    DblState s₀ rPtr aPtr (gejDoubleFeStack stacks) t := by
  have hDisj6 := dbl_slot_disj hPre.spGe224 hPre.spLow (by omega : k < 7) (by omega : 6 < 7) (by omega)
  have hUnt6 := fun va (h : InRange (dblSlot s₀.regs.SP_EL0 6) 32 va) =>
    dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h
  refine ⟨hW, hsp.trans hSt.sp, (hcs 19 (by omega) (by omega)).trans hSt.x19,
    (hcs 20 (by omega) (by omega)).trans hSt.x20, (hcs 29 (by omega) (by omega)).trans hSt.x29,
    fun i h1 h2 => (hcs i (by omega) (by omega)).trans (hSt.cs i h1 h2), ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    have h6 : InRange (dblSlot s₀.regs.SP_EL0 6) 32 (s₀.regs.SP_EL0 - 32#64 + BitVec.ofNat 64 j) := by
      rw [dbl_slot_6]; exact ⟨j, by omega, rfl⟩
    rw [hAg _ ⟨hUnt6 _ h6, fun h => hDisj6 _ h h6, hPre.frameDisjScratch d hd _ (dbl_slot_inFrame _ (by omega) h6)⟩]
    exact hSt.frame.1 j hj
  · intro j hj
    have h6 : InRange (dblSlot s₀.regs.SP_EL0 6) 32 (s₀.regs.SP_EL0 - 16#64 + BitVec.ofNat 64 j) := by
      rw [dbl_slot_6]; exact ⟨16 + j, by omega, bv_sub_add s₀.regs.SP_EL0 (frame := 32) (dbl_s32_add16 s₀.regs.SP_EL0) j⟩
    rw [hAg _ ⟨hUnt6 _ h6, fun h => hDisj6 _ h h6, hPre.frameDisjScratch d hd _ (dbl_slot_inFrame _ (by omega) h6)⟩]
    exact hSt.frame.2 j hj
  · intro q ⟨hu, hfr, hscr⟩
    rw [hAg q ⟨hu, fun h => hfr (dbl_slot_inFrame _ (by omega) h), hscr d hd⟩]
    exact hSt.out q ⟨hu, hfr, hscr⟩

private theorem dbl_keep_slot {E : Env} {stacks : FeStacks} {pres : FePres}
    {rPtr aPtr : BitVec 64} {s₀ s t : State} {k j d : Nat} {v : Limbs4}
    (hPre : GejDoublePre E stacks pres rPtr aPtr s₀)
    (hk : k < 6) (hj : j < 6) (hne : k ≠ j) (hd : d ≤ gejDoubleFeStack stacks)
    (hf : FeMemAt s (dblSlot s₀.regs.SP_EL0 j) v)
    (hAg : MemAgreeOn (fun q => Untagged q ∧ ¬ InRange (dblSlot s₀.regs.SP_EL0 k) 32 q ∧
      ¬ InStackScratch (s₀.regs.SP_EL0 - 224#64) d q) s t) :
    FeMemAt t (dblSlot s₀.regs.SP_EL0 j) v :=
  feMemAt_of_memAgree_all hf hAg (fun va h =>
    ⟨dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h,
     fun hk' => dbl_slot_disj hPre.spGe224 hPre.spLow (by omega) (by omega) hne va hk' h,
     hPre.frameDisjScratch d hd va (dbl_slot_inFrame _ (by omega) h)⟩)

private theorem dbl_stpOff_208 : LoadStore.StpOffset.offset (⟨1, 26, 19, 31, 20⟩) = 208#64 := by decide
private theorem dbl_stpOff_192 : LoadStore.StpOffset.offset (⟨1, 24, 30, 31, 29⟩) = 192#64 := by decide

/-! ## Block 0 Summary (`[0 .. 9)`) -/

private theorem dbl_b0_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} {stacks : FeStacks} {pres : FePres}
    (hCode : CodeAt E base) (s₀ : State)
    (hPre : GejDoublePre E stacks pres rPtr aPtr s₀)
    (hg0 : gprAt s₀ 0 = rPtr) (hg1 : gprAt s₀ 1 = aPtr) :
    Contract E (pcAt base 0) (pcAt base 9) (fun s => s = s₀)
      (fun s1 =>
        DblState s₀ rPtr aPtr (gejDoubleFeStack stacks) s1 ∧
        gprAt s1 0 = dblSlot s₀.regs.SP_EL0 0 ∧
        gprAt s1 1 = aPtr + 32#64 ∧
        gprAt s1 2 = aPtr + 64#64) := by
  intro s hAt hsEq; subst s
  let g0 := s₀.regs.gpr; let sp0 := s₀.regs.SP_EL0; let V0 := el0ReadByte? (seeReset s₀)
  have hSt0 : atState s₀ g0 sp0 none V0 s₀ := atState_of_walk (.refl _)
  have hg0' : g0[0] = rPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hg0
  have hg1' : g0[1] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hg1
  have hsp1_eq : b0_sp_1 base g0 sp0 none V0 = sp0 - 224#64 := by
    unfold b0_sp_1; rw [subImm_sp_val (pcAt base 0) sp0 g0 31 224]; rfl
  have hsp1_al : stackOK (b0_sp_1 base g0 sp0 none V0) 31#5 := fun _ => by rw [hsp1_eq]; exact hPre.sp224Align
  have hOk0 : Block0Ok E s₀ base g0 sp0 none V0 := by
    refine ⟨?_, ?_, hsp1_al, ?_, ?_, hsp1_al⟩
    · rw [baseOf_sp, dbl_stpOff_208, hsp1_eq, dbl_sp_add208]; exact hPre.wrSave20
    · rw [baseOf_sp, dbl_stpOff_208, hsp1_eq, dbl_sp_add208]; exact hPre.alSave20
    · rw [baseOf_sp, dbl_stpOff_192, hsp1_eq, dbl_sp_add192]; exact hPre.wrSave29
    · rw [baseOf_sp, dbl_stpOff_192, hsp1_eq, dbl_sp_add192]; exact hPre.alSave29
  obtain ⟨n0, s1, r0, hAt1, hSt1⟩ := block0 E good det s₀ base g0 sp0 none V0 hCode hOk0 s₀ hAt hSt0
  dsimp only [atSnap, block0_out] at hSt1
  have hspGe : 224 ≤ sp0.toNat := hPre.spGe224
  have hspLow : sp0.toNat ≤ 2 ^ 55 := hPre.spLow
  have hsub32 : (sp0 - 32#64).toNat = sp0.toNat - 32 := sp_sub_toNat (by omega)
  have hsub16 : (sp0 - 16#64).toNat = sp0.toNat - 16 := sp_sub_toNat (by omega)
  have h3_20 : (b0_g_3 base g0 sp0 none V0)[20] = aPtr := by
    unfold b0_g_3; rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g0 1 20 (by decide)]; exact hg1'
  have h3_0 : (b0_g_3 base g0 sp0 none V0)[0] = rPtr := by
    unfold b0_g_3; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg0']
  have h3_1 : (b0_g_3 base g0 sp0 none V0)[1] = aPtr := by
    unfold b0_g_3; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg1']
  have h4_19 : (b0_g_4 base g0 sp0 none V0)[19] = rPtr := by
    unfold b0_g_4; generalize hg3 : b0_g_3 base g0 sp0 none V0 = g3; rw [hg3] at h3_0
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g3 0 19 (by decide)]; exact h3_0
  have h4_1 : (b0_g_4 base g0 sp0 none V0)[1] = aPtr := by
    unfold b0_g_4; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h3_1]
  have h4_20 : (b0_g_4 base g0 sp0 none V0)[20] = aPtr := by
    unfold b0_g_4; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h3_20]
  have h5_0 : (b0_g_5 base g0 sp0 none V0)[0] = dblSlot sp0 0 := by
    unfold b0_g_5; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 4) _ _ 0 0, hsp1_eq, dbl_sp_add0]
  have h5_1 : (b0_g_5 base g0 sp0 none V0)[1] = aPtr := by
    unfold b0_g_5; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h4_1]
  have h5_20 : (b0_g_5 base g0 sp0 none V0)[20] = aPtr := by
    unfold b0_g_5; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h4_20]
  have h6_1 : (b0_g_6 base g0 sp0 none V0)[1] = aPtr + 32#64 := by
    unfold b0_g_6; generalize hg5 : b0_g_5 base g0 sp0 none V0 = g5; rw [hg5] at h5_1
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 5) _ g5 1 1 32 (by decide)]
    exact congrArg (· + 32#64) h5_1
  have h6_20 : (b0_g_6 base g0 sp0 none V0)[20] = aPtr := by
    unfold b0_g_6; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h5_20]
  have h7_2 : (b0_g_7 base g0 sp0 none V0)[2] = aPtr + 64#64 := by
    unfold b0_g_7; generalize hg6 : b0_g_6 base g0 sp0 none V0 = g6; rw [hg6] at h6_20
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 6) _ g6 2 20 64 (by decide)]
    exact congrArg (· + 64#64) h6_20
  have h9_29 : (b0_g_9 base g0 sp0 none V0)[29] = sp0 - 32#64 := by
    unfold b0_g_9; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 8) _ _ 29 192, hsp1_eq, dbl_sp_add192']
  refine ⟨n0, s1, r0, hAt1, ⟨hSt1.1, hSt1.2.2.1.trans hsp1_eq, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · rw [gprAt_of_atState hSt1 (by decide)]
    unfold b0_g_9; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_7; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_6; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_5; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h4_19]
  · rw [gprAt_of_atState hSt1 (by decide)]
    unfold b0_g_9; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_7; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h6_20]
  · rw [gprAt_of_atState hSt1 (by decide)]; exact h9_29
  · intro i hlo hhi; have hi : i < 31 := by omega
    rw [gprAt_of_atState hSt1 hi, gprAt_eq_getElem hi]
    unfold b0_g_9; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b0_g_7; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b0_g_6; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b0_g_5; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b0_g_4; rw [getElem_setIfInBounds_ne _ hi (by rw [show (LogicalShift.Orr.operands ⟨1, 0, 0, 0, 31, 19⟩).Rd.toNat = 19 by decide]; omega)]
    unfold b0_g_3; rw [getElem_setIfInBounds_ne _ hi (by rw [show (LogicalShift.Orr.operands ⟨1, 0, 1, 0, 31, 20⟩).Rd.toNat = 20 by decide]; omega)]
  · intro j hj
    have hu : Untagged (sp0 - 32#64 + BitVec.ofNat 64 j) :=
      untagged_of_inRange (base := sp0 - 32#64) (n := 32) (by rw [hsub32]; omega) ⟨j, by omega, rfl⟩
    rw [el0ReadByte_of_atState hSt1 hu, gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]
    unfold b0_V_8
    rw [baseOf_sp, dbl_stpOff_192, hsp1_eq, dbl_sp_add192, patch_inside hj (by decide),
        storeData_64_onGpr _ 29#5 (by decide), storeData_64_onGpr _ 30#5 (by decide), stpLE_eq_pair16]
    have hg7_29 : (b0_g_7 base g0 sp0 none V0)[(29#5).toNat] = g0[29] := by
      unfold b0_g_7; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b0_g_6; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b0_g_5; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b0_g_4; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b0_g_3; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]; rfl
    have hg7_30 : (b0_g_7 base g0 sp0 none V0)[(30#5).toNat] = g0[30] := by
      unfold b0_g_7; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b0_g_6; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b0_g_5; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b0_g_4; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      unfold b0_g_3; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]; rfl
    rw [hg7_29, hg7_30]; rfl
  · intro j hj
    have hu : Untagged (sp0 - 16#64 + BitVec.ofNat 64 j) :=
      untagged_of_inRange (base := sp0 - 16#64) (n := 16) (by rw [hsub16]; omega) ⟨j, by omega, rfl⟩
    rw [el0ReadByte_of_atState hSt1 hu, gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]
    have hq8 : ¬ InRange (sp0 - 32#64) 16 (sp0 - 16#64 + BitVec.ofNat 64 j) := by
      intro ⟨k, hk, heq⟩; have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; rw [hsub32, hsub16] at this; omega
    unfold b0_V_8 b0_V_2
    rw [baseOf_sp, baseOf_sp, dbl_stpOff_192, dbl_stpOff_208, hsp1_eq, dbl_sp_add192, dbl_sp_add208,
        patch_outside hq8, patch_inside hj (by decide),
        storeData_64_onGpr g0 20#5 (by decide), storeData_64_onGpr g0 19#5 (by decide), stpLE_eq_pair16]
    rfl
  · intro q ⟨hu, hfr, _⟩
    rw [el0ReadByte_of_atState hSt1 hu, el0ReadByte_of_atState hSt0 hu]
    change ¬ InRange (sp0 - 224#64) 224 q at hfr
    have hq8 : ¬ InRange (sp0 - 32#64) 16 q := fun ⟨j, hj, h⟩ =>
      hfr ⟨192 + j, by omega, h.trans (bv_sub_add sp0 (frame := 224) (dbl_sp_add192 sp0) j)⟩
    have hq2 : ¬ InRange (sp0 - 16#64) 16 q := fun ⟨j, hj, h⟩ =>
      hfr ⟨208 + j, by omega, h.trans (bv_sub_add sp0 (frame := 224) (dbl_sp_add208 sp0) j)⟩
    unfold b0_V_8 b0_V_2
    rw [baseOf_sp, baseOf_sp, dbl_stpOff_192, dbl_stpOff_208, hsp1_eq, dbl_sp_add192, dbl_sp_add208,
        patch_outside hq8, patch_outside hq2]
  · rw [gprAt_of_atState hSt1 (by decide)]
    unfold b0_g_9; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_7; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_6; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h5_0]
  · rw [gprAt_of_atState hSt1 (by decide)]
    unfold b0_g_9; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b0_g_7; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h6_1]
  · rw [gprAt_of_atState hSt1 (by decide)]
    unfold b0_g_9; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h7_2]

/-! ## Compact Block 1..18 Summaries (Pure Register Setup, Zero Memory Writes) -/

private theorem dbl_b1_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} {maxD : Nat} (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 224 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : DblState s₀ rPtr aPtr maxD s) :
    Contract E (pcAt base 10) (pcAt base 13) (fun s' => s' = s)
      (fun t => DblState s₀ rPtr aPtr maxD t ∧
        gprAt t 0 = dblSlot s₀.regs.SP_EL0 0 ∧ gprAt t 1 = dblSlot s₀.regs.SP_EL0 0 ∧
        gprAt t 2 = dblSlot s₀.regs.SP_EL0 0 ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  obtain ⟨n, t, r, hAt', hT⟩ := block1 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block1_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := fun q hu => by rw [el0ReadByte_of_atState hT hu, el0ReadByte_of_atState hS hu]
  have hcs : ∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i := fun i h1 h2 => by
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b1_g_13; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b1_g_12; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b1_g_11; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt', dblState_step_reg hSt hGe hLow hT.1 hT.2.2.1 hcs hAg, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]; unfold b1_g_13; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b1_g_12; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b1_g_11; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 10) sp g 0 0]; dsimp only [sp]; rw [hSt.sp, dbl_sp_add0]
  · rw [gprAt_of_atState hT (by decide)]; unfold b1_g_13; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b1_g_12; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 11) sp _ 1 0]; dsimp only [sp]; rw [hSt.sp, dbl_sp_add0]
  · rw [gprAt_of_atState hT (by decide)]
    unfold b1_g_13; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 12) sp _ 2 0]; dsimp only [sp]; rw [hSt.sp, dbl_sp_add0]

private theorem dbl_b2_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} {maxD : Nat} (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 224 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : DblState s₀ rPtr aPtr maxD s) :
    Contract E (pcAt base 14) (pcAt base 16) (fun s' => s' = s)
      (fun t => DblState s₀ rPtr aPtr maxD t ∧
        gprAt t 0 = dblSlot s₀.regs.SP_EL0 5 ∧ gprAt t 1 = aPtr + 32#64 ∧
        MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg20 : g[20] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x20
  have hg29 : g[29] = s₀.regs.SP_EL0 - 32#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block2 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block2_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := fun q hu => by rw [el0ReadByte_of_atState hT hu, el0ReadByte_of_atState hS hu]
  have hcs : ∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i := fun i h1 h2 => by
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b2_g_16; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b2_g_15; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have h15_20 : (b2_g_15 base g sp none V)[20] = aPtr := by
    unfold b2_g_15; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg20]
  refine ⟨n, t, r, hAt', dblState_step_reg hSt hGe hLow hT.1 hT.2.2.1 hcs hAg, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]; unfold b2_g_16; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b2_g_15; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 14) sp g 0 29 32 (by decide)]
    have h29' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := hg29
    rw [h29', show BitVec.ofNat 64 (32 : BitVec 12).toNat = 32#64 from rfl, dbl_fp_sub32]
  · rw [gprAt_of_atState hT (by decide)]; unfold b2_g_16
    generalize hg15 : b2_g_15 base g sp none V = g15; rw [hg15] at h15_20
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_gpr_val (pcAt base 15) sp g15 1 20 32 (by decide)]
    exact congrArg (· + 32#64) h15_20

private theorem dbl_b3_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} {maxD : Nat} (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 224 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : DblState s₀ rPtr aPtr maxD s) :
    Contract E (pcAt base 17) (pcAt base 20) (fun s' => s' = s)
      (fun t => DblState s₀ rPtr aPtr maxD t ∧
        gprAt t 0 = dblSlot s₀.regs.SP_EL0 4 ∧ gprAt t 1 = aPtr ∧
        gprAt t 2 = dblSlot s₀.regs.SP_EL0 5 ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg20 : g[20] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x20
  have hg29 : g[29] = s₀.regs.SP_EL0 - 32#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block3 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block3_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := fun q hu => by rw [el0ReadByte_of_atState hT hu, el0ReadByte_of_atState hS hu]
  have hcs : ∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i := fun i h1 h2 => by
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b3_g_20; rw [getElem_setIfInBounds_ne _ hi (by rw [show (LogicalShift.Orr.operands ⟨1, 0, 20, 0, 31, 1⟩).Rd.toNat = 1 by decide]; omega)]
    unfold b3_g_19; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b3_g_18; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have h18_29 : (b3_g_18 base g sp none V)[29] = s₀.regs.SP_EL0 - 32#64 := by
    unfold b3_g_18; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg29]
  have h19_20 : (b3_g_19 base g sp none V)[20] = aPtr := by
    unfold b3_g_19; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_18; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg20]
  refine ⟨n, t, r, hAt', dblState_step_reg hSt hGe hLow hT.1 hT.2.2.1 hcs hAg, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]; unfold b3_g_20; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_19; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_18; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 17) sp g 0 29 64 (by decide)]
    have h29' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := hg29
    rw [h29', show BitVec.ofNat 64 (64 : BitVec 12).toNat = 64#64 from rfl, dbl_fp_sub64]
  · rw [gprAt_of_atState hT (by decide)]; unfold b3_g_20
    generalize hg19 : b3_g_19 base g sp none V = g19; rw [hg19] at h19_20
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g19 20 1 (by decide)]; exact h19_20
  · rw [gprAt_of_atState hT (by decide)]; unfold b3_g_20; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b3_g_19; generalize hg18 : b3_g_18 base g sp none V = g18; rw [hg18] at h18_29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 18) sp g18 2 29 32 (by decide)]
    have h29' : g18[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := h18_29
    rw [h29', show BitVec.ofNat 64 (32 : BitVec 12).toNat = 32#64 from rfl, dbl_fp_sub32]

private theorem dbl_b4_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} {maxD : Nat} (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 224 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : DblState s₀ rPtr aPtr maxD s) :
    Contract E (pcAt base 21) (pcAt base 24) (fun s' => s' = s)
      (fun t => DblState s₀ rPtr aPtr maxD t ∧
        gprAt t 0 = dblSlot s₀.regs.SP_EL0 4 ∧ gprAt t 1 = dblSlot s₀.regs.SP_EL0 4 ∧
        gprAt t 2 = dblSlot s₀.regs.SP_EL0 4 ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 32#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block4 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block4_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := fun q hu => by rw [el0ReadByte_of_atState hT hu, el0ReadByte_of_atState hS hu]
  have hcs : ∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i := fun i h1 h2 => by
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b4_g_24; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b4_g_23; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b4_g_22; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have h22_29 : (b4_g_22 base g sp none V)[29] = s₀.regs.SP_EL0 - 32#64 := by
    unfold b4_g_22; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg29]
  have h23_29 : (b4_g_23 base g sp none V)[29] = s₀.regs.SP_EL0 - 32#64 := by
    unfold b4_g_23; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h22_29]
  refine ⟨n, t, r, hAt', dblState_step_reg hSt hGe hLow hT.1 hT.2.2.1 hcs hAg, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]; unfold b4_g_24; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b4_g_23; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b4_g_22; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 21) sp g 0 29 64 (by decide)]
    have h29' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := hg29
    rw [h29', show BitVec.ofNat 64 (64 : BitVec 12).toNat = 64#64 from rfl, dbl_fp_sub64]
  · rw [gprAt_of_atState hT (by decide)]; unfold b4_g_24; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b4_g_23; generalize hg22 : b4_g_22 base g sp none V = g22; rw [hg22] at h22_29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 22) sp g22 1 29 64 (by decide)]
    have h29' : g22[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := h22_29
    rw [h29', show BitVec.ofNat 64 (64 : BitVec 12).toNat = 64#64 from rfl, dbl_fp_sub64]
  · rw [gprAt_of_atState hT (by decide)]; unfold b4_g_24
    generalize hg23 : b4_g_23 base g sp none V = g23; rw [hg23] at h23_29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 23) sp g23 2 29 64 (by decide)]
    have h29' : g23[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := h23_29
    rw [h29', show BitVec.ofNat 64 (64 : BitVec 12).toNat = 64#64 from rfl, dbl_fp_sub64]

private theorem dbl_b5_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} {maxD : Nat} (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 224 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : DblState s₀ rPtr aPtr maxD s) :
    Contract E (pcAt base 25) (pcAt base 28) (fun s' => s' = s)
      (fun t => DblState s₀ rPtr aPtr maxD t ∧
        gprAt t 0 = dblSlot s₀.regs.SP_EL0 4 ∧ gprAt t 1 = dblSlot s₀.regs.SP_EL0 4 ∧
        gprAt t 2 = dblSlot s₀.regs.SP_EL0 4 ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 32#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block5 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block5_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := fun q hu => by rw [el0ReadByte_of_atState hT hu, el0ReadByte_of_atState hS hu]
  have hcs : ∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i := fun i h1 h2 => by
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b5_g_28; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b5_g_27; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b5_g_26; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have h26_29 : (b5_g_26 base g sp none V)[29] = s₀.regs.SP_EL0 - 32#64 := by
    unfold b5_g_26; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg29]
  have h27_29 : (b5_g_27 base g sp none V)[29] = s₀.regs.SP_EL0 - 32#64 := by
    unfold b5_g_27; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h26_29]
  refine ⟨n, t, r, hAt', dblState_step_reg hSt hGe hLow hT.1 hT.2.2.1 hcs hAg, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]; unfold b5_g_28; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b5_g_27; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b5_g_26; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 25) sp g 0 29 64 (by decide)]
    have h29' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := hg29
    rw [h29', show BitVec.ofNat 64 (64 : BitVec 12).toNat = 64#64 from rfl, dbl_fp_sub64]
  · rw [gprAt_of_atState hT (by decide)]; unfold b5_g_28; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b5_g_27; generalize hg26 : b5_g_26 base g sp none V = g26; rw [hg26] at h26_29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 26) sp g26 1 29 64 (by decide)]
    have h29' : g26[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := h26_29
    rw [h29', show BitVec.ofNat 64 (64 : BitVec 12).toNat = 64#64 from rfl, dbl_fp_sub64]
  · rw [gprAt_of_atState hT (by decide)]; unfold b5_g_28
    generalize hg27 : b5_g_27 base g sp none V = g27; rw [hg27] at h27_29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 27) sp g27 2 29 64 (by decide)]
    have h29' : g27[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := h27_29
    rw [h29', show BitVec.ofNat 64 (64 : BitVec 12).toNat = 64#64 from rfl, dbl_fp_sub64]

private theorem dbl_b6_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} {maxD : Nat} (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 224 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : DblState s₀ rPtr aPtr maxD s) :
    Contract E (pcAt base 29) (pcAt base 31) (fun s' => s' = s)
      (fun t => DblState s₀ rPtr aPtr maxD t ∧
        gprAt t 0 = dblSlot s₀.regs.SP_EL0 3 ∧ gprAt t 1 = aPtr ∧
        MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg20 : g[20] = aPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x20
  obtain ⟨n, t, r, hAt', hT⟩ := block6 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block6_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := fun q hu => by rw [el0ReadByte_of_atState hT hu, el0ReadByte_of_atState hS hu]
  have hcs : ∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i := fun i h1 h2 => by
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b6_g_31; rw [getElem_setIfInBounds_ne _ hi (by rw [show (LogicalShift.Orr.operands ⟨1, 0, 20, 0, 31, 1⟩).Rd.toNat = 1 by decide]; omega)]
    unfold b6_g_30; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have h30_20 : (b6_g_30 base g sp none V)[20] = aPtr := by
    unfold b6_g_30; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg20]
  refine ⟨n, t, r, hAt', dblState_step_reg hSt hGe hLow hT.1 hT.2.2.1 hcs hAg, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]; unfold b6_g_31; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b6_g_30; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 29) sp g 0 96]
    dsimp only [sp]; rw [hSt.sp, show BitVec.ofNat 64 (96 : BitVec 12).toNat = 96#64 from rfl, dbl_sp_add96]
  · rw [gprAt_of_atState hT (by decide)]; unfold b6_g_31
    generalize hg30 : b6_g_30 base g sp none V = g30; rw [hg30] at h30_20
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g30 20 1 (by decide)]; exact h30_20

private theorem dbl_b7_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} {maxD : Nat} (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 224 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : DblState s₀ rPtr aPtr maxD s) :
    Contract E (pcAt base 32) (pcAt base 35) (fun s' => s' = s)
      (fun t => DblState s₀ rPtr aPtr maxD t ∧
        gprAt t 0 = dblSlot s₀.regs.SP_EL0 2 ∧ gprAt t 1 = dblSlot s₀.regs.SP_EL0 3 ∧
        gprAt t 2 = dblSlot s₀.regs.SP_EL0 3 ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  obtain ⟨n, t, r, hAt', hT⟩ := block7 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block7_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := fun q hu => by rw [el0ReadByte_of_atState hT hu, el0ReadByte_of_atState hS hu]
  have hcs : ∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i := fun i h1 h2 => by
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b7_g_35; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b7_g_34; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b7_g_33; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt', dblState_step_reg hSt hGe hLow hT.1 hT.2.2.1 hcs hAg, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]; unfold b7_g_35; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b7_g_34; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b7_g_33; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 32) sp g 0 64]
    dsimp only [sp]; rw [hSt.sp, show BitVec.ofNat 64 (64 : BitVec 12).toNat = 64#64 from rfl, dbl_sp_add64]
  · rw [gprAt_of_atState hT (by decide)]; unfold b7_g_35; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b7_g_34; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 33) sp _ 1 96]
    dsimp only [sp]; rw [hSt.sp, show BitVec.ofNat 64 (96 : BitVec 12).toNat = 96#64 from rfl, dbl_sp_add96]
  · rw [gprAt_of_atState hT (by decide)]
    unfold b7_g_35; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 34) sp _ 2 96]
    dsimp only [sp]; rw [hSt.sp, show BitVec.ofNat 64 (96 : BitVec 12).toNat = 96#64 from rfl, dbl_sp_add96]

private theorem dbl_b8_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} {maxD : Nat} (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 224 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : DblState s₀ rPtr aPtr maxD s) :
    Contract E (pcAt base 36) (pcAt base 39) (fun s' => s' = s)
      (fun t => DblState s₀ rPtr aPtr maxD t ∧
        gprAt t 0 = dblSlot s₀.regs.SP_EL0 3 ∧ gprAt t 1 = dblSlot s₀.regs.SP_EL0 2 ∧
        gprAt t 2 = dblSlot s₀.regs.SP_EL0 3 ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  obtain ⟨n, t, r, hAt', hT⟩ := block8 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block8_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := fun q hu => by rw [el0ReadByte_of_atState hT hu, el0ReadByte_of_atState hS hu]
  have hcs : ∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i := fun i h1 h2 => by
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b8_g_39; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b8_g_38; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b8_g_37; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt', dblState_step_reg hSt hGe hLow hT.1 hT.2.2.1 hcs hAg, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]; unfold b8_g_39; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b8_g_38; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b8_g_37; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 36) sp g 0 96]
    dsimp only [sp]; rw [hSt.sp, show BitVec.ofNat 64 (96 : BitVec 12).toNat = 96#64 from rfl, dbl_sp_add96]
  · rw [gprAt_of_atState hT (by decide)]; unfold b8_g_39; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b8_g_38; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 37) sp _ 1 64]
    dsimp only [sp]; rw [hSt.sp, show BitVec.ofNat 64 (64 : BitVec 12).toNat = 64#64 from rfl, dbl_sp_add64]
  · rw [gprAt_of_atState hT (by decide)]
    unfold b8_g_39; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 38) sp _ 2 96]
    dsimp only [sp]; rw [hSt.sp, show BitVec.ofNat 64 (96 : BitVec 12).toNat = 96#64 from rfl, dbl_sp_add96]

private theorem dbl_b9_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} {maxD : Nat} (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 224 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : DblState s₀ rPtr aPtr maxD s) :
    Contract E (pcAt base 40) (pcAt base 42) (fun s' => s' = s)
      (fun t => DblState s₀ rPtr aPtr maxD t ∧
        gprAt t 0 = dblSlot s₀.regs.SP_EL0 2 ∧ gprAt t 1 = dblSlot s₀.regs.SP_EL0 3 ∧
        MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  obtain ⟨n, t, r, hAt', hT⟩ := block9 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block9_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := fun q hu => by rw [el0ReadByte_of_atState hT hu, el0ReadByte_of_atState hS hu]
  have hcs : ∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i := fun i h1 h2 => by
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b9_g_42; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b9_g_41; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt', dblState_step_reg hSt hGe hLow hT.1 hT.2.2.1 hcs hAg, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]; unfold b9_g_42; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b9_g_41; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 40) sp g 0 64]
    dsimp only [sp]; rw [hSt.sp, show BitVec.ofNat 64 (64 : BitVec 12).toNat = 64#64 from rfl, dbl_sp_add64]
  · rw [gprAt_of_atState hT (by decide)]
    unfold b9_g_42; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 41) sp _ 1 96]
    dsimp only [sp]; rw [hSt.sp, show BitVec.ofNat 64 (96 : BitVec 12).toNat = 96#64 from rfl, dbl_sp_add96]

private theorem dbl_b10_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} {maxD : Nat} (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 224 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : DblState s₀ rPtr aPtr maxD s) :
    Contract E (pcAt base 43) (pcAt base 46) (fun s' => s' = s)
      (fun t => DblState s₀ rPtr aPtr maxD t ∧
        gprAt t 0 = dblSlot s₀.regs.SP_EL0 2 ∧ gprAt t 1 = dblSlot s₀.regs.SP_EL0 2 ∧
        gprAt t 2 = dblSlot s₀.regs.SP_EL0 4 ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 32#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block10 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block10_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := fun q hu => by rw [el0ReadByte_of_atState hT hu, el0ReadByte_of_atState hS hu]
  have hcs : ∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i := fun i h1 h2 => by
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b10_g_46; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b10_g_45; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b10_g_44; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have h45_29 : (b10_g_45 base g sp none V)[29] = s₀.regs.SP_EL0 - 32#64 := by
    unfold b10_g_45; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b10_g_44; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg29]
  refine ⟨n, t, r, hAt', dblState_step_reg hSt hGe hLow hT.1 hT.2.2.1 hcs hAg, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]; unfold b10_g_46; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b10_g_45; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b10_g_44; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 43) sp g 0 64]
    dsimp only [sp]; rw [hSt.sp, show BitVec.ofNat 64 (64 : BitVec 12).toNat = 64#64 from rfl, dbl_sp_add64]
  · rw [gprAt_of_atState hT (by decide)]; unfold b10_g_46; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b10_g_45; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 44) sp _ 1 64]
    dsimp only [sp]; rw [hSt.sp, show BitVec.ofNat 64 (64 : BitVec 12).toNat = 64#64 from rfl, dbl_sp_add64]
  · rw [gprAt_of_atState hT (by decide)]; unfold b10_g_46
    generalize hg45 : b10_g_45 base g sp none V = g45; rw [hg45] at h45_29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 45) sp g45 2 29 64 (by decide)]
    have h29' : g45[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := h45_29
    rw [h29', show BitVec.ofNat 64 (64 : BitVec 12).toNat = 64#64 from rfl, dbl_fp_sub64]

private theorem dbl_b11_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} {maxD : Nat} (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 224 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : DblState s₀ rPtr aPtr maxD s) :
    Contract E (pcAt base 47) (pcAt base 50) (fun s' => s' = s)
      (fun t => DblState s₀ rPtr aPtr maxD t ∧
        gprAt t 0 = dblSlot s₀.regs.SP_EL0 2 ∧ gprAt t 1 = dblSlot s₀.regs.SP_EL0 2 ∧
        gprAt t 2 = dblSlot s₀.regs.SP_EL0 4 ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 32#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block11 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block11_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := fun q hu => by rw [el0ReadByte_of_atState hT hu, el0ReadByte_of_atState hS hu]
  have hcs : ∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i := fun i h1 h2 => by
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b11_g_50; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b11_g_49; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b11_g_48; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have h49_29 : (b11_g_49 base g sp none V)[29] = s₀.regs.SP_EL0 - 32#64 := by
    unfold b11_g_49; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b11_g_48; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg29]
  refine ⟨n, t, r, hAt', dblState_step_reg hSt hGe hLow hT.1 hT.2.2.1 hcs hAg, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]; unfold b11_g_50; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b11_g_49; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b11_g_48; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 47) sp g 0 64]
    dsimp only [sp]; rw [hSt.sp, show BitVec.ofNat 64 (64 : BitVec 12).toNat = 64#64 from rfl, dbl_sp_add64]
  · rw [gprAt_of_atState hT (by decide)]; unfold b11_g_50; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b11_g_49; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 48) sp _ 1 64]
    dsimp only [sp]; rw [hSt.sp, show BitVec.ofNat 64 (64 : BitVec 12).toNat = 64#64 from rfl, dbl_sp_add64]
  · rw [gprAt_of_atState hT (by decide)]; unfold b11_g_50
    generalize hg49 : b11_g_49 base g sp none V = g49; rw [hg49] at h49_29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 49) sp g49 2 29 64 (by decide)]
    have h29' : g49[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := h49_29
    rw [h29', show BitVec.ofNat 64 (64 : BitVec 12).toNat = 64#64 from rfl, dbl_fp_sub64]

private theorem dbl_b12_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} {maxD : Nat} (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 224 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : DblState s₀ rPtr aPtr maxD s) :
    Contract E (pcAt base 51) (pcAt base 54) (fun s' => s' = s)
      (fun t => DblState s₀ rPtr aPtr maxD t ∧
        gprAt t 0 = dblSlot s₀.regs.SP_EL0 4 ∧ gprAt t 1 = dblSlot s₀.regs.SP_EL0 4 ∧
        gprAt t 2 = dblSlot s₀.regs.SP_EL0 2 ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 32#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block12 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block12_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := fun q hu => by rw [el0ReadByte_of_atState hT hu, el0ReadByte_of_atState hS hu]
  have hcs : ∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i := fun i h1 h2 => by
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b12_g_54; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b12_g_53; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b12_g_52; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have h52_29 : (b12_g_52 base g sp none V)[29] = s₀.regs.SP_EL0 - 32#64 := by
    unfold b12_g_52; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg29]
  refine ⟨n, t, r, hAt', dblState_step_reg hSt hGe hLow hT.1 hT.2.2.1 hcs hAg, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]; unfold b12_g_54; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b12_g_53; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b12_g_52; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 51) sp g 0 29 64 (by decide)]
    have h29' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := hg29
    rw [h29', show BitVec.ofNat 64 (64 : BitVec 12).toNat = 64#64 from rfl, dbl_fp_sub64]
  · rw [gprAt_of_atState hT (by decide)]; unfold b12_g_54; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b12_g_53; generalize hg52 : b12_g_52 base g sp none V = g52; rw [hg52] at h52_29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 52) sp g52 1 29 64 (by decide)]
    have h29' : g52[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := h52_29
    rw [h29', show BitVec.ofNat 64 (64 : BitVec 12).toNat = 64#64 from rfl, dbl_fp_sub64]
  · rw [gprAt_of_atState hT (by decide)]
    unfold b12_g_54; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 53) sp _ 2 64]
    dsimp only [sp]; rw [hSt.sp, show BitVec.ofNat 64 (64 : BitVec 12).toNat = 64#64 from rfl, dbl_sp_add64]

private theorem dbl_b13_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} {maxD : Nat} (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 224 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : DblState s₀ rPtr aPtr maxD s) :
    Contract E (pcAt base 55) (pcAt base 58) (fun s' => s' = s)
      (fun t => DblState s₀ rPtr aPtr maxD t ∧
        gprAt t 0 = dblSlot s₀.regs.SP_EL0 1 ∧ gprAt t 1 = dblSlot s₀.regs.SP_EL0 3 ∧
        gprAt t 2 = dblSlot s₀.regs.SP_EL0 4 ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 32#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block13 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block13_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := fun q hu => by rw [el0ReadByte_of_atState hT hu, el0ReadByte_of_atState hS hu]
  have hcs : ∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i := fun i h1 h2 => by
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b13_g_58; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b13_g_57; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b13_g_56; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have h57_29 : (b13_g_57 base g sp none V)[29] = s₀.regs.SP_EL0 - 32#64 := by
    unfold b13_g_57; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b13_g_56; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg29]
  refine ⟨n, t, r, hAt', dblState_step_reg hSt hGe hLow hT.1 hT.2.2.1 hcs hAg, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]; unfold b13_g_58; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b13_g_57; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b13_g_56; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 55) sp g 0 32]
    dsimp only [sp]; rw [hSt.sp, show BitVec.ofNat 64 (32 : BitVec 12).toNat = 32#64 from rfl, dbl_sp_add32]
  · rw [gprAt_of_atState hT (by decide)]; unfold b13_g_58; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b13_g_57; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 56) sp _ 1 96]
    dsimp only [sp]; rw [hSt.sp, show BitVec.ofNat 64 (96 : BitVec 12).toNat = 96#64 from rfl, dbl_sp_add96]
  · rw [gprAt_of_atState hT (by decide)]; unfold b13_g_58
    generalize hg57 : b13_g_57 base g sp none V = g57; rw [hg57] at h57_29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 57) sp g57 2 29 64 (by decide)]
    have h29' : g57[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := h57_29
    rw [h29', show BitVec.ofNat 64 (64 : BitVec 12).toNat = 64#64 from rfl, dbl_fp_sub64]

private theorem dbl_b14_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} {maxD : Nat} (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 224 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : DblState s₀ rPtr aPtr maxD s) :
    Contract E (pcAt base 59) (pcAt base 61) (fun s' => s' = s)
      (fun t => DblState s₀ rPtr aPtr maxD t ∧
        gprAt t 0 = dblSlot s₀.regs.SP_EL0 5 ∧ gprAt t 1 = dblSlot s₀.regs.SP_EL0 5 ∧
        MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 32#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block14 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block14_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := fun q hu => by rw [el0ReadByte_of_atState hT hu, el0ReadByte_of_atState hS hu]
  have hcs : ∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i := fun i h1 h2 => by
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b14_g_61; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b14_g_60; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have h60_29 : (b14_g_60 base g sp none V)[29] = s₀.regs.SP_EL0 - 32#64 := by
    unfold b14_g_60; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg29]
  refine ⟨n, t, r, hAt', dblState_step_reg hSt hGe hLow hT.1 hT.2.2.1 hcs hAg, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]; unfold b14_g_61; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b14_g_60; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 59) sp g 0 29 32 (by decide)]
    have h29' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := hg29
    rw [h29', show BitVec.ofNat 64 (32 : BitVec 12).toNat = 32#64 from rfl, dbl_fp_sub32]
  · rw [gprAt_of_atState hT (by decide)]; unfold b14_g_61
    generalize hg60 : b14_g_60 base g sp none V = g60; rw [hg60] at h60_29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 60) sp g60 1 29 32 (by decide)]
    have h29' : g60[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := h60_29
    rw [h29', show BitVec.ofNat 64 (32 : BitVec 12).toNat = 32#64 from rfl, dbl_fp_sub32]

private theorem dbl_b15_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} {maxD : Nat} (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 224 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : DblState s₀ rPtr aPtr maxD s) :
    Contract E (pcAt base 62) (pcAt base 65) (fun s' => s' = s)
      (fun t => DblState s₀ rPtr aPtr maxD t ∧
        gprAt t 0 = dblSlot s₀.regs.SP_EL0 5 ∧ gprAt t 1 = dblSlot s₀.regs.SP_EL0 5 ∧
        gprAt t 2 = dblSlot s₀.regs.SP_EL0 5 ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 32#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block15 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block15_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := fun q hu => by rw [el0ReadByte_of_atState hT hu, el0ReadByte_of_atState hS hu]
  have hcs : ∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i := fun i h1 h2 => by
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b15_g_65; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b15_g_64; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b15_g_63; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have h63_29 : (b15_g_63 base g sp none V)[29] = s₀.regs.SP_EL0 - 32#64 := by
    unfold b15_g_63; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg29]
  have h64_29 : (b15_g_64 base g sp none V)[29] = s₀.regs.SP_EL0 - 32#64 := by
    unfold b15_g_64; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h63_29]
  refine ⟨n, t, r, hAt', dblState_step_reg hSt hGe hLow hT.1 hT.2.2.1 hcs hAg, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]; unfold b15_g_65; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b15_g_64; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b15_g_63; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 62) sp g 0 29 32 (by decide)]
    have h29' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := hg29
    rw [h29', show BitVec.ofNat 64 (32 : BitVec 12).toNat = 32#64 from rfl, dbl_fp_sub32]
  · rw [gprAt_of_atState hT (by decide)]; unfold b15_g_65; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b15_g_64; generalize hg63 : b15_g_63 base g sp none V = g63; rw [hg63] at h63_29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 63) sp g63 1 29 32 (by decide)]
    have h29' : g63[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := h63_29
    rw [h29', show BitVec.ofNat 64 (32 : BitVec 12).toNat = 32#64 from rfl, dbl_fp_sub32]
  · rw [gprAt_of_atState hT (by decide)]; unfold b15_g_65
    generalize hg64 : b15_g_64 base g sp none V = g64; rw [hg64] at h64_29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 64) sp g64 2 29 32 (by decide)]
    have h29' : g64[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := h64_29
    rw [h29', show BitVec.ofNat 64 (32 : BitVec 12).toNat = 32#64 from rfl, dbl_fp_sub32]

private theorem dbl_b16_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} {maxD : Nat} (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 224 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : DblState s₀ rPtr aPtr maxD s) :
    Contract E (pcAt base 66) (pcAt base 69) (fun s' => s' = s)
      (fun t => DblState s₀ rPtr aPtr maxD t ∧
        gprAt t 0 = dblSlot s₀.regs.SP_EL0 5 ∧ gprAt t 1 = dblSlot s₀.regs.SP_EL0 5 ∧
        gprAt t 2 = dblSlot s₀.regs.SP_EL0 5 ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 32#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block16 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block16_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := fun q hu => by rw [el0ReadByte_of_atState hT hu, el0ReadByte_of_atState hS hu]
  have hcs : ∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i := fun i h1 h2 => by
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b16_g_69; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b16_g_68; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b16_g_67; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have h67_29 : (b16_g_67 base g sp none V)[29] = s₀.regs.SP_EL0 - 32#64 := by
    unfold b16_g_67; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg29]
  have h68_29 : (b16_g_68 base g sp none V)[29] = s₀.regs.SP_EL0 - 32#64 := by
    unfold b16_g_68; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h67_29]
  refine ⟨n, t, r, hAt', dblState_step_reg hSt hGe hLow hT.1 hT.2.2.1 hcs hAg, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]; unfold b16_g_69; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b16_g_68; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b16_g_67; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 66) sp g 0 29 32 (by decide)]
    have h29' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := hg29
    rw [h29', show BitVec.ofNat 64 (32 : BitVec 12).toNat = 32#64 from rfl, dbl_fp_sub32]
  · rw [gprAt_of_atState hT (by decide)]; unfold b16_g_69; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b16_g_68; generalize hg67 : b16_g_67 base g sp none V = g67; rw [hg67] at h67_29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 67) sp g67 1 29 32 (by decide)]
    have h29' : g67[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := h67_29
    rw [h29', show BitVec.ofNat 64 (32 : BitVec 12).toNat = 32#64 from rfl, dbl_fp_sub32]
  · rw [gprAt_of_atState hT (by decide)]; unfold b16_g_69
    generalize hg68 : b16_g_68 base g sp none V = g68; rw [hg68] at h68_29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 68) sp g68 2 29 32 (by decide)]
    have h29' : g68[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := h68_29
    rw [h29', show BitVec.ofNat 64 (32 : BitVec 12).toNat = 32#64 from rfl, dbl_fp_sub32]

private theorem dbl_b17_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} {maxD : Nat} (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 224 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : DblState s₀ rPtr aPtr maxD s) :
    Contract E (pcAt base 70) (pcAt base 73) (fun s' => s' = s)
      (fun t => DblState s₀ rPtr aPtr maxD t ∧
        gprAt t 0 = dblSlot s₀.regs.SP_EL0 5 ∧ gprAt t 1 = dblSlot s₀.regs.SP_EL0 5 ∧
        gprAt t 2 = dblSlot s₀.regs.SP_EL0 5 ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 32#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block17 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block17_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := fun q hu => by rw [el0ReadByte_of_atState hT hu, el0ReadByte_of_atState hS hu]
  have hcs : ∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i := fun i h1 h2 => by
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b17_g_73; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b17_g_72; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b17_g_71; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have h71_29 : (b17_g_71 base g sp none V)[29] = s₀.regs.SP_EL0 - 32#64 := by
    unfold b17_g_71; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg29]
  have h72_29 : (b17_g_72 base g sp none V)[29] = s₀.regs.SP_EL0 - 32#64 := by
    unfold b17_g_72; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), h71_29]
  refine ⟨n, t, r, hAt', dblState_step_reg hSt hGe hLow hT.1 hT.2.2.1 hcs hAg, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]; unfold b17_g_73; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b17_g_72; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b17_g_71; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 70) sp g 0 29 32 (by decide)]
    have h29' : g[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := hg29
    rw [h29', show BitVec.ofNat 64 (32 : BitVec 12).toNat = 32#64 from rfl, dbl_fp_sub32]
  · rw [gprAt_of_atState hT (by decide)]; unfold b17_g_73; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b17_g_72; generalize hg71 : b17_g_71 base g sp none V = g71; rw [hg71] at h71_29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 71) sp g71 1 29 32 (by decide)]
    have h29' : g71[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := h71_29
    rw [h29', show BitVec.ofNat 64 (32 : BitVec 12).toNat = 32#64 from rfl, dbl_fp_sub32]
  · rw [gprAt_of_atState hT (by decide)]; unfold b17_g_73
    generalize hg72 : b17_g_72 base g sp none V = g72; rw [hg72] at h72_29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 72) sp g72 2 29 32 (by decide)]
    have h29' : g72[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := h72_29
    rw [h29', show BitVec.ofNat 64 (32 : BitVec 12).toNat = 32#64 from rfl, dbl_fp_sub32]

private theorem dbl_b18_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} {maxD : Nat} (hCode : CodeAt E base) (s₀ s : State)
    (hGe : 224 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hSt : DblState s₀ rPtr aPtr maxD s) :
    Contract E (pcAt base 74) (pcAt base 77) (fun s' => s' = s)
      (fun t => DblState s₀ rPtr aPtr maxD t ∧
        gprAt t 0 = dblSlot s₀.regs.SP_EL0 1 ∧ gprAt t 1 = dblSlot s₀.regs.SP_EL0 1 ∧
        gprAt t 2 = dblSlot s₀.regs.SP_EL0 5 ∧ MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hSt.walk
  have hg29 : g[29] = s₀.regs.SP_EL0 - 32#64 := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x29
  obtain ⟨n, t, r, hAt', hT⟩ := block18 E good det s₀ base g sp none V hCode ⟨trivial⟩ s hAt hS
  dsimp only [atSnap, block18_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := fun q hu => by rw [el0ReadByte_of_atState hT hu, el0ReadByte_of_atState hS hu]
  have hcs : ∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i := fun i h1 h2 => by
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b18_g_77; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b18_g_76; rw [getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b18_g_75; rw [getElem_setIfInBounds_ne _ hi (by omega)]
  have h76_29 : (b18_g_76 base g sp none V)[29] = s₀.regs.SP_EL0 - 32#64 := by
    unfold b18_g_76; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b18_g_75; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg29]
  refine ⟨n, t, r, hAt', dblState_step_reg hSt hGe hLow hT.1 hT.2.2.1 hcs hAg, ?_, ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]; unfold b18_g_77; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b18_g_76; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b18_g_75; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 74) sp g 0 32]
    dsimp only [sp]; rw [hSt.sp, show BitVec.ofNat 64 (32 : BitVec 12).toNat = 32#64 from rfl, dbl_sp_add32]
  · rw [gprAt_of_atState hT (by decide)]; unfold b18_g_77; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b18_g_76; rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 75) sp _ 1 32]
    dsimp only [sp]; rw [hSt.sp, show BitVec.ofNat 64 (32 : BitVec 12).toNat = 32#64 from rfl, dbl_sp_add32]
  · rw [gprAt_of_atState hT (by decide)]; unfold b18_g_77
    generalize hg76 : b18_g_76 base g sp none V = g76; rw [hg76] at h76_29
    rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 76) sp g76 2 29 32 (by decide)]
    have h29' : g76[(29 : BitVec 5).toNat] = s₀.regs.SP_EL0 - 32#64 := h76_29
    rw [h29', show BitVec.ofNat 64 (32 : BitVec 12).toNat = 32#64 from rfl, dbl_fp_sub32]

/-! ## Block 19 + RET Summary (`[78 .. 93)` + `ret` at 93): 96-Byte Struct Copy & Epilogue -/

private theorem dbl_b19_ldp_off0   : LoadStore.LdpOffset.offset (⟨1, 0, 8, 31, 9⟩)   = 0#64   := by decide
private theorem dbl_b19_ldp_off16  : LoadStore.LdpOffset.offset (⟨1, 2, 9, 31, 10⟩)  = 16#64  := by decide
private theorem dbl_b19_ldp_off32  : LoadStore.LdpOffset.offset (⟨1, 4, 8, 31, 9⟩)   = 32#64  := by decide
private theorem dbl_b19_ldp_off48  : LoadStore.LdpOffset.offset (⟨1, 6, 8, 31, 10⟩)  = 48#64  := by decide
private theorem dbl_b19_ldp_off64  : LoadStore.LdpOffset.offset (⟨1, 8, 9, 31, 8⟩)   = 64#64  := by decide
private theorem dbl_b19_ldp_off80  : LoadStore.LdpOffset.offset (⟨1, 10, 10, 31, 8⟩) = 80#64  := by decide
private theorem dbl_b19_ldp_off192 : LoadStore.LdpOffset.offset (⟨1, 24, 30, 31, 29⟩) = 192#64 := by decide
private theorem dbl_b19_ldp_off208 : LoadStore.LdpOffset.offset (⟨1, 26, 19, 31, 20⟩) = 208#64 := by decide
private theorem dbl_b19_stp_off0   : LoadStore.StpOffset.offset (⟨1, 0, 9, 19, 8⟩)   = 0#64   := by decide
private theorem dbl_b19_stp_off16  : LoadStore.StpOffset.offset (⟨1, 2, 10, 19, 8⟩)  = 16#64  := by decide
private theorem dbl_b19_stp_off32  : LoadStore.StpOffset.offset (⟨1, 4, 8, 19, 9⟩)   = 32#64  := by decide
private theorem dbl_b19_stp_off48  : LoadStore.StpOffset.offset (⟨1, 6, 8, 19, 10⟩)  = 48#64  := by decide
private theorem dbl_b19_stp_off64  : LoadStore.StpOffset.offset (⟨1, 8, 8, 19, 9⟩)   = 64#64  := by decide
private theorem dbl_b19_stp_off80  : LoadStore.StpOffset.offset (⟨1, 10, 9, 19, 10⟩) = 80#64  := by decide

/-- Opaque register/base summary for `CtGejDoubleBlocks.block19`. -/
private theorem dbl_b19_regs (base sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91 rPtr : BitVec 64)
    (hg19 : g[19] = rPtr) :
    (b19_g_80 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[19] = rPtr ∧
    (b19_g_80 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[8] = lo78 ∧
    (b19_g_80 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[9] = hi78 ∧
    (b19_g_82 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[19] = rPtr ∧
    (b19_g_82 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[8] = lo81 ∧
    (b19_g_82 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[10] = hi81 ∧
    (b19_g_84 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[19] = rPtr ∧
    (b19_g_84 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[9] = lo83 ∧
    (b19_g_84 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[8] = hi83 ∧
    (b19_g_86 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[19] = rPtr ∧
    (b19_g_86 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[10] = lo85 ∧
    (b19_g_86 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[8] = hi85 ∧
    (b19_g_88 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[19] = rPtr ∧
    (b19_g_88 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[10] = lo87 ∧
    (b19_g_88 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[9] = hi87 ∧
    (b19_g_90 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[19] = rPtr ∧
    (b19_g_90 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[9] = lo89 ∧
    (b19_g_90 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[8] = hi89 ∧
    (b19_g_92 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[19] = hi91 ∧
    (b19_g_92 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[20] = lo91 ∧
    (b19_g_92 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[29] = lo79 ∧
    (b19_g_92 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[30] = hi79 ∧
    (∀ (i : Nat) (hi : i < 31), 21 ≤ i → i ≤ 28 →
      (b19_g_92 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[i] = g[i]) := by
  have h79_19 : (b19_g_79 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[19] = rPtr := by
    unfold b19_g_79; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), hg19]
  have h80_19 : (b19_g_80 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[19] = rPtr := by
    unfold b19_g_80; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h79_19]
  have h82_19 : (b19_g_82 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[19] = rPtr := by
    unfold b19_g_82; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h80_19]
  have h84_19 : (b19_g_84 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[19] = rPtr := by
    unfold b19_g_84; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h82_19]
  have h86_19 : (b19_g_86 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[19] = rPtr := by
    unfold b19_g_86; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h84_19]
  have h88_19 : (b19_g_88 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[19] = rPtr := by
    unfold b19_g_88; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h86_19]
  have h90_19 : (b19_g_90 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91)[19] = rPtr := by
    unfold b19_g_90; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h88_19]
  refine ⟨h80_19, ?_, ?_, h82_19, ?_, ?_, h84_19, ?_, ?_, h86_19, ?_, ?_, h88_19, ?_, ?_, h90_19, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold b19_g_80; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b19_g_79; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b19_g_80; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b19_g_79; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b19_g_82; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b19_g_82; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b19_g_84; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b19_g_84; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b19_g_86; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b19_g_86; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b19_g_88; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b19_g_88; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b19_g_90; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b19_g_90; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b19_g_92; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b19_g_92; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b19_g_92; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b19_g_90; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b19_g_88; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b19_g_86; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b19_g_84; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b19_g_82; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b19_g_80; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b19_g_92; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b19_g_90; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b19_g_88; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b19_g_86; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b19_g_84; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b19_g_82; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    unfold b19_g_80; rw [getElem_setIfInBounds_eq _ (by decide)]
  · intro i hi hlo hhi
    unfold b19_g_92; rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b19_g_90; rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b19_g_88; rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b19_g_86; rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b19_g_84; rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b19_g_82; rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b19_g_80; rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    unfold b19_g_79; rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]

/-- Opaque memory-patch summary for `CtGejDoubleBlocks.block19`: characterizes
`b19_V_91` on all 6 stored 16-byte chunks `[rPtr, rPtr+96)` and outside `[rPtr, rPtr+96)`. -/
private theorem dbl_b19_mem (base sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91 rPtr : BitVec 64)
    (hg19 : g[19] = rPtr) (hrLow : rPtr.toNat + 96 ≤ 2 ^ 55) :
    (∀ q, ¬ InRange rPtr 96 q →
      b19_V_91 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91 q = V q) ∧
    (∀ j < 16, b19_V_91 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91 (rPtr + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo78 hi78).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b19_V_91 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91 (rPtr + 16#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo81 hi81).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b19_V_91 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91 (rPtr + 32#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo83 hi83).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b19_V_91 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91 (rPtr + 48#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo85 hi85).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b19_V_91 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91 (rPtr + 64#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo89 hi89).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b19_V_91 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91 (rPtr + 80#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 lo87 hi87).extractLsb' (8 * j) 8)) := by
  have hr := dbl_b19_regs base sp g fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91 rPtr hg19
  generalize hg80 : b19_g_80 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91 = g80
  generalize hg82 : b19_g_82 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91 = g82
  generalize hg84 : b19_g_84 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91 = g84
  generalize hg86 : b19_g_86 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91 = g86
  generalize hg88 : b19_g_88 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91 = g88
  generalize hg90 : b19_g_90 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91 = g90
  rw [hg80, hg82, hg84, hg86, hg88, hg90] at hr
  have hb80 : baseOf g80 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.1
  have hb82 : baseOf g82 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.1
  have hb84 : baseOf g84 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.1
  have hb86 : baseOf g86 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.1
  have hb88 : baseOf g88 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb90 : baseOf g90 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsubR : ∀ {k : Nat}, k < 6 → ∀ q, InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 q → InRange rPtr 96 q :=
    fun {k} hk _ h => inRange_sub (off := 16 * k) (len := 16) (total := 96) (by omega) h
  have hDisjR : ∀ {k1 k2 : Nat}, k1 < 6 → k2 < 6 → k1 ≠ k2 →
      DisjointRange (rPtr + BitVec.ofNat 64 (16 * k1)) 16 (rPtr + BitVec.ofNat 64 (16 * k2)) 16 :=
    fun {k1 k2} h1 h2 hne => range_sub_disj hrLow (off1 := 16 * k1) (len1 := 16) (off2 := 16 * k2) (len2 := 16) (by omega) (by omega) (by omega)
  have h91 : ∀ q, b19_V_91 base g sp fl V lo78 hi78 lo79 hi79 lo81 hi81 lo83 hi83 lo85 hi85 lo87 hi87 lo89 hi89 lo91 hi91 q =
      patch (patch (patch (patch (patch (patch V
        (rPtr + 0#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo78 hi78).extractLsb' (8 * j) 8))
        (rPtr + 16#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo81 hi81).extractLsb' (8 * j) 8))
        (rPtr + 32#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo83 hi83).extractLsb' (8 * j) 8))
        (rPtr + 48#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo85 hi85).extractLsb' (8 * j) 8))
        (rPtr + 80#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo87 hi87).extractLsb' (8 * j) 8))
        (rPtr + 64#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo89 hi89).extractLsb' (8 * j) 8) q := by
    intro q
    unfold b19_V_91 b19_V_89 b19_V_87 b19_V_85 b19_V_83 b19_V_81
    simp only [hg90, hg88, hg86, hg84, hg82, hg80, hb90, hb88, hb86, hb84, hb82, hb80,
               dbl_b19_stp_off64, dbl_b19_stp_off80, dbl_b19_stp_off48, dbl_b19_stp_off32, dbl_b19_stp_off16, dbl_b19_stp_off0,
               fun g => storeData_64_onGpr g 8#5 (by decide),
               fun g => storeData_64_onGpr g 9#5 (by decide),
               fun g => storeData_64_onGpr g 10#5 (by decide), stpLE_eq_pair16]
    have e80_8 : g80[(8#5).toNat] = lo78 := hr.2.1
    have e80_9 : g80[(9#5).toNat] = hi78 := hr.2.2.1
    have e82_8 : g82[(8#5).toNat] = lo81 := hr.2.2.2.2.1
    have e82_10 : g82[(10#5).toNat] = hi81 := hr.2.2.2.2.2.1
    have e84_9 : g84[(9#5).toNat] = lo83 := hr.2.2.2.2.2.2.2.1
    have e84_8 : g84[(8#5).toNat] = hi83 := hr.2.2.2.2.2.2.2.2.1
    have e86_10 : g86[(10#5).toNat] = lo85 := hr.2.2.2.2.2.2.2.2.2.2.1
    have e86_8 : g86[(8#5).toNat] = hi85 := hr.2.2.2.2.2.2.2.2.2.2.2.1
    have e88_10 : g88[(10#5).toNat] = lo87 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e88_9 : g88[(9#5).toNat] = hi87 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e90_9 : g90[(9#5).toNat] = lo89 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e90_8 : g90[(8#5).toNat] = hi89 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [e80_8, e80_9, e82_8, e82_10, e84_9, e84_8, e86_10, e86_8, e88_10, e88_9, e90_9, e90_8]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq; rw [h91 q]
    rw [patch_outside (fun h => hq (hsubR (k := 4) (by omega) q h)),
        patch_outside (fun h => hq (hsubR (k := 5) (by omega) q h)),
        patch_outside (fun h => hq (hsubR (k := 3) (by omega) q h)),
        patch_outside (fun h => hq (hsubR (k := 2) (by omega) q h)),
        patch_outside (fun h => hq (hsubR (k := 1) (by omega) q h)),
        patch_outside (fun h => hq (hsubR (k := 0) (by omega) q h))]
  · intro j hj; rw [h91]
    have hq : ∀ {k}, k < 6 → k ≠ 0 → ¬ InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 (rPtr + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisjR hk (by omega) hne _ h ⟨j, hj, by rw [Nat.mul_zero, BitVec.add_zero]⟩
    rw [patch_outside (hq (k := 4) (by omega) (by omega)), patch_outside (hq (k := 5) (by omega) (by omega)),
        patch_outside (hq (k := 3) (by omega) (by omega)), patch_outside (hq (k := 2) (by omega) (by omega)),
        patch_outside (hq (k := 1) (by omega) (by omega)), BitVec.add_zero, patch_inside hj (by decide)]
  · intro j hj; rw [h91]
    have hq : ∀ {k}, k < 6 → k ≠ 1 → ¬ InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 (rPtr + 16#64 + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisjR hk (by omega) hne _ h ⟨j, hj, rfl⟩
    rw [patch_outside (hq (k := 4) (by omega) (by omega)), patch_outside (hq (k := 5) (by omega) (by omega)),
        patch_outside (hq (k := 3) (by omega) (by omega)), patch_outside (hq (k := 2) (by omega) (by omega)),
        patch_inside hj (by decide)]
  · intro j hj; rw [h91]
    have hq : ∀ {k}, k < 6 → k ≠ 2 → ¬ InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 (rPtr + 32#64 + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisjR hk (by omega) hne _ h ⟨j, hj, rfl⟩
    rw [patch_outside (hq (k := 4) (by omega) (by omega)), patch_outside (hq (k := 5) (by omega) (by omega)),
        patch_outside (hq (k := 3) (by omega) (by omega)), patch_inside hj (by decide)]
  · intro j hj; rw [h91]
    have hq : ∀ {k}, k < 6 → k ≠ 3 → ¬ InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 (rPtr + 48#64 + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisjR hk (by omega) hne _ h ⟨j, hj, rfl⟩
    rw [patch_outside (hq (k := 4) (by omega) (by omega)), patch_outside (hq (k := 5) (by omega) (by omega)),
        patch_inside hj (by decide)]
  · intro j hj; rw [h91]
    rw [patch_inside hj (by decide)]
  · intro j hj; rw [h91]
    have hq4 : ¬ InRange (rPtr + 64#64) 16 (rPtr + 80#64 + BitVec.ofNat 64 j) :=
      fun h => hDisjR (k1 := 4) (k2 := 5) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩
    rw [patch_outside hq4, patch_inside hj (by decide)]

set_option maxHeartbeats 2000000 in
private theorem dbl_b19_ret_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr retPC : BitVec 64} {stacks : FeStacks} {pres : FePres}
    (hCode : CodeAt E base) (hRetCode : E.code (pcAt base 93) 0xd65f03c0#32) (s₀ s : State) (x3 y3 z3 : Limbs4)
    (hPre : GejDoublePre E stacks pres rPtr aPtr s₀) (hg30 : gprAt s₀ 30 = retPC)
    (hSt : DblState s₀ rPtr aPtr (gejDoubleFeStack stacks) s)
    (hX3 : FeMemAt s (dblSlot s₀.regs.SP_EL0 2) x3)
    (hY3 : FeMemAt s (dblSlot s₀.regs.SP_EL0 1) y3)
    (hZ3 : FeMemAt s (dblSlot s₀.regs.SP_EL0 0) z3) :
    Contract E (pcAt base 78) retPC (fun s' => s' = s)
      (fun t =>
        GejMemAt t rPtr { x := x3, y := y3, z := z3 } ∧
        CalleeSavedEq s₀ t ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InRange rPtr 96 q) s t) := by
  intro s' hAt heq; subst s'
  let g0 := s₀.regs.gpr; let sp0 := s₀.regs.SP_EL0
  let g := s.regs.gpr; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g (sp0 - 224#64) none V s := by rw [← hSt.sp]; exact atState_of_walk hSt.walk
  have hg19 : g[19] = rPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hSt.x19
  have hspGe : 224 ≤ sp0.toNat := hPre.spGe224
  have hspLow : sp0.toNat ≤ 2 ^ 55 := hPre.spLow
  have hsub224 : (sp0 - 224#64).toNat = sp0.toNat - 224 := sp_sub_toNat hspGe
  have hFrLow : (sp0 - 224#64).toNat + 224 ≤ 2 ^ 55 := by rw [hsub224]; omega
  have hr := dbl_b19_regs base (sp0 - 224#64) g none V
    x3.d0 x3.d1 g0[29] g0[30] x3.d2 x3.d3 y3.d0 y3.d1 y3.d2 y3.d3 z3.d2 z3.d3 z3.d0 z3.d1 g0[20] g0[19] rPtr hg19
  have hb80 : baseOf (b19_g_80 base g (sp0 - 224#64) none V x3.d0 x3.d1 g0[29] g0[30] x3.d2 x3.d3 y3.d0 y3.d1 y3.d2 y3.d3 z3.d2 z3.d3 z3.d0 z3.d1 g0[20] g0[19]) (sp0 - 224#64) 19#5 = rPtr := by
    rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.1
  have hb82 : baseOf (b19_g_82 base g (sp0 - 224#64) none V x3.d0 x3.d1 g0[29] g0[30] x3.d2 x3.d3 y3.d0 y3.d1 y3.d2 y3.d3 z3.d2 z3.d3 z3.d0 z3.d1 g0[20] g0[19]) (sp0 - 224#64) 19#5 = rPtr := by
    rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.1
  have hb84 : baseOf (b19_g_84 base g (sp0 - 224#64) none V x3.d0 x3.d1 g0[29] g0[30] x3.d2 x3.d3 y3.d0 y3.d1 y3.d2 y3.d3 z3.d2 z3.d3 z3.d0 z3.d1 g0[20] g0[19]) (sp0 - 224#64) 19#5 = rPtr := by
    rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.1
  have hb86 : baseOf (b19_g_86 base g (sp0 - 224#64) none V x3.d0 x3.d1 g0[29] g0[30] x3.d2 x3.d3 y3.d0 y3.d1 y3.d2 y3.d3 z3.d2 z3.d3 z3.d0 z3.d1 g0[20] g0[19]) (sp0 - 224#64) 19#5 = rPtr := by
    rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.1
  have hb88 : baseOf (b19_g_88 base g (sp0 - 224#64) none V x3.d0 x3.d1 g0[29] g0[30] x3.d2 x3.d3 y3.d0 y3.d1 y3.d2 y3.d3 z3.d2 z3.d3 z3.d0 z3.d1 g0[20] g0[19]) (sp0 - 224#64) 19#5 = rPtr := by
    rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb90 : baseOf (b19_g_90 base g (sp0 - 224#64) none V x3.d0 x3.d1 g0[29] g0[30] x3.d2 x3.d3 y3.d0 y3.d1 y3.d2 y3.d3 z3.d2 z3.d3 z3.d0 z3.d1 g0[20] g0[19]) (sp0 - 224#64) 19#5 = rPtr := by
    rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- All 6 patches in block 19 write into [rPtr, rPtr+96), so they leave all addresses outside [rPtr, rPtr+96) untouched
  have hsubR : ∀ {k : Nat}, k < 6 → ∀ q, InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 q → InRange rPtr 96 q :=
    fun {k} hk _ h => inRange_sub (off := 16 * k) (len := 16) (total := 96) (by omega) h
  have hV81_out : ∀ q, ¬ InRange rPtr 96 q →
      b19_V_81 base g (sp0 - 224#64) none V x3.d0 x3.d1 g0[29] g0[30] x3.d2 x3.d3 y3.d0 y3.d1 y3.d2 y3.d3 z3.d2 z3.d3 z3.d0 z3.d1 g0[20] g0[19] q = V q := by
    intro q hq; unfold b19_V_81; rw [hb80, dbl_b19_stp_off0]
    exact patch_outside (fun h => hq (hsubR (k := 0) (by omega) q h))
  have hV83_out : ∀ q, ¬ InRange rPtr 96 q →
      b19_V_83 base g (sp0 - 224#64) none V x3.d0 x3.d1 g0[29] g0[30] x3.d2 x3.d3 y3.d0 y3.d1 y3.d2 y3.d3 z3.d2 z3.d3 z3.d0 z3.d1 g0[20] g0[19] q = V q := by
    intro q hq; unfold b19_V_83; rw [hb82, dbl_b19_stp_off16]
    rw [patch_outside (fun h => hq (hsubR (k := 1) (by omega) q h))]; exact hV81_out q hq
  have hV85_out : ∀ q, ¬ InRange rPtr 96 q →
      b19_V_85 base g (sp0 - 224#64) none V x3.d0 x3.d1 g0[29] g0[30] x3.d2 x3.d3 y3.d0 y3.d1 y3.d2 y3.d3 z3.d2 z3.d3 z3.d0 z3.d1 g0[20] g0[19] q = V q := by
    intro q hq; unfold b19_V_85; rw [hb84, dbl_b19_stp_off32]
    rw [patch_outside (fun h => hq (hsubR (k := 2) (by omega) q h))]; exact hV83_out q hq
  have hV87_out : ∀ q, ¬ InRange rPtr 96 q →
      b19_V_87 base g (sp0 - 224#64) none V x3.d0 x3.d1 g0[29] g0[30] x3.d2 x3.d3 y3.d0 y3.d1 y3.d2 y3.d3 z3.d2 z3.d3 z3.d0 z3.d1 g0[20] g0[19] q = V q := by
    intro q hq; unfold b19_V_87; rw [hb86, dbl_b19_stp_off48]
    rw [patch_outside (fun h => hq (hsubR (k := 3) (by omega) q h))]; exact hV85_out q hq
  have hV89_out : ∀ q, ¬ InRange rPtr 96 q →
      b19_V_89 base g (sp0 - 224#64) none V x3.d0 x3.d1 g0[29] g0[30] x3.d2 x3.d3 y3.d0 y3.d1 y3.d2 y3.d3 z3.d2 z3.d3 z3.d0 z3.d1 g0[20] g0[19] q = V q := by
    intro q hq; unfold b19_V_89; rw [hb88, dbl_b19_stp_off80]
    rw [patch_outside (fun h => hq (hsubR (k := 5) (by omega) q h))]; exact hV87_out q hq
  have hV91_out : ∀ q, ¬ InRange rPtr 96 q →
      b19_V_91 base g (sp0 - 224#64) none V x3.d0 x3.d1 g0[29] g0[30] x3.d2 x3.d3 y3.d0 y3.d1 y3.d2 y3.d3 z3.d2 z3.d3 z3.d0 z3.d1 g0[20] g0[19] q = V q := by
    intro q hq; unfold b19_V_91; rw [hb90, dbl_b19_stp_off64]
    rw [patch_outside (fun h => hq (hsubR (k := 4) (by omega) q h))]; exact hV89_out q hq
  -- Pair16 byte views of x3, y3, z3 and saved frame
  have hxP := pair16_of_feMemAt hX3
  have hyP := pair16_of_feMemAt hY3
  have hzP := pair16_of_feMemAt hZ3
  have hNormAt : ∀ (off : Nat), off + 16 ≤ 224 → ∀ j < 16,
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (sp0 - 224#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off ho j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hPre.frameNormal (off + j) (by omega)
  have hLowAt : ∀ (off : Nat), off + 16 ≤ 224 → (sp0 - 224#64 + BitVec.ofNat 64 off).toNat + 16 ≤ 2 ^ 55 := by
    intro off ho; rw [BitVec.toNat_add, BitVec.toNat_ofNat, hsub224, Nat.mod_eq_of_lt (by omega)]; omega
  have hNotR_fr : ∀ (off : Nat), off + 16 ≤ 224 → ∀ j < 16,
      ¬ InRange rPtr 96 (sp0 - 224#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off ho j hj hr'
    exact hPre.rDisjFrame _ hr' ⟨off + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  have hsp_al : ((sp0 - 224#64) != ArmFull.Functions.Align_bits (sp0 - 224#64) 16) = false := hPre.sp224Align
  -- Prove Block19Ok
  have hOk19 : Block19Ok E s₀ base g (sp0 - 224#64) none V
      x3.d0 x3.d1 g0[29] g0[30] x3.d2 x3.d3 y3.d0 y3.d1 y3.d2 y3.d3 z3.d2 z3.d3 z3.d0 z3.d1 g0[20] g0[19] := by
    refine ⟨?_, fun _ => hsp_al, ?_, fun _ => hsp_al, ?_, ?_, ?_, fun _ => hsp_al, ?_, ?_,
            ?_, fun _ => hsp_al, ?_, ?_, ?_, fun _ => hsp_al, ?_, ?_,
            ?_, fun _ => hsp_al, ?_, ?_, ?_, fun _ => hsp_al, ?_, ?_, ?_, fun _ => hsp_al⟩
    · rw [baseOf_sp, dbl_b19_ldp_off64]
      refine ⟨fun j hj => ?_, hNormAt 64 (by omega), hLowAt 64 (by omega)⟩
      dsimp only [V]; rw [el0ReadByte_seeReset]; exact hxP.1 j hj
    · rw [baseOf_sp, dbl_b19_ldp_off192]
      refine ⟨fun j hj => ?_, hNormAt 192 (by omega), hLowAt 192 (by omega)⟩
      dsimp only [V]; rw [el0ReadByte_seeReset, dbl_sp_add192]
      have h := hSt.frame.1 j hj; rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)] at h; exact h
    · rw [hb80, dbl_b19_stp_off0]; exact hPre.rWr 0 (by omega)
    · rw [hb80, dbl_b19_stp_off0]; exact hPre.rAl 0 (by omega)
    · rw [baseOf_sp, dbl_b19_ldp_off80]
      refine ⟨fun j hj => ?_, hNormAt 80 (by omega), hLowAt 80 (by omega)⟩
      rw [hV81_out _ (hNotR_fr 80 (by omega) j hj)]; dsimp only [V]; rw [el0ReadByte_seeReset]
      have h := hxP.2 j hj; unfold dblSlot at h; rwa [dbl_slot2_16] at h
    · rw [hb82, dbl_b19_stp_off16]; exact hPre.rWr 1 (by omega)
    · rw [hb82, dbl_b19_stp_off16]; exact hPre.rAl 1 (by omega)
    · rw [baseOf_sp, dbl_b19_ldp_off32]
      refine ⟨fun j hj => ?_, hNormAt 32 (by omega), hLowAt 32 (by omega)⟩
      rw [hV83_out _ (hNotR_fr 32 (by omega) j hj)]; dsimp only [V]; rw [el0ReadByte_seeReset]; exact hyP.1 j hj
    · rw [hb84, dbl_b19_stp_off32]; exact hPre.rWr 2 (by omega)
    · rw [hb84, dbl_b19_stp_off32]; exact hPre.rAl 2 (by omega)
    · rw [baseOf_sp, dbl_b19_ldp_off48]
      refine ⟨fun j hj => ?_, hNormAt 48 (by omega), hLowAt 48 (by omega)⟩
      rw [hV85_out _ (hNotR_fr 48 (by omega) j hj)]; dsimp only [V]; rw [el0ReadByte_seeReset]
      have h := hyP.2 j hj; unfold dblSlot at h; rwa [dbl_slot1_16] at h
    · rw [hb86, dbl_b19_stp_off48]; exact hPre.rWr 3 (by omega)
    · rw [hb86, dbl_b19_stp_off48]; exact hPre.rAl 3 (by omega)
    · rw [baseOf_sp, dbl_b19_ldp_off16]
      refine ⟨fun j hj => ?_, hNormAt 16 (by omega), hLowAt 16 (by omega)⟩
      rw [hV87_out _ (hNotR_fr 16 (by omega) j hj)]; dsimp only [V]; rw [el0ReadByte_seeReset]
      have h := hzP.2 j hj; unfold dblSlot at h; rwa [dbl_slot0_16] at h
    · rw [hb88, dbl_b19_stp_off80]; exact hPre.rWr 5 (by omega)
    · rw [hb88, dbl_b19_stp_off80]; exact hPre.rAl 5 (by omega)
    · rw [baseOf_sp, dbl_b19_ldp_off0]
      refine ⟨fun j hj => ?_, hNormAt 0 (by omega), hLowAt 0 (by omega)⟩
      rw [hV89_out _ (hNotR_fr 0 (by omega) j hj)]; dsimp only [V]; rw [el0ReadByte_seeReset]; exact hzP.1 j hj
    · rw [hb90, dbl_b19_stp_off64]; exact hPre.rWr 4 (by omega)
    · rw [hb90, dbl_b19_stp_off64]; exact hPre.rAl 4 (by omega)
    · rw [baseOf_sp, dbl_b19_ldp_off208]
      refine ⟨fun j hj => ?_, hNormAt 208 (by omega), hLowAt 208 (by omega)⟩
      rw [hV91_out _ (hNotR_fr 208 (by omega) j hj)]; dsimp only [V]; rw [el0ReadByte_seeReset, dbl_sp_add208]
      have h := hSt.frame.2 j hj; rw [gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)] at h; exact h
  obtain ⟨n19, s1, r19, hAt1, hSt1⟩ :=
    block19 E good det s₀ base g (sp0 - 224#64) none V
      x3.d0 x3.d1 g0[29] g0[30] x3.d2 x3.d3 y3.d0 y3.d1 y3.d2 y3.d3 z3.d2 z3.d3 z3.d0 z3.d1 g0[20] g0[19] hCode hOk19 s hAt hS
  dsimp only [atSnap, block19_out] at hSt1
  obtain ⟨retW, hRetMem⟩ := hPre.retMapped
  rw [hg30] at hRetMem
  have hlr : (b19_g_92 base g (sp0 - 224#64) none V x3.d0 x3.d1 g0[29] g0[30] x3.d2 x3.d3 y3.d0 y3.d1 y3.d2 y3.d3 z3.d2 z3.d3 z3.d0 z3.d1 g0[20] g0[19])[30] = retPC := by
    rw [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← gprAt_eq_getElem (by decide)]; exact hg30
  have cRet := stepRetSnap good det hRetCode hRetMem hlr
    (s₀ := s₀)
    (g := b19_g_92 base g (sp0 - 224#64) none V x3.d0 x3.d1 g0[29] g0[30] x3.d2 x3.d3 y3.d0 y3.d1 y3.d2 y3.d3 z3.d2 z3.d3 z3.d0 z3.d1 g0[20] g0[19])
    (sp := b19_sp_93 base g (sp0 - 224#64) none V x3.d0 x3.d1 g0[29] g0[30] x3.d2 x3.d3 y3.d0 y3.d1 y3.d2 y3.d3 z3.d2 z3.d3 z3.d0 z3.d1 g0[20] g0[19])
    (fl := none)
    (V := b19_V_91 base g (sp0 - 224#64) none V x3.d0 x3.d1 g0[29] g0[30] x3.d2 x3.d3 y3.d0 y3.d1 y3.d2 y3.d3 z3.d2 z3.d3 z3.d0 z3.d1 g0[20] g0[19])
  obtain ⟨nret, t, rret, hAtRet, hStRet⟩ := cRet s1 hAt1 hSt1
  have hm := dbl_b19_mem base (sp0 - 224#64) g none V
    x3.d0 x3.d1 g0[29] g0[30] x3.d2 x3.d3 y3.d0 y3.d1 y3.d2 y3.d3 z3.d2 z3.d3 z3.d0 z3.d1 g0[20] g0[19] rPtr hg19 hPre.rLow
  have hUntR : ∀ {k : Nat}, k < 6 → ∀ j < 16, Untagged (rPtr + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 j) :=
    fun hk j hj => untagged_of_inRange hPre.rLow (hsubR hk _ ⟨j, hj, rfl⟩)
  refine ⟨n19 + nret, t, r19.append rret, hAtRet, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · -- FeMemAt t rPtr x3
    refine feMemAt_of_pair16 (fun j hj => ?_) (fun j hj => ?_)
    · have h0 := hUntR (k := 0) (by omega) j hj; simp only [Nat.mul_zero, BitVec.add_zero] at h0
      rw [el0ReadByte_of_atState hStRet h0]; exact hm.2.1 j hj
    · rw [el0ReadByte_of_atState hStRet (hUntR (k := 1) (by omega) j hj)]; exact hm.2.2.1 j hj
  · -- FeMemAt t (rPtr + 32) y3
    refine feMemAt_of_pair16 (fun j hj => ?_) (fun j hj => ?_)
    · rw [el0ReadByte_of_atState hStRet (hUntR (k := 2) (by omega) j hj)]; exact hm.2.2.2.1 j hj
    · rw [dbl_r32_16, el0ReadByte_of_atState hStRet (hUntR (k := 3) (by omega) j hj)]; exact hm.2.2.2.2.1 j hj
  · -- FeMemAt t (rPtr + 64) z3
    refine feMemAt_of_pair16 (fun j hj => ?_) (fun j hj => ?_)
    · rw [el0ReadByte_of_atState hStRet (hUntR (k := 4) (by omega) j hj)]; exact hm.2.2.2.2.2.1 j hj
    · rw [dbl_r64_16, el0ReadByte_of_atState hStRet (hUntR (k := 5) (by omega) j hj)]; exact hm.2.2.2.2.2.2 j hj
  · intro i hlo hhi
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hStRet hi, gprAt_eq_getElem hi]
    by_cases h19 : i = 19; · subst h19; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h20 : i = 20; · subst h20; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h29 : i = 29; · subst h29; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h30 : i = 30; · subst h30; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i hi (by omega) (by omega), ← gprAt_eq_getElem hi]
    exact (hSt.cs i (by omega) (by omega)).trans (gprAt_eq_getElem hi)
  · rw [hStRet.2.2.1]; unfold b19_sp_93
    rw [addImm_sp_val (pcAt base 92) (sp0 - 224#64) _ 31 224, dbl_sp_restore]
  · intro q ⟨hu, hq⟩
    rw [el0ReadByte_of_atState hStRet hu, hm.1 q hq, el0ReadByte_of_atState hS hu]

/-! ## Three Opaque Composition Phases (`0->32`, `32->59`, `59->78`) + Main Theorem -/

private theorem dbl_phase1 {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} {addrs : FeAddrs} {stacks : FeStacks} {pres : FePres}
    (hCode : CodeAt E base) (sites : GejDoubleSites E base addrs)
    (hFe : FeCallees E addrs stacks pres) (s₀ : State) (a : GejVal)
    (hPre : GejDoublePre E stacks pres rPtr aPtr s₀)
    (hg0 : gprAt s₀ 0 = rPtr) (hg1 : gprAt s₀ 1 = aPtr) (hGejA : GejMemAt s₀ aPtr a) :
    Contract E (pcAt base 0) (pcAt base 32) (fun s => s = s₀)
      (fun s =>
        DblState s₀ rPtr aPtr (gejDoubleFeStack stacks) s ∧
        ∃ z3_0 z3 t1_0 t2_0 t2_1 t2_2 t3_0 : Limbs4,
          FeMemAt s (dblSlot s₀.regs.SP_EL0 0) z3 ∧ FeCanonical z3 ∧
          FeMemAt s (dblSlot s₀.regs.SP_EL0 5) t1_0 ∧ FeCanonical t1_0 ∧
          FeMemAt s (dblSlot s₀.regs.SP_EL0 4) t2_2 ∧ FeCanonical t2_2 ∧
          FeMemAt s (dblSlot s₀.regs.SP_EL0 3) t3_0 ∧ FeCanonical t3_0 ∧
          z3_0.val % secpP = (a.y.val * a.z.val) % secpP ∧
          z3.val % secpP = (z3_0.val + z3_0.val) % secpP ∧
          t1_0.val % secpP = (a.y.val * a.y.val) % secpP ∧
          t2_0.val % secpP = (a.x.val * t1_0.val) % secpP ∧
          t2_1.val % secpP = (t2_0.val + t2_0.val) % secpP ∧
          t2_2.val % secpP = (t2_1.val + t2_1.val) % secpP ∧
          t3_0.val % secpP = (a.x.val * a.x.val) % secpP) := by
  intro s hAt hsEq; subst s
  let sp0 := s₀.regs.SP_EL0; let maxD := gejDoubleFeStack stacks
  have hd_mul : stacks.mul ≤ maxD := by dsimp only [maxD, gejDoubleFeStack]; omega
  have hd_sqr : stacks.sqr ≤ maxD := by dsimp only [maxD, gejDoubleFeStack]; omega
  have hd_add : stacks.add ≤ maxD := by dsimp only [maxD, gejDoubleFeStack]; omega
  have hLowA0  : aPtr.toNat + 32 ≤ 2 ^ 55 := by have := hPre.aLow; omega
  have hLowA32 : (aPtr + 32#64).toNat + 32 ≤ 2 ^ 55 := by have := hPre.aLow; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hLowA64 : (aPtr + 64#64).toNat + 32 ≤ 2 ^ 55 := by have := hPre.aLow; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hLowS : ∀ k < 7, (dblSlot sp0 k).toNat + 32 ≤ 2 ^ 55 := fun _ hk => dbl_slot_low hPre.spGe224 hPre.spLow hk
  -- B0 + Call 1 (BL 9, mul): z3_0 = a.y * a.z -> slot 0
  obtain ⟨n0, s1, r0, hAt1, hSt1, hs1_0, hs1_1, hs1_2⟩ := dbl_b0_summary good det hCode s₀ hPre hg0 hg1 s₀ hAt rfl
  have hA1 := dblState_a hPre hGejA hSt1
  have cC1 := call_fe_mul good det sites.bl9 hFe.mul s₀ s1 (dblSlot sp0 0) (aPtr + 32#64) (aPtr + 64#64) a.y a.z
    (fun va => ¬ InRange (dblSlot sp0 0) 32 va ∧ ¬ InStackScratch (sp0 - 224#64) stacks.mul va)
    hSt1.walk hLowA32 hLowA64 (fun _ h => h.1) (fun va h => by rw [hSt1.sp]; exact h.2)
    (fun s' hW hLR hsp => hPre.fePreMul s' hW hLR (hsp.trans hSt1.sp) 0 (by omega) _ _ (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))) hs1_0 hs1_1 hs1_2 hA1.2.1 hA1.2.2
  rw [dbl_pcAt_step base 9] at cC1
  obtain ⟨nc1, s2, rc1, hAt2, hW2, ⟨z3_0, hZ30_2, hZ30_c, hz3_0⟩, hsp2, hs2_cs, hAg12⟩ := cC1 s1 hAt1 rfl
  have hSt2 := dblState_step_slot hPre hSt1 (by omega) hd_mul hW2 hsp2 hs2_cs hAg12
  -- B1 + Call 2 (BL 13, add): z3 = z3_0 + z3_0 -> slot 0
  obtain ⟨n1, s3, r1, hAt3, hSt3, hs3_0, hs3_1, hs3_2, hAg23⟩ := dbl_b1_summary good det hCode s₀ s2 hPre.spGe224 hPre.spLow hSt2 s2 hAt2 rfl
  have hZ30_3 := feMemAt_of_memAgree_all hZ30_2 hAg23 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have cC2 := call_fe_add good det sites.bl13 hFe.add s₀ s3 (dblSlot sp0 0) (dblSlot sp0 0) (dblSlot sp0 0) z3_0 z3_0
    (fun va => ¬ InRange (dblSlot sp0 0) 32 va ∧ ¬ InStackScratch (sp0 - 224#64) stacks.add va)
    hSt3.walk (hLowS 0 (by omega)) (hLowS 0 (by omega)) (fun _ h => h.1) (fun va h => by rw [hSt3.sp]; exact h.2)
    (fun s' hW hLR hsp => hPre.fePreAdd s' hW hLR (hsp.trans hSt3.sp) 0 (by omega) _ _ (Or.inl ⟨0, by omega, rfl⟩) (Or.inl ⟨0, by omega, rfl⟩)) hs3_0 hs3_1 hs3_2 hZ30_3 hZ30_3 hZ30_c hZ30_c
  rw [dbl_pcAt_step base 13] at cC2
  obtain ⟨nc2, s4, rc2, hAt4, hW4, ⟨z3, hZ3_4, hZ3_c, hz3⟩, hsp4, hs4_cs, hAg34⟩ := cC2 s3 hAt3 rfl
  have hSt4 := dblState_step_slot hPre hSt3 (by omega) hd_add hW4 hsp4 hs4_cs hAg34
  -- B2 + Call 3 (BL 16, sqr): t1_0 = a.y^2 -> slot 5
  obtain ⟨n2, s5, r2, hAt5, hSt5, hs5_0, hs5_1, hAg45⟩ := dbl_b2_summary good det hCode s₀ s4 hPre.spGe224 hPre.spLow hSt4 s4 hAt4 rfl
  have hZ3_5 := feMemAt_of_memAgree_all hZ3_4 hAg45 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hA5 := dblState_a hPre hGejA hSt5
  have cC3 := call_fe_sqr good det sites.bl16 hFe.sqr s₀ s5 (dblSlot sp0 5) (aPtr + 32#64) a.y
    (fun va => ¬ InRange (dblSlot sp0 5) 32 va ∧ ¬ InStackScratch (sp0 - 224#64) stacks.sqr va)
    hSt5.walk hLowA32 (fun _ h => h.1) (fun va h => by rw [hSt5.sp]; exact h.2)
    (fun s' hW hLR hsp => hPre.fePreSqr s' hW hLR (hsp.trans hSt5.sp) 5 (by omega) _ (Or.inr (Or.inr (Or.inl rfl)))) hs5_0 hs5_1 hA5.2.1
  rw [dbl_pcAt_step base 16] at cC3
  obtain ⟨nc3, s6, rc3, hAt6, hW6, ⟨t1_0, hT10_6, hT10_c, ht1_0⟩, hsp6, hs6_cs, hAg56⟩ := cC3 s5 hAt5 rfl
  have hSt6 := dblState_step_slot hPre hSt5 (by omega) hd_sqr hW6 hsp6 hs6_cs hAg56
  have hZ3_6 := dbl_keep_slot hPre (k := 5) (j := 0) (by omega) (by omega) (by omega) hd_sqr hZ3_5 hAg56
  -- B3 + Call 4 (BL 20, mul): t2_0 = a.x * t1_0 -> slot 4
  obtain ⟨n3, s7, r3, hAt7, hSt7, hs7_0, hs7_1, hs7_2, hAg67⟩ := dbl_b3_summary good det hCode s₀ s6 hPre.spGe224 hPre.spLow hSt6 s6 hAt6 rfl
  have hZ3_7  := feMemAt_of_memAgree_all hZ3_6 hAg67 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT10_7 := feMemAt_of_memAgree_all hT10_6 hAg67 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hA7 := dblState_a hPre hGejA hSt7
  have cC4 := call_fe_mul good det sites.bl20 hFe.mul s₀ s7 (dblSlot sp0 4) aPtr (dblSlot sp0 5) a.x t1_0
    (fun va => ¬ InRange (dblSlot sp0 4) 32 va ∧ ¬ InStackScratch (sp0 - 224#64) stacks.mul va)
    hSt7.walk hLowA0 (hLowS 5 (by omega)) (fun _ h => h.1) (fun va h => by rw [hSt7.sp]; exact h.2)
    (fun s' hW hLR hsp => hPre.fePreMul s' hW hLR (hsp.trans hSt7.sp) 4 (by omega) _ _ (Or.inr (Or.inl rfl)) (Or.inl ⟨5, by omega, rfl⟩)) hs7_0 hs7_1 hs7_2 hA7.1 hT10_7
  rw [dbl_pcAt_step base 20] at cC4
  obtain ⟨nc4, s8, rc4, hAt8, hW8, ⟨t2_0, hT20_8, hT20_c, ht2_0⟩, hsp8, hs8_cs, hAg78⟩ := cC4 s7 hAt7 rfl
  have hSt8 := dblState_step_slot hPre hSt7 (by omega) hd_mul hW8 hsp8 hs8_cs hAg78
  have hZ3_8  := dbl_keep_slot hPre (k := 4) (j := 0) (by omega) (by omega) (by omega) hd_mul hZ3_7 hAg78
  have hT10_8 := dbl_keep_slot hPre (k := 4) (j := 5) (by omega) (by omega) (by omega) hd_mul hT10_7 hAg78
  -- B4 + Call 5 (BL 24, add): t2_1 = t2_0 + t2_0 -> slot 4
  obtain ⟨n4, s9, r4, hAt9, hSt9, hs9_0, hs9_1, hs9_2, hAg89⟩ := dbl_b4_summary good det hCode s₀ s8 hPre.spGe224 hPre.spLow hSt8 s8 hAt8 rfl
  have hZ3_9  := feMemAt_of_memAgree_all hZ3_8 hAg89 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT10_9 := feMemAt_of_memAgree_all hT10_8 hAg89 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT20_9 := feMemAt_of_memAgree_all hT20_8 hAg89 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have cC5 := call_fe_add good det sites.bl24 hFe.add s₀ s9 (dblSlot sp0 4) (dblSlot sp0 4) (dblSlot sp0 4) t2_0 t2_0
    (fun va => ¬ InRange (dblSlot sp0 4) 32 va ∧ ¬ InStackScratch (sp0 - 224#64) stacks.add va)
    hSt9.walk (hLowS 4 (by omega)) (hLowS 4 (by omega)) (fun _ h => h.1) (fun va h => by rw [hSt9.sp]; exact h.2)
    (fun s' hW hLR hsp => hPre.fePreAdd s' hW hLR (hsp.trans hSt9.sp) 4 (by omega) _ _ (Or.inl ⟨4, by omega, rfl⟩) (Or.inl ⟨4, by omega, rfl⟩)) hs9_0 hs9_1 hs9_2 hT20_9 hT20_9 hT20_c hT20_c
  rw [dbl_pcAt_step base 24] at cC5
  obtain ⟨nc5, s10, rc5, hAt10, hW10, ⟨t2_1, hT21_10, hT21_c, ht2_1⟩, hsp10, hs10_cs, hAg910⟩ := cC5 s9 hAt9 rfl
  have hSt10 := dblState_step_slot hPre hSt9 (by omega) hd_add hW10 hsp10 hs10_cs hAg910
  have hZ3_10  := dbl_keep_slot hPre (k := 4) (j := 0) (by omega) (by omega) (by omega) hd_add hZ3_9 hAg910
  have hT10_10 := dbl_keep_slot hPre (k := 4) (j := 5) (by omega) (by omega) (by omega) hd_add hT10_9 hAg910
  -- B5 + Call 6 (BL 28, add): t2_2 = t2_1 + t2_1 -> slot 4
  obtain ⟨n5, s11, r5, hAt11, hSt11, hs11_0, hs11_1, hs11_2, hAg1011⟩ := dbl_b5_summary good det hCode s₀ s10 hPre.spGe224 hPre.spLow hSt10 s10 hAt10 rfl
  have hZ3_11  := feMemAt_of_memAgree_all hZ3_10 hAg1011 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT10_11 := feMemAt_of_memAgree_all hT10_10 hAg1011 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT21_11 := feMemAt_of_memAgree_all hT21_10 hAg1011 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have cC6 := call_fe_add good det sites.bl28 hFe.add s₀ s11 (dblSlot sp0 4) (dblSlot sp0 4) (dblSlot sp0 4) t2_1 t2_1
    (fun va => ¬ InRange (dblSlot sp0 4) 32 va ∧ ¬ InStackScratch (sp0 - 224#64) stacks.add va)
    hSt11.walk (hLowS 4 (by omega)) (hLowS 4 (by omega)) (fun _ h => h.1) (fun va h => by rw [hSt11.sp]; exact h.2)
    (fun s' hW hLR hsp => hPre.fePreAdd s' hW hLR (hsp.trans hSt11.sp) 4 (by omega) _ _ (Or.inl ⟨4, by omega, rfl⟩) (Or.inl ⟨4, by omega, rfl⟩)) hs11_0 hs11_1 hs11_2 hT21_11 hT21_11 hT21_c hT21_c
  rw [dbl_pcAt_step base 28] at cC6
  obtain ⟨nc6, s12, rc6, hAt12, hW12, ⟨t2_2, hT22_12, hT22_c, ht2_2⟩, hsp12, hs12_cs, hAg1112⟩ := cC6 s11 hAt11 rfl
  have hSt12 := dblState_step_slot hPre hSt11 (by omega) hd_add hW12 hsp12 hs12_cs hAg1112
  have hZ3_12  := dbl_keep_slot hPre (k := 4) (j := 0) (by omega) (by omega) (by omega) hd_add hZ3_11 hAg1112
  have hT10_12 := dbl_keep_slot hPre (k := 4) (j := 5) (by omega) (by omega) (by omega) hd_add hT10_11 hAg1112
  -- B6 + Call 7 (BL 31, sqr): t3_0 = a.x^2 -> slot 3
  obtain ⟨n6, s13, r6, hAt13, hSt13, hs13_0, hs13_1, hAg1213⟩ := dbl_b6_summary good det hCode s₀ s12 hPre.spGe224 hPre.spLow hSt12 s12 hAt12 rfl
  have hZ3_13  := feMemAt_of_memAgree_all hZ3_12 hAg1213 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT10_13 := feMemAt_of_memAgree_all hT10_12 hAg1213 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT22_13 := feMemAt_of_memAgree_all hT22_12 hAg1213 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hA13 := dblState_a hPre hGejA hSt13
  have cC7 := call_fe_sqr good det sites.bl31 hFe.sqr s₀ s13 (dblSlot sp0 3) aPtr a.x
    (fun va => ¬ InRange (dblSlot sp0 3) 32 va ∧ ¬ InStackScratch (sp0 - 224#64) stacks.sqr va)
    hSt13.walk hLowA0 (fun _ h => h.1) (fun va h => by rw [hSt13.sp]; exact h.2)
    (fun s' hW hLR hsp => hPre.fePreSqr s' hW hLR (hsp.trans hSt13.sp) 3 (by omega) _ (Or.inr (Or.inl rfl))) hs13_0 hs13_1 hA13.1
  rw [dbl_pcAt_step base 31] at cC7
  obtain ⟨nc7, s14, rc7, hAt14, hW14, ⟨t3_0, hT30_14, hT30_c, ht3_0⟩, hsp14, hs14_cs, hAg1314⟩ := cC7 s13 hAt13 rfl
  have hSt14 := dblState_step_slot hPre hSt13 (by omega) hd_sqr hW14 hsp14 hs14_cs hAg1314
  have hZ3_14  := dbl_keep_slot hPre (k := 3) (j := 0) (by omega) (by omega) (by omega) hd_sqr hZ3_13 hAg1314
  have hT10_14 := dbl_keep_slot hPre (k := 3) (j := 5) (by omega) (by omega) (by omega) hd_sqr hT10_13 hAg1314
  have hT22_14 := dbl_keep_slot hPre (k := 3) (j := 4) (by omega) (by omega) (by omega) hd_sqr hT22_13 hAg1314
  refine ⟨n0 + nc1 + n1 + nc2 + n2 + nc3 + n3 + nc4 + n4 + nc5 + n5 + nc6 + n6 + nc7, s14,
    (((((((((((((r0.append rc1).append r1).append rc2).append r2).append rc3).append r3).append rc4).append r4).append rc5).append r5).append rc6).append r6).append rc7),
    hAt14, hSt14, z3_0, z3, t1_0, t2_0, t2_1, t2_2, t3_0,
    hZ3_14, hZ3_c, hT10_14, hT10_c, hT22_14, hT22_c, hT30_14, hT30_c,
    hz3_0, hz3, ht1_0, ht2_0, ht2_1, ht2_2, ht3_0⟩

private theorem dbl_phase2 {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} {addrs : FeAddrs} {stacks : FeStacks} {pres : FePres}
    (hCode : CodeAt E base) (sites : GejDoubleSites E base addrs)
    (hFe : FeCallees E addrs stacks pres) (s₀ s14 : State)
    (z3 t1_0 t2_2 t3_0 : Limbs4)
    (hPre : GejDoublePre E stacks pres rPtr aPtr s₀)
    (hSt14 : DblState s₀ rPtr aPtr (gejDoubleFeStack stacks) s14)
    (hZ3_14  : FeMemAt s14 (dblSlot s₀.regs.SP_EL0 0) z3)
    (hT10_14 : FeMemAt s14 (dblSlot s₀.regs.SP_EL0 5) t1_0)
    (hT22_14 : FeMemAt s14 (dblSlot s₀.regs.SP_EL0 4) t2_2) (hT22_c : FeCanonical t2_2)
    (hT30_14 : FeMemAt s14 (dblSlot s₀.regs.SP_EL0 3) t3_0) (hT30_c : FeCanonical t3_0) :
    Contract E (pcAt base 32) (pcAt base 59) (fun s => s = s14)
      (fun s =>
        DblState s₀ rPtr aPtr (gejDoubleFeStack stacks) s ∧
        ∃ x3_0 t3_1 x3_1 x3_2 x3_3 t2_3 y3_0 : Limbs4,
          FeMemAt s (dblSlot s₀.regs.SP_EL0 0) z3 ∧
          FeMemAt s (dblSlot s₀.regs.SP_EL0 5) t1_0 ∧
          FeMemAt s (dblSlot s₀.regs.SP_EL0 2) x3_3 ∧ FeCanonical x3_3 ∧
          FeMemAt s (dblSlot s₀.regs.SP_EL0 1) y3_0 ∧ FeCanonical y3_0 ∧
          x3_0.val % secpP = (t3_0.val + t3_0.val) % secpP ∧
          t3_1.val % secpP = (x3_0.val + t3_0.val) % secpP ∧
          x3_1.val % secpP = (t3_1.val * t3_1.val) % secpP ∧
          (x3_2.val + t2_2.val) % secpP = x3_1.val % secpP ∧
          (x3_3.val + t2_2.val) % secpP = x3_2.val % secpP ∧
          (t2_3.val + x3_3.val) % secpP = t2_2.val % secpP ∧
          y3_0.val % secpP = (t3_1.val * t2_3.val) % secpP) := by
  intro s hAt hsEq; subst s
  let sp0 := s₀.regs.SP_EL0; let maxD := gejDoubleFeStack stacks
  have hd_mul : stacks.mul ≤ maxD := by dsimp only [maxD, gejDoubleFeStack]; omega
  have hd_sqr : stacks.sqr ≤ maxD := by dsimp only [maxD, gejDoubleFeStack]; omega
  have hd_add : stacks.add ≤ maxD := by dsimp only [maxD, gejDoubleFeStack]; omega
  have hd_sub : stacks.sub ≤ maxD := by dsimp only [maxD, gejDoubleFeStack]; omega
  have hLowS : ∀ k < 7, (dblSlot sp0 k).toNat + 32 ≤ 2 ^ 55 := fun _ hk => dbl_slot_low hPre.spGe224 hPre.spLow hk
  -- B7 + Call 8 (BL 35, add): x3_0 = t3_0 + t3_0 -> slot 2
  obtain ⟨n7, s15, r7, hAt15, hSt15, hs15_0, hs15_1, hs15_2, hAg1415⟩ := dbl_b7_summary good det hCode s₀ s14 hPre.spGe224 hPre.spLow hSt14 s14 hAt rfl
  have hZ3_15  := feMemAt_of_memAgree_all hZ3_14 hAg1415 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT10_15 := feMemAt_of_memAgree_all hT10_14 hAg1415 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT22_15 := feMemAt_of_memAgree_all hT22_14 hAg1415 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT30_15 := feMemAt_of_memAgree_all hT30_14 hAg1415 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have cC8 := call_fe_add good det sites.bl35 hFe.add s₀ s15 (dblSlot sp0 2) (dblSlot sp0 3) (dblSlot sp0 3) t3_0 t3_0
    (fun va => ¬ InRange (dblSlot sp0 2) 32 va ∧ ¬ InStackScratch (sp0 - 224#64) stacks.add va)
    hSt15.walk (hLowS 3 (by omega)) (hLowS 3 (by omega)) (fun _ h => h.1) (fun va h => by rw [hSt15.sp]; exact h.2)
    (fun s' hW hLR hsp => hPre.fePreAdd s' hW hLR (hsp.trans hSt15.sp) 2 (by omega) _ _ (Or.inl ⟨3, by omega, rfl⟩) (Or.inl ⟨3, by omega, rfl⟩)) hs15_0 hs15_1 hs15_2 hT30_15 hT30_15 hT30_c hT30_c
  rw [dbl_pcAt_step base 35] at cC8
  obtain ⟨nc8, s16, rc8, hAt16, hW16, ⟨x3_0, hX30_16, hX30_c, hx3_0⟩, hsp16, hs16_cs, hAg1516⟩ := cC8 s15 hAt15 rfl
  have hSt16 := dblState_step_slot hPre hSt15 (by omega) hd_add hW16 hsp16 hs16_cs hAg1516
  have hZ3_16  := dbl_keep_slot hPre (k := 2) (j := 0) (by omega) (by omega) (by omega) hd_add hZ3_15 hAg1516
  have hT10_16 := dbl_keep_slot hPre (k := 2) (j := 5) (by omega) (by omega) (by omega) hd_add hT10_15 hAg1516
  have hT22_16 := dbl_keep_slot hPre (k := 2) (j := 4) (by omega) (by omega) (by omega) hd_add hT22_15 hAg1516
  have hT30_16 := dbl_keep_slot hPre (k := 2) (j := 3) (by omega) (by omega) (by omega) hd_add hT30_15 hAg1516
  -- B8 + Call 9 (BL 39, add): t3_1 = x3_0 + t3_0 -> slot 3
  obtain ⟨n8, s17, r8, hAt17, hSt17, hs17_0, hs17_1, hs17_2, hAg1617⟩ := dbl_b8_summary good det hCode s₀ s16 hPre.spGe224 hPre.spLow hSt16 s16 hAt16 rfl
  have hZ3_17  := feMemAt_of_memAgree_all hZ3_16 hAg1617 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT10_17 := feMemAt_of_memAgree_all hT10_16 hAg1617 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT22_17 := feMemAt_of_memAgree_all hT22_16 hAg1617 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT30_17 := feMemAt_of_memAgree_all hT30_16 hAg1617 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hX30_17 := feMemAt_of_memAgree_all hX30_16 hAg1617 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have cC9 := call_fe_add good det sites.bl39 hFe.add s₀ s17 (dblSlot sp0 3) (dblSlot sp0 2) (dblSlot sp0 3) x3_0 t3_0
    (fun va => ¬ InRange (dblSlot sp0 3) 32 va ∧ ¬ InStackScratch (sp0 - 224#64) stacks.add va)
    hSt17.walk (hLowS 2 (by omega)) (hLowS 3 (by omega)) (fun _ h => h.1) (fun va h => by rw [hSt17.sp]; exact h.2)
    (fun s' hW hLR hsp => hPre.fePreAdd s' hW hLR (hsp.trans hSt17.sp) 3 (by omega) _ _ (Or.inl ⟨2, by omega, rfl⟩) (Or.inl ⟨3, by omega, rfl⟩)) hs17_0 hs17_1 hs17_2 hX30_17 hT30_17 hX30_c hT30_c
  rw [dbl_pcAt_step base 39] at cC9
  obtain ⟨nc9, s18, rc9, hAt18, hW18, ⟨t3_1, hT31_18, _, ht3_1⟩, hsp18, hs18_cs, hAg1718⟩ := cC9 s17 hAt17 rfl
  have hSt18 := dblState_step_slot hPre hSt17 (by omega) hd_add hW18 hsp18 hs18_cs hAg1718
  have hZ3_18  := dbl_keep_slot hPre (k := 3) (j := 0) (by omega) (by omega) (by omega) hd_add hZ3_17 hAg1718
  have hT10_18 := dbl_keep_slot hPre (k := 3) (j := 5) (by omega) (by omega) (by omega) hd_add hT10_17 hAg1718
  have hT22_18 := dbl_keep_slot hPre (k := 3) (j := 4) (by omega) (by omega) (by omega) hd_add hT22_17 hAg1718
  -- B9 + Call 10 (BL 42, sqr): x3_1 = t3_1^2 -> slot 2
  obtain ⟨n9, s19, r9, hAt19, hSt19, hs19_0, hs19_1, hAg1819⟩ := dbl_b9_summary good det hCode s₀ s18 hPre.spGe224 hPre.spLow hSt18 s18 hAt18 rfl
  have hZ3_19  := feMemAt_of_memAgree_all hZ3_18 hAg1819 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT10_19 := feMemAt_of_memAgree_all hT10_18 hAg1819 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT22_19 := feMemAt_of_memAgree_all hT22_18 hAg1819 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT31_19 := feMemAt_of_memAgree_all hT31_18 hAg1819 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have cC10 := call_fe_sqr good det sites.bl42 hFe.sqr s₀ s19 (dblSlot sp0 2) (dblSlot sp0 3) t3_1
    (fun va => ¬ InRange (dblSlot sp0 2) 32 va ∧ ¬ InStackScratch (sp0 - 224#64) stacks.sqr va)
    hSt19.walk (hLowS 3 (by omega)) (fun _ h => h.1) (fun va h => by rw [hSt19.sp]; exact h.2)
    (fun s' hW hLR hsp => hPre.fePreSqr s' hW hLR (hsp.trans hSt19.sp) 2 (by omega) _ (Or.inl ⟨3, by omega, rfl⟩)) hs19_0 hs19_1 hT31_19
  rw [dbl_pcAt_step base 42] at cC10
  obtain ⟨nc10, s20, rc10, hAt20, hW20, ⟨x3_1, hX31_20, hX31_c, hx3_1⟩, hsp20, hs20_cs, hAg1920⟩ := cC10 s19 hAt19 rfl
  have hSt20 := dblState_step_slot hPre hSt19 (by omega) hd_sqr hW20 hsp20 hs20_cs hAg1920
  have hZ3_20  := dbl_keep_slot hPre (k := 2) (j := 0) (by omega) (by omega) (by omega) hd_sqr hZ3_19 hAg1920
  have hT10_20 := dbl_keep_slot hPre (k := 2) (j := 5) (by omega) (by omega) (by omega) hd_sqr hT10_19 hAg1920
  have hT22_20 := dbl_keep_slot hPre (k := 2) (j := 4) (by omega) (by omega) (by omega) hd_sqr hT22_19 hAg1920
  have hT31_20 := dbl_keep_slot hPre (k := 2) (j := 3) (by omega) (by omega) (by omega) hd_sqr hT31_19 hAg1920
  -- B10 + Call 11 (BL 46, sub): x3_2 = x3_1 - t2_2 -> slot 2
  obtain ⟨n10, s21, r10, hAt21, hSt21, hs21_0, hs21_1, hs21_2, hAg2021⟩ := dbl_b10_summary good det hCode s₀ s20 hPre.spGe224 hPre.spLow hSt20 s20 hAt20 rfl
  have hZ3_21  := feMemAt_of_memAgree_all hZ3_20 hAg2021 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT10_21 := feMemAt_of_memAgree_all hT10_20 hAg2021 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT22_21 := feMemAt_of_memAgree_all hT22_20 hAg2021 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT31_21 := feMemAt_of_memAgree_all hT31_20 hAg2021 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hX31_21 := feMemAt_of_memAgree_all hX31_20 hAg2021 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have cC11 := call_fe_sub good det sites.bl46 hFe.sub s₀ s21 (dblSlot sp0 2) (dblSlot sp0 2) (dblSlot sp0 4) x3_1 t2_2
    (fun va => ¬ InRange (dblSlot sp0 2) 32 va ∧ ¬ InStackScratch (sp0 - 224#64) stacks.sub va)
    hSt21.walk (hLowS 2 (by omega)) (hLowS 4 (by omega)) (fun _ h => h.1) (fun va h => by rw [hSt21.sp]; exact h.2)
    (fun s' hW hLR hsp => hPre.fePreSub s' hW hLR (hsp.trans hSt21.sp) 2 (by omega) _ _ (Or.inl ⟨2, by omega, rfl⟩) (Or.inl ⟨4, by omega, rfl⟩)) hs21_0 hs21_1 hs21_2 hX31_21 hT22_21 hX31_c hT22_c
  rw [dbl_pcAt_step base 46] at cC11
  obtain ⟨nc11, s22, rc11, hAt22, hW22, ⟨x3_2, hX32_22, hX32_c, hx3_2⟩, hsp22, hs22_cs, hAg2122⟩ := cC11 s21 hAt21 rfl
  have hSt22 := dblState_step_slot hPre hSt21 (by omega) hd_sub hW22 hsp22 hs22_cs hAg2122
  have hZ3_22  := dbl_keep_slot hPre (k := 2) (j := 0) (by omega) (by omega) (by omega) hd_sub hZ3_21 hAg2122
  have hT10_22 := dbl_keep_slot hPre (k := 2) (j := 5) (by omega) (by omega) (by omega) hd_sub hT10_21 hAg2122
  have hT22_22 := dbl_keep_slot hPre (k := 2) (j := 4) (by omega) (by omega) (by omega) hd_sub hT22_21 hAg2122
  have hT31_22 := dbl_keep_slot hPre (k := 2) (j := 3) (by omega) (by omega) (by omega) hd_sub hT31_21 hAg2122
  -- B11 + Call 12 (BL 50, sub): x3_3 = x3_2 - t2_2 -> slot 2
  obtain ⟨n11, s23, r11, hAt23, hSt23, hs23_0, hs23_1, hs23_2, hAg2223⟩ := dbl_b11_summary good det hCode s₀ s22 hPre.spGe224 hPre.spLow hSt22 s22 hAt22 rfl
  have hZ3_23  := feMemAt_of_memAgree_all hZ3_22 hAg2223 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT10_23 := feMemAt_of_memAgree_all hT10_22 hAg2223 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT22_23 := feMemAt_of_memAgree_all hT22_22 hAg2223 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT31_23 := feMemAt_of_memAgree_all hT31_22 hAg2223 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hX32_23 := feMemAt_of_memAgree_all hX32_22 hAg2223 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have cC12 := call_fe_sub good det sites.bl50 hFe.sub s₀ s23 (dblSlot sp0 2) (dblSlot sp0 2) (dblSlot sp0 4) x3_2 t2_2
    (fun va => ¬ InRange (dblSlot sp0 2) 32 va ∧ ¬ InStackScratch (sp0 - 224#64) stacks.sub va)
    hSt23.walk (hLowS 2 (by omega)) (hLowS 4 (by omega)) (fun _ h => h.1) (fun va h => by rw [hSt23.sp]; exact h.2)
    (fun s' hW hLR hsp => hPre.fePreSub s' hW hLR (hsp.trans hSt23.sp) 2 (by omega) _ _ (Or.inl ⟨2, by omega, rfl⟩) (Or.inl ⟨4, by omega, rfl⟩)) hs23_0 hs23_1 hs23_2 hX32_23 hT22_23 hX32_c hT22_c
  rw [dbl_pcAt_step base 50] at cC12
  obtain ⟨nc12, s24, rc12, hAt24, hW24, ⟨x3_3, hX33_24, hX33_c, hx3_3⟩, hsp24, hs24_cs, hAg2324⟩ := cC12 s23 hAt23 rfl
  have hSt24 := dblState_step_slot hPre hSt23 (by omega) hd_sub hW24 hsp24 hs24_cs hAg2324
  have hZ3_24  := dbl_keep_slot hPre (k := 2) (j := 0) (by omega) (by omega) (by omega) hd_sub hZ3_23 hAg2324
  have hT10_24 := dbl_keep_slot hPre (k := 2) (j := 5) (by omega) (by omega) (by omega) hd_sub hT10_23 hAg2324
  have hT22_24 := dbl_keep_slot hPre (k := 2) (j := 4) (by omega) (by omega) (by omega) hd_sub hT22_23 hAg2324
  have hT31_24 := dbl_keep_slot hPre (k := 2) (j := 3) (by omega) (by omega) (by omega) hd_sub hT31_23 hAg2324
  -- B12 + Call 13 (BL 54, sub): t2_3 = t2_2 - x3_3 -> slot 4
  obtain ⟨n12, s25, r12, hAt25, hSt25, hs25_0, hs25_1, hs25_2, hAg2425⟩ := dbl_b12_summary good det hCode s₀ s24 hPre.spGe224 hPre.spLow hSt24 s24 hAt24 rfl
  have hZ3_25  := feMemAt_of_memAgree_all hZ3_24 hAg2425 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT10_25 := feMemAt_of_memAgree_all hT10_24 hAg2425 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT22_25 := feMemAt_of_memAgree_all hT22_24 hAg2425 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT31_25 := feMemAt_of_memAgree_all hT31_24 hAg2425 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hX33_25 := feMemAt_of_memAgree_all hX33_24 hAg2425 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have cC13 := call_fe_sub good det sites.bl54 hFe.sub s₀ s25 (dblSlot sp0 4) (dblSlot sp0 4) (dblSlot sp0 2) t2_2 x3_3
    (fun va => ¬ InRange (dblSlot sp0 4) 32 va ∧ ¬ InStackScratch (sp0 - 224#64) stacks.sub va)
    hSt25.walk (hLowS 4 (by omega)) (hLowS 2 (by omega)) (fun _ h => h.1) (fun va h => by rw [hSt25.sp]; exact h.2)
    (fun s' hW hLR hsp => hPre.fePreSub s' hW hLR (hsp.trans hSt25.sp) 4 (by omega) _ _ (Or.inl ⟨4, by omega, rfl⟩) (Or.inl ⟨2, by omega, rfl⟩)) hs25_0 hs25_1 hs25_2 hT22_25 hX33_25 hT22_c hX33_c
  rw [dbl_pcAt_step base 54] at cC13
  obtain ⟨nc13, s26, rc13, hAt26, hW26, ⟨t2_3, hT23_26, _, ht2_3⟩, hsp26, hs26_cs, hAg2526⟩ := cC13 s25 hAt25 rfl
  have hSt26 := dblState_step_slot hPre hSt25 (by omega) hd_sub hW26 hsp26 hs26_cs hAg2526
  have hZ3_26  := dbl_keep_slot hPre (k := 4) (j := 0) (by omega) (by omega) (by omega) hd_sub hZ3_25 hAg2526
  have hT10_26 := dbl_keep_slot hPre (k := 4) (j := 5) (by omega) (by omega) (by omega) hd_sub hT10_25 hAg2526
  have hT31_26 := dbl_keep_slot hPre (k := 4) (j := 3) (by omega) (by omega) (by omega) hd_sub hT31_25 hAg2526
  have hX33_26 := dbl_keep_slot hPre (k := 4) (j := 2) (by omega) (by omega) (by omega) hd_sub hX33_25 hAg2526
  -- B13 + Call 14 (BL 58, mul): y3_0 = t3_1 * t2_3 -> slot 1
  obtain ⟨n13, s27, r13, hAt27, hSt27, hs27_0, hs27_1, hs27_2, hAg2627⟩ := dbl_b13_summary good det hCode s₀ s26 hPre.spGe224 hPre.spLow hSt26 s26 hAt26 rfl
  have hZ3_27  := feMemAt_of_memAgree_all hZ3_26 hAg2627 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT10_27 := feMemAt_of_memAgree_all hT10_26 hAg2627 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT31_27 := feMemAt_of_memAgree_all hT31_26 hAg2627 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT23_27 := feMemAt_of_memAgree_all hT23_26 hAg2627 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hX33_27 := feMemAt_of_memAgree_all hX33_26 hAg2627 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have cC14 := call_fe_mul good det sites.bl58 hFe.mul s₀ s27 (dblSlot sp0 1) (dblSlot sp0 3) (dblSlot sp0 4) t3_1 t2_3
    (fun va => ¬ InRange (dblSlot sp0 1) 32 va ∧ ¬ InStackScratch (sp0 - 224#64) stacks.mul va)
    hSt27.walk (hLowS 3 (by omega)) (hLowS 4 (by omega)) (fun _ h => h.1) (fun va h => by rw [hSt27.sp]; exact h.2)
    (fun s' hW hLR hsp => hPre.fePreMul s' hW hLR (hsp.trans hSt27.sp) 1 (by omega) _ _ (Or.inl ⟨3, by omega, rfl⟩) (Or.inl ⟨4, by omega, rfl⟩)) hs27_0 hs27_1 hs27_2 hT31_27 hT23_27
  rw [dbl_pcAt_step base 58] at cC14
  obtain ⟨nc14, s28, rc14, hAt28, hW28, ⟨y3_0, hY30_28, hY30_c, hy3_0⟩, hsp28, hs28_cs, hAg2728⟩ := cC14 s27 hAt27 rfl
  have hSt28 := dblState_step_slot hPre hSt27 (by omega) hd_mul hW28 hsp28 hs28_cs hAg2728
  have hZ3_28  := dbl_keep_slot hPre (k := 1) (j := 0) (by omega) (by omega) (by omega) hd_mul hZ3_27 hAg2728
  have hT10_28 := dbl_keep_slot hPre (k := 1) (j := 5) (by omega) (by omega) (by omega) hd_mul hT10_27 hAg2728
  have hX33_28 := dbl_keep_slot hPre (k := 1) (j := 2) (by omega) (by omega) (by omega) hd_mul hX33_27 hAg2728
  refine ⟨n7 + nc8 + n8 + nc9 + n9 + nc10 + n10 + nc11 + n11 + nc12 + n12 + nc13 + n13 + nc14, s28,
    (((((((((((((r7.append rc8).append r8).append rc9).append r9).append rc10).append r10).append rc11).append r11).append rc12).append r12).append rc13).append r13).append rc14),
    hAt28, hSt28, x3_0, t3_1, x3_1, x3_2, x3_3, t2_3, y3_0,
    hZ3_28, hT10_28, hX33_28, hX33_c, hY30_28, hY30_c,
    hx3_0, ht3_1, hx3_1, hx3_2, hx3_3, ht2_3, hy3_0⟩

private theorem dbl_phase3 {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr aPtr : BitVec 64} {addrs : FeAddrs} {stacks : FeStacks} {pres : FePres}
    (hCode : CodeAt E base) (sites : GejDoubleSites E base addrs)
    (hFe : FeCallees E addrs stacks pres) (s₀ s28 : State)
    (z3 t1_0 x3_3 y3_0 : Limbs4)
    (hPre : GejDoublePre E stacks pres rPtr aPtr s₀)
    (hSt28 : DblState s₀ rPtr aPtr (gejDoubleFeStack stacks) s28)
    (hZ3_28  : FeMemAt s28 (dblSlot s₀.regs.SP_EL0 0) z3)
    (hT10_28 : FeMemAt s28 (dblSlot s₀.regs.SP_EL0 5) t1_0)
    (hX33_28 : FeMemAt s28 (dblSlot s₀.regs.SP_EL0 2) x3_3)
    (hY30_28 : FeMemAt s28 (dblSlot s₀.regs.SP_EL0 1) y3_0) (hY30_c : FeCanonical y3_0) :
    Contract E (pcAt base 59) (pcAt base 78) (fun s => s = s28)
      (fun s =>
        DblState s₀ rPtr aPtr (gejDoubleFeStack stacks) s ∧
        ∃ t1_1 t1_2 t1_3 t1_4 y3_1 : Limbs4,
          FeMemAt s (dblSlot s₀.regs.SP_EL0 0) z3 ∧
          FeMemAt s (dblSlot s₀.regs.SP_EL0 2) x3_3 ∧
          FeMemAt s (dblSlot s₀.regs.SP_EL0 1) y3_1 ∧ FeCanonical y3_1 ∧
          t1_1.val % secpP = (t1_0.val * t1_0.val) % secpP ∧
          t1_2.val % secpP = (t1_1.val + t1_1.val) % secpP ∧
          t1_3.val % secpP = (t1_2.val + t1_2.val) % secpP ∧
          t1_4.val % secpP = (t1_3.val + t1_3.val) % secpP ∧
          (y3_1.val + t1_4.val) % secpP = y3_0.val % secpP) := by
  intro s hAt hsEq; subst s
  let sp0 := s₀.regs.SP_EL0; let maxD := gejDoubleFeStack stacks
  have hd_sqr : stacks.sqr ≤ maxD := by dsimp only [maxD, gejDoubleFeStack]; omega
  have hd_add : stacks.add ≤ maxD := by dsimp only [maxD, gejDoubleFeStack]; omega
  have hd_sub : stacks.sub ≤ maxD := by dsimp only [maxD, gejDoubleFeStack]; omega
  have hLowS : ∀ k < 7, (dblSlot sp0 k).toNat + 32 ≤ 2 ^ 55 := fun _ hk => dbl_slot_low hPre.spGe224 hPre.spLow hk
  -- B14 + Call 15 (BL 61, sqr): t1_1 = t1_0^2 -> slot 5
  obtain ⟨n14, s29, r14, hAt29, hSt29, hs29_0, hs29_1, hAg2829⟩ := dbl_b14_summary good det hCode s₀ s28 hPre.spGe224 hPre.spLow hSt28 s28 hAt rfl
  have hZ3_29  := feMemAt_of_memAgree_all hZ3_28 hAg2829 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT10_29 := feMemAt_of_memAgree_all hT10_28 hAg2829 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hX33_29 := feMemAt_of_memAgree_all hX33_28 hAg2829 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hY30_29 := feMemAt_of_memAgree_all hY30_28 hAg2829 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have cC15 := call_fe_sqr good det sites.bl61 hFe.sqr s₀ s29 (dblSlot sp0 5) (dblSlot sp0 5) t1_0
    (fun va => ¬ InRange (dblSlot sp0 5) 32 va ∧ ¬ InStackScratch (sp0 - 224#64) stacks.sqr va)
    hSt29.walk (hLowS 5 (by omega)) (fun _ h => h.1) (fun va h => by rw [hSt29.sp]; exact h.2)
    (fun s' hW hLR hsp => hPre.fePreSqr s' hW hLR (hsp.trans hSt29.sp) 5 (by omega) _ (Or.inl ⟨5, by omega, rfl⟩)) hs29_0 hs29_1 hT10_29
  rw [dbl_pcAt_step base 61] at cC15
  obtain ⟨nc15, s30, rc15, hAt30, hW30, ⟨t1_1, hT11_30, hT11_c, ht1_1⟩, hsp30, hs30_cs, hAg2930⟩ := cC15 s29 hAt29 rfl
  have hSt30 := dblState_step_slot hPre hSt29 (by omega) hd_sqr hW30 hsp30 hs30_cs hAg2930
  have hZ3_30  := dbl_keep_slot hPre (k := 5) (j := 0) (by omega) (by omega) (by omega) hd_sqr hZ3_29 hAg2930
  have hX33_30 := dbl_keep_slot hPre (k := 5) (j := 2) (by omega) (by omega) (by omega) hd_sqr hX33_29 hAg2930
  have hY30_30 := dbl_keep_slot hPre (k := 5) (j := 1) (by omega) (by omega) (by omega) hd_sqr hY30_29 hAg2930
  -- B15 + Call 16 (BL 65, add): t1_2 = t1_1 + t1_1 -> slot 5
  obtain ⟨n15, s31, r15, hAt31, hSt31, hs31_0, hs31_1, hs31_2, hAg3031⟩ := dbl_b15_summary good det hCode s₀ s30 hPre.spGe224 hPre.spLow hSt30 s30 hAt30 rfl
  have hZ3_31  := feMemAt_of_memAgree_all hZ3_30 hAg3031 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT11_31 := feMemAt_of_memAgree_all hT11_30 hAg3031 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hX33_31 := feMemAt_of_memAgree_all hX33_30 hAg3031 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hY30_31 := feMemAt_of_memAgree_all hY30_30 hAg3031 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have cC16 := call_fe_add good det sites.bl65 hFe.add s₀ s31 (dblSlot sp0 5) (dblSlot sp0 5) (dblSlot sp0 5) t1_1 t1_1
    (fun va => ¬ InRange (dblSlot sp0 5) 32 va ∧ ¬ InStackScratch (sp0 - 224#64) stacks.add va)
    hSt31.walk (hLowS 5 (by omega)) (hLowS 5 (by omega)) (fun _ h => h.1) (fun va h => by rw [hSt31.sp]; exact h.2)
    (fun s' hW hLR hsp => hPre.fePreAdd s' hW hLR (hsp.trans hSt31.sp) 5 (by omega) _ _ (Or.inl ⟨5, by omega, rfl⟩) (Or.inl ⟨5, by omega, rfl⟩)) hs31_0 hs31_1 hs31_2 hT11_31 hT11_31 hT11_c hT11_c
  rw [dbl_pcAt_step base 65] at cC16
  obtain ⟨nc16, s32, rc16, hAt32, hW32, ⟨t1_2, hT12_32, hT12_c, ht1_2⟩, hsp32, hs32_cs, hAg3132⟩ := cC16 s31 hAt31 rfl
  have hSt32 := dblState_step_slot hPre hSt31 (by omega) hd_add hW32 hsp32 hs32_cs hAg3132
  have hZ3_32  := dbl_keep_slot hPre (k := 5) (j := 0) (by omega) (by omega) (by omega) hd_add hZ3_31 hAg3132
  have hX33_32 := dbl_keep_slot hPre (k := 5) (j := 2) (by omega) (by omega) (by omega) hd_add hX33_31 hAg3132
  have hY30_32 := dbl_keep_slot hPre (k := 5) (j := 1) (by omega) (by omega) (by omega) hd_add hY30_31 hAg3132
  -- B16 + Call 17 (BL 69, add): t1_3 = t1_2 + t1_2 -> slot 5
  obtain ⟨n16, s33, r16, hAt33, hSt33, hs33_0, hs33_1, hs33_2, hAg3233⟩ := dbl_b16_summary good det hCode s₀ s32 hPre.spGe224 hPre.spLow hSt32 s32 hAt32 rfl
  have hZ3_33  := feMemAt_of_memAgree_all hZ3_32 hAg3233 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT12_33 := feMemAt_of_memAgree_all hT12_32 hAg3233 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hX33_33 := feMemAt_of_memAgree_all hX33_32 hAg3233 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hY30_33 := feMemAt_of_memAgree_all hY30_32 hAg3233 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have cC17 := call_fe_add good det sites.bl69 hFe.add s₀ s33 (dblSlot sp0 5) (dblSlot sp0 5) (dblSlot sp0 5) t1_2 t1_2
    (fun va => ¬ InRange (dblSlot sp0 5) 32 va ∧ ¬ InStackScratch (sp0 - 224#64) stacks.add va)
    hSt33.walk (hLowS 5 (by omega)) (hLowS 5 (by omega)) (fun _ h => h.1) (fun va h => by rw [hSt33.sp]; exact h.2)
    (fun s' hW hLR hsp => hPre.fePreAdd s' hW hLR (hsp.trans hSt33.sp) 5 (by omega) _ _ (Or.inl ⟨5, by omega, rfl⟩) (Or.inl ⟨5, by omega, rfl⟩)) hs33_0 hs33_1 hs33_2 hT12_33 hT12_33 hT12_c hT12_c
  rw [dbl_pcAt_step base 69] at cC17
  obtain ⟨nc17, s34, rc17, hAt34, hW34, ⟨t1_3, hT13_34, hT13_c, ht1_3⟩, hsp34, hs34_cs, hAg3334⟩ := cC17 s33 hAt33 rfl
  have hSt34 := dblState_step_slot hPre hSt33 (by omega) hd_add hW34 hsp34 hs34_cs hAg3334
  have hZ3_34  := dbl_keep_slot hPre (k := 5) (j := 0) (by omega) (by omega) (by omega) hd_add hZ3_33 hAg3334
  have hX33_34 := dbl_keep_slot hPre (k := 5) (j := 2) (by omega) (by omega) (by omega) hd_add hX33_33 hAg3334
  have hY30_34 := dbl_keep_slot hPre (k := 5) (j := 1) (by omega) (by omega) (by omega) hd_add hY30_33 hAg3334
  -- B17 + Call 18 (BL 73, add): t1_4 = t1_3 + t1_3 -> slot 5
  obtain ⟨n17, s35, r17, hAt35, hSt35, hs35_0, hs35_1, hs35_2, hAg3435⟩ := dbl_b17_summary good det hCode s₀ s34 hPre.spGe224 hPre.spLow hSt34 s34 hAt34 rfl
  have hZ3_35  := feMemAt_of_memAgree_all hZ3_34 hAg3435 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT13_35 := feMemAt_of_memAgree_all hT13_34 hAg3435 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hX33_35 := feMemAt_of_memAgree_all hX33_34 hAg3435 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hY30_35 := feMemAt_of_memAgree_all hY30_34 hAg3435 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have cC18 := call_fe_add good det sites.bl73 hFe.add s₀ s35 (dblSlot sp0 5) (dblSlot sp0 5) (dblSlot sp0 5) t1_3 t1_3
    (fun va => ¬ InRange (dblSlot sp0 5) 32 va ∧ ¬ InStackScratch (sp0 - 224#64) stacks.add va)
    hSt35.walk (hLowS 5 (by omega)) (hLowS 5 (by omega)) (fun _ h => h.1) (fun va h => by rw [hSt35.sp]; exact h.2)
    (fun s' hW hLR hsp => hPre.fePreAdd s' hW hLR (hsp.trans hSt35.sp) 5 (by omega) _ _ (Or.inl ⟨5, by omega, rfl⟩) (Or.inl ⟨5, by omega, rfl⟩)) hs35_0 hs35_1 hs35_2 hT13_35 hT13_35 hT13_c hT13_c
  rw [dbl_pcAt_step base 73] at cC18
  obtain ⟨nc18, s36, rc18, hAt36, hW36, ⟨t1_4, hT14_36, hT14_c, ht1_4⟩, hsp36, hs36_cs, hAg3536⟩ := cC18 s35 hAt35 rfl
  have hSt36 := dblState_step_slot hPre hSt35 (by omega) hd_add hW36 hsp36 hs36_cs hAg3536
  have hZ3_36  := dbl_keep_slot hPre (k := 5) (j := 0) (by omega) (by omega) (by omega) hd_add hZ3_35 hAg3536
  have hX33_36 := dbl_keep_slot hPre (k := 5) (j := 2) (by omega) (by omega) (by omega) hd_add hX33_35 hAg3536
  have hY30_36 := dbl_keep_slot hPre (k := 5) (j := 1) (by omega) (by omega) (by omega) hd_add hY30_35 hAg3536
  -- B18 + Call 19 (BL 77, sub): y3_1 = y3_0 - t1_4 -> slot 1
  obtain ⟨n18, s37, r18, hAt37, hSt37, hs37_0, hs37_1, hs37_2, hAg3637⟩ := dbl_b18_summary good det hCode s₀ s36 hPre.spGe224 hPre.spLow hSt36 s36 hAt36 rfl
  have hZ3_37  := feMemAt_of_memAgree_all hZ3_36 hAg3637 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hT14_37 := feMemAt_of_memAgree_all hT14_36 hAg3637 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hX33_37 := feMemAt_of_memAgree_all hX33_36 hAg3637 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have hY30_37 := feMemAt_of_memAgree_all hY30_36 hAg3637 (fun va h => dbl_slot_untagged hPre.spGe224 hPre.spLow (by omega) h)
  have cC19 := call_fe_sub good det sites.bl77 hFe.sub s₀ s37 (dblSlot sp0 1) (dblSlot sp0 1) (dblSlot sp0 5) y3_0 t1_4
    (fun va => ¬ InRange (dblSlot sp0 1) 32 va ∧ ¬ InStackScratch (sp0 - 224#64) stacks.sub va)
    hSt37.walk (hLowS 1 (by omega)) (hLowS 5 (by omega)) (fun _ h => h.1) (fun va h => by rw [hSt37.sp]; exact h.2)
    (fun s' hW hLR hsp => hPre.fePreSub s' hW hLR (hsp.trans hSt37.sp) 1 (by omega) _ _ (Or.inl ⟨1, by omega, rfl⟩) (Or.inl ⟨5, by omega, rfl⟩)) hs37_0 hs37_1 hs37_2 hY30_37 hT14_37 hY30_c hT14_c
  rw [dbl_pcAt_step base 77] at cC19
  obtain ⟨nc19, s38, rc19, hAt38, hW38, ⟨y3_1, hY31_38, hY31_c, hy3_1⟩, hsp38, hs38_cs, hAg3738⟩ := cC19 s37 hAt37 rfl
  have hSt38 := dblState_step_slot hPre hSt37 (by omega) hd_sub hW38 hsp38 hs38_cs hAg3738
  have hZ3_38  := dbl_keep_slot hPre (k := 1) (j := 0) (by omega) (by omega) (by omega) hd_sub hZ3_37 hAg3738
  have hX33_38 := dbl_keep_slot hPre (k := 1) (j := 2) (by omega) (by omega) (by omega) hd_sub hX33_37 hAg3738
  refine ⟨n14 + nc15 + n15 + nc16 + n16 + nc17 + n17 + nc18 + n18 + nc19, s38,
    (((((((((r14.append rc15).append r15).append rc16).append r16).append rc17).append r17).append rc18).append r18).append rc19),
    hAt38, hSt38, t1_1, t1_2, t1_3, t1_4, y3_1,
    hZ3_38, hX33_38, hY31_38, hY31_c, ht1_1, ht1_2, ht1_3, ht1_4, hy3_1⟩

/-- End-to-end binary→math soundness of `ct_gej_double` (94 words, `entry -> retPC`):
produces canonical `r : GejVal` at `rPtr` with `r.toJacPt = jacDouble a.toJacPt`
(supporting both disjoint `rPtr`/`aPtr` and in-place `rPtr = aPtr`), preserving all
callee-saved registers and all untagged memory outside `rPtr` (96B) and
`224 + gejDoubleFeStack` stack scratch. -/
theorem ct_gej_double_contract
    [FL : FieldLaw Fp] (hc : FpCompat FL)
    {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base : BitVec 64} {addrs : FeAddrs} {stacks : FeStacks} {pres : FePres}
    (hCode : CodeAt E base) (hRetCode : E.code (pcAt base 93) 0xd65f03c0#32)
    (sites : GejDoubleSites E base addrs)
    (hFe : FeCallees E addrs stacks pres) :
    ∀ (s₀ : State) (retPC rPtr aPtr : BitVec 64) (a : GejVal) (P : BitVec 64 → Prop),
      (∀ va, P va → Untagged va) →
      (∀ va, P va → ¬ InRange rPtr 96 va) →
      (∀ va, P va → ¬ InStackScratch s₀.regs.SP_EL0 (224 + gejDoubleFeStack stacks) va) →
      Contract E (pcAt base 0) retPC
        (fun s =>
          s = s₀ ∧
          GejDoublePre E stacks pres rPtr aPtr s ∧
          gprAt s 0 = rPtr ∧ gprAt s 1 = aPtr ∧ gprAt s 30 = retPC ∧
          GejMemAt s aPtr a)
        (fun t =>
          (∃ r : GejVal,
            GejMemAt t rPtr r ∧
            GejCanonical r ∧
            r.toJacPt = jacDouble a.toJacPt) ∧
          CalleeSavedEq s₀ t ∧
          MemAgreeOn P s₀ t) := by
  intro s₀ retPC rPtr aPtr a P hP_unt hP_r hP_stk
  intro s hAt ⟨hsEq, hPre, hg0, hg1, hg30, hGejA⟩
  subst s
  obtain ⟨np1, s14, rp1, hAt14, hSt14, z3_0, z3, t1_0, t2_0, t2_1, t2_2, t3_0,
          hZ3_14, hZ3_c, hT10_14, _, hT22_14, hT22_c, hT30_14, hT30_c,
          hz3_0, hz3, ht1_0, ht2_0, ht2_1, ht2_2, ht3_0⟩ :=
    dbl_phase1 good det hCode sites hFe s₀ a hPre hg0 hg1 hGejA s₀ hAt rfl
  obtain ⟨np2, s28, rp2, hAt28, hSt28, x3_0, t3_1, x3_1, x3_2, x3_3, t2_3, y3_0,
          hZ3_28, hT10_28, hX33_28, hX33_c, hY30_28, hY30_c,
          hx3_0, ht3_1, hx3_1, hx3_2, hx3_3, ht2_3, hy3_0⟩ :=
    dbl_phase2 good det hCode sites hFe s₀ s14 z3 t1_0 t2_2 t3_0 hPre hSt14
      hZ3_14 hT10_14 hT22_14 hT22_c hT30_14 hT30_c s14 hAt14 rfl
  obtain ⟨np3, s38, rp3, hAt38, hSt38, t1_1, t1_2, t1_3, t1_4, y3_1,
          hZ3_38, hX33_38, hY31_38, hY31_c, ht1_1, ht1_2, ht1_3, ht1_4, hy3_1⟩ :=
    dbl_phase3 good det hCode sites hFe s₀ s28 z3 t1_0 x3_3 y3_0 hPre hSt28
      hZ3_28 hT10_28 hX33_28 hY30_28 hY30_c s28 hAt28 rfl
  obtain ⟨n19, t, r19, hAtRet, hGejR, hCS, hAg38t⟩ :=
    dbl_b19_ret_summary good det hCode hRetCode s₀ s38 x3_3 y3_1 z3 hPre hg30 hSt38 hX33_38 hY31_38 hZ3_38 s38 hAt38 rfl
  refine ⟨np1 + np2 + np3 + n19, t, ((rp1.append rp2).append rp3).append r19, hAtRet, ?_, hCS, ?_⟩
  · have hChain := ctGejDouble_chain (FL := FL) hc a
      z3_0 z3 t1_0 t2_0 t2_1 t2_2 t3_0 x3_0 t3_1 x3_1 x3_2 x3_3 t2_3 y3_0 t1_1 t1_2 t1_3 t1_4 y3_1
      hz3_0 hz3 ht1_0 ht2_0 ht2_1 ht2_2 ht3_0 hx3_0 ht3_1 hx3_1 hx3_2 hx3_3 ht2_3 hy3_0 ht1_1 ht1_2 ht1_3 ht1_4 hy3_1
    exact ⟨{ x := x3_3, y := y3_1, z := z3 }, hGejR, ⟨hX33_c, hY31_c, hZ3_c⟩, hChain⟩
  · intro va hP
    have hu := hP_unt va hP
    have hNotR := hP_r va hP
    have hNotStk := hP_stk va hP
    rw [hAg38t va ⟨hu, hNotR⟩,
        hSt38.out va ⟨hu, fun h => hNotStk (hPre.stackSplit va h), fun d hd h => hNotStk (hPre.scratchSplit d hd va h)⟩]

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
