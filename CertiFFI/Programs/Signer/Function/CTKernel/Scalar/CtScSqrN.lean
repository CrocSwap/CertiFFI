/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScSqrNBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScMul
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SnapEval
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
public import CertiFFI.Card.Walk.Flags

/-!
# Joined contract for `ct_sc_sqr_n` (`Scalar/CtScSqrN.lean`, D2915 Phase 2 — 10/11, 25w)

Composes the generated `Gen.CtScSqrNBlocks.{block0_taken, block0_fall, block1, block2,
block3_taken, block3_fall, block4}`, `callSnap`, `CtScMul.ct_sc_mul_ret_contract`,
and `retSnap` to prove `ct_sc_sqr_n_contract` (pre-RET) and `ct_sc_sqr_n_ret_contract`
(through RET) against `Math.scSqrN`. Aliasing-safe (`rPtr` may equal `aPtr`).
-/

open IsaWitness.Release.Export.SvebM1b (pair16)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScSqrN
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScSqrN
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScSqrNBlocks
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SnapEval
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScMul (Disjoint64 patchLimbs4 patchStack48 ct_sc_mul_ret_contract)
open CertiFFI.Math.Limbs4
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open SvebM1b

/-! ## Pure arithmetic & BitVec helpers (all `bv_omega` lifted to top level) -/

private theorem scSqrN_step (a : Limbs4) (k : Nat) :
    scSqrN (scMul a a) k = scSqrN a (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [scSqrN, ih]

private theorem pcAt_14_15 (base : BitVec 64) : pcAt base 14 + 4#64 = pcAt base 15 := by
  simp only [pcAt]; bv_omega

private theorem zext32_ofNat (m : Nat) (hm : m < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 m) = BitVec.ofNat 64 m := by bv_omega

private theorem sp_sub_add (sp a b c : BitVec 64) (h : a + b = c) : sp + a + b = sp + c := by
  rw [← h]; bv_omega

private theorem sp_low16 (sp : BitVec 64) (hlo : 112 ≤ sp.toNat) (hhi : sp.toNat ≤ 2 ^ 55)
    (off : Nat) (hoff : off + 16 ≤ 112) :
    (sp + (-112#64) + BitVec.ofNat 64 off).toNat + 16 ≤ 2 ^ 55 := by bv_omega

private theorem sp_disj16 (sp : BitVec 64) (_hlo : 112 ≤ sp.toNat)
    (a b : Nat) (ha : a + 16 ≤ 112) (hb : b + 16 ≤ 112) (hsep : a + 16 ≤ b ∨ b + 16 ≤ a) :
    Disjoint64 (sp + (-112#64) + BitVec.ofNat 64 a) 16 (sp + (-112#64) + BitVec.ofNat 64 b) 16 := by
  intro j hj; bv_omega

private theorem sp_disj_out (sp q : BitVec 64) (_hlo : 112 ≤ sp.toNat)
    (hq : Disjoint64 (sp + (-112#64)) 112 q 1) (off : Nat) (hoff : off + 16 ≤ 112) :
    Disjoint64 (sp + (-112#64) + BitVec.ofNat 64 off) 16 q 1 := by
  intro j hj
  have h1 := hq j hj
  bv_omega

private theorem sp_disj_hi (sp p : BitVec 64) (_hlo : 112 ≤ sp.toNat)
    (hp : Disjoint64 (sp + (-112#64)) 80 p 16) (off : Nat) (hoff : off + 16 ≤ 80)
    (j : Nat) (hj : j < 16) :
    Disjoint64 (sp + (-112#64) + BitVec.ofNat 64 off) 16 (p + BitVec.ofNat 64 j) 1 := by
  intro k hk
  have h1 := hp j hj
  bv_omega

private theorem sp_disj_hi_slot (sp : BitVec 64) (_hlo : 112 ≤ sp.toNat)
    (off : Nat) (hoff : 80 ≤ off ∧ off + 16 ≤ 112) :
    Disjoint64 (sp + (-112#64)) 80 (sp + (-112#64) + BitVec.ofNat 64 off) 16 := by
  intro j hj; bv_omega

private theorem sp_disj_buf (sp ptr : BitVec 64) (_hlo : 112 ≤ sp.toNat)
    (hd : Disjoint64 (sp + (-112#64)) 112 ptr 32)
    (sOff pOff : Nat) (hs : sOff + 16 ≤ 112) (hp : pOff + 16 ≤ 32) :
    Disjoint64 (sp + (-112#64) + BitVec.ofNat 64 sOff) 16 (ptr + BitVec.ofNat 64 pOff) 16 := by
  intro j hj
  have h1 := hd (pOff + j) (by omega)
  bv_omega

private theorem disj_symm_16 {p q : BitVec 64} (h : Disjoint64 p 16 q 16) : Disjoint64 q 16 p 16 := by
  intro j hj
  by_cases hlt : (p + BitVec.ofNat 64 j - q).toNat < 16
  · exfalso
    have hk := h (p + BitVec.ofNat 64 j - q).toNat hlt
    have heq : q + BitVec.ofNat 64 (p + BitVec.ofNat 64 j - q).toNat = p + BitVec.ofNat 64 j := by bv_omega
    rw [heq] at hk
    have hsub : (p + BitVec.ofNat 64 j - p).toNat = j := by bv_omega
    omega
  · omega

private theorem addImm_sub64 (pc sp : BitVec 64) (g : Vector (BitVec 64) 31) :
    (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, 31, 31, 64, 0⟩ : AddSubImm.Fields)
      (snapRegs pc g sp 0#4)).1 = sp + (-64#64) := by
  have hop : IsaWitness.Release.Export.KitL1.op64U 31 (snapRegs pc g sp 0#4) = sp := by
    simp only [IsaWitness.Release.Export.KitL1.op64U, snapRegs, show ¬ (31 : BitVec 5).toNat < 31 by decide, ↓reduceDIte]
  unfold IsaWitness.Release.Export.KitL1.addSubImmU
  simp only [show (1 : BitVec 1) = 1#1 from rfl, ↓reduceIte, hop, AddSubImm.opnd2, AddSubImm.immOf, AddSubImm.cin]
  have h := (awc_sub64_cz sp (BitVec.setWidth 64 64#12)).1
  have h2 : sp - BitVec.setWidth 64 64#12 = sp + (-64#64) := by bv_omega
  exact h.trans h2

private theorem addImm_add64 (pc sp : BitVec 64) (g : Vector (BitVec 64) 31) :
    (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 31, 31, 64, 0⟩ : AddSubImm.Fields)
      (snapRegs pc g sp 0#4)).1 = sp + 64#64 := by
  have hop : IsaWitness.Release.Export.KitL1.op64U 31 (snapRegs pc g sp 0#4) = sp := by
    simp only [IsaWitness.Release.Export.KitL1.op64U, snapRegs, show ¬ (31 : BitVec 5).toNat < 31 by decide, ↓reduceDIte]
  unfold IsaWitness.Release.Export.KitL1.addSubImmU
  simp only [show (1 : BitVec 1) = 1#1 from rfl, ↓reduceIte, hop, AddSubImm.opnd2, AddSubImm.immOf, AddSubImm.cin]
  have h := (awc_add64_c sp (BitVec.setWidth 64 64#12)).1
  have h2 : sp + BitVec.setWidth 64 64#12 = sp + 64#64 := by bv_omega
  exact h.trans h2

private theorem addImm_sp0 (pc sp : BitVec 64) (g : Vector (BitVec 64) 31) (rd : BitVec 5) :
    (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, rd, 31, 0, 0⟩ : AddSubImm.Fields)
      (snapRegs pc g sp 0#4)).1 = sp := by
  have hop : IsaWitness.Release.Export.KitL1.op64U 31 (snapRegs pc g sp 0#4) = sp := by
    simp only [IsaWitness.Release.Export.KitL1.op64U, snapRegs, show ¬ (31 : BitVec 5).toNat < 31 by decide, ↓reduceDIte]
  unfold IsaWitness.Release.Export.KitL1.addSubImmU
  simp only [show (1 : BitVec 1) = 1#1 from rfl, ↓reduceIte, hop, AddSubImm.opnd2, AddSubImm.immOf, AddSubImm.cin]
  have h := (awc_add64_c sp (BitVec.setWidth 64 0#12)).1
  have h2 : sp + BitVec.setWidth 64 0#12 = sp := by bv_omega
  exact h.trans h2

theorem orr64_mov_val (g : Vector (BitVec 64) 31) (rm rd : BitVec 5) (hrm : rm.toNat < 31) :
    (LogicalShift.result .LogicalOp_ORR false
      (LogicalShift.Orr.operands ⟨1, 0, rm, 0, 31, rd⟩) (IsaWitness.Release.Export.KitL1.onGpr g)).1 = g[rm.toNat]'hrm :=
  orrMovG_val g rm rd hrm

private theorem setWidth32_eq_extract (x : BitVec 64) :
    BitVec.setWidth 32 x = x.extractLsb' 0 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb', BitVec.toNat_setWidth]

private theorem orr32_mov_val (g : Vector (BitVec 64) 31) (rm rd : BitVec 5) (hrm : rm.toNat < 31) :
    (LogicalShift.result .LogicalOp_ORR false
      (LogicalShift.Orr.operands ⟨0, 0, rm, 0, 31, rd⟩) (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
    BitVec.zeroExtend 64 ((g[rm.toNat]'hrm).extractLsb' 0 32) := by
  unfold LogicalShift.result LogicalShift.Orr.operands
  simp only [Bool.false_eq_true, ↓reduceIte,
    AddSubShift.rd32, IsaWitness.Release.Export.KitL1.onGpr, Nat.ne_of_lt hrm, Vector.getElem?_eq_getElem hrm,
    Option.getD_some, LogicalShift.value, AddSubShift.decShift,
    AddSubImm.opnd2, VariableShift.shift, LogicalImm.applyOp,
    Sail.BitVec.zeroExtend, BitVec.zeroExtend]
  change BitVec.setWidth 64 (0#32 ||| (BitVec.setWidth 32 (g[rm.toNat]'hrm) <<< (0 : Nat))) =
    BitVec.setWidth 64 ((g[rm.toNat]'hrm).extractLsb' 0 32)
  rw [BitVec.shiftLeft_zero, BitVec.zero_or, setWidth32_eq_extract]

private theorem cbz32_eq (g : Vector (BitVec 64) 31) (rt : BitVec 5) (hrt : rt.toNat < 31) :
    cbzIsZero 0#1 rt g = (((g[rt.toNat]'hrt).extractLsb' 0 32) == 0#32) := by
  unfold cbzIsZero Branch.Compare.operand Branch.Compare.gprValue Branch.Compare.size
    IsaWitness.Release.Export.KitL1.onGpr ArmFull.Functions.IsZero Sail.BitVec.castWidth
  simp only [show (0#1 == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte, hrt, ↓reduceDIte]
  change (BitVec.setWidth 32 (g[rt.toNat]'hrt) == 0#32) = ((g[rt.toNat]'hrt).extractLsb' 0 32 == 0#32)
  rw [setWidth32_eq_extract]

private theorem flagZ32 (n z c v : BitVec 1) :
    Sail.BitVec.extractLsb (((n ++ z) ++ c) ++ v) 2 2 = z := by
  have h1 : n = 0#1 ∨ n = 1#1 := by bv_omega
  have h2 : z = 0#1 ∨ z = 1#1 := by bv_omega
  have h3 : c = 0#1 ∨ c = 1#1 := by bv_omega
  have h4 : v = 0#1 ∨ v = 1#1 := by bv_omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;> rfl

private theorem awc_sub32_val_z (a b : BitVec 32) :
    (ArmFull.Functions.AddWithCarry a (~~~b) 1#1).1 = a - b ∧
    Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry a (~~~b) 1#1).2 2 2 =
      (if a - b == 0#32 then 1#1 else 0#1) := by
  have h1 : (ArmFull.Functions.AddWithCarry a (~~~b) 1#1).1 = a - b := by
    have := IsaWitness.Release.Export.KitL1.awc_sub32 a b
    simpa [AddSubImm.opnd2, AddSubImm.cin] using this
  refine ⟨h1, ?_⟩
  have h2 := IsaWitness.Release.Export.KitL1.awc32_flags a (~~~b) 1#1
  have hsub : a + ~~~b + (1#1 : BitVec 1).setWidth 32 = a - b := by bv_omega
  change Sail.BitVec.extractLsb (IsaWitness.ModelIface.Model.AddWithCarry a (~~~b) 1#1).2 2 2 = _
  rw [h2, flagZ32, hsub]
  rfl

private theorem condHolds_ne (fl : BitVec 4) (z : BitVec 1)
    (hz : Sail.BitVec.extractLsb fl 2 2 = z) :
    condHolds 1#4 fl = !(z == 1#1) := by
  unfold condHolds IsaWitness.Release.Export.KitL1.holdsU
  rw [IsaWitness.Release.Export.KitL1.holds_nzcv]
  simp only [snapRegs, hz]
  have hn : Sail.BitVec.extractLsb fl 3 3 = 0#1 ∨ Sail.BitVec.extractLsb fl 3 3 = 1#1 := by bv_omega
  have hz' : z = 0#1 ∨ z = 1#1 := by bv_omega
  have hc : Sail.BitVec.extractLsb fl 1 1 = 0#1 ∨ Sail.BitVec.extractLsb fl 1 1 = 1#1 := by bv_omega
  have hv : Sail.BitVec.extractLsb fl 0 0 = 0#1 ∨ Sail.BitVec.extractLsb fl 0 0 = 1#1 := by bv_omega
  rcases hn with hn | hn <;> rcases hz' with rfl | rfl <;>
    rcases hc with hc | hc <;> rcases hv with hv | hv <;> rw [hn, hc, hv] <;> decide

private theorem subs32_dec_val_ne (pc sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (k : Nat) (hk : k + 1 < 2 ^ 32) (hg20 : g[20]'(by decide) = BitVec.ofNat 64 (k + 1)) :
    (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨0, 20, 20, 1, 0⟩ : AddSubImm.Fields)
      (snapRegs pc g sp 0#4)).1 = BitVec.ofNat 64 k ∧
    condHolds 1#4 (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨0, 20, 20, 1, 0⟩ : AddSubImm.Fields)
      (snapRegs pc g sp 0#4)).2 = decide (k ≠ 0) := by
  have hop : IsaWitness.Release.Export.KitL1.op64U 20 (snapRegs pc g sp 0#4) = BitVec.ofNat 64 (k + 1) := by
    simp only [IsaWitness.Release.Export.KitL1.op64U, snapRegs, show (20 : BitVec 5).toNat < 31 by decide, ↓reduceDIte]
    exact hg20
  have himm : AddSubImm.immOf32 1 0 = 1#32 := by decide
  unfold IsaWitness.Release.Export.KitL1.addSubImmU
  simp only [show ((0 : BitVec 1) = 1#1) = False by decide, ↓reduceIte,
    hop, AddSubImm.opnd2, himm, AddSubImm.cin]
  have hawc := awc_sub32_val_z (BitVec.setWidth 32 (BitVec.ofNat 64 (k + 1))) 1#32
  have hsub : BitVec.setWidth 32 (BitVec.ofNat 64 (k + 1)) - 1#32 = BitVec.ofNat 32 k := by bv_omega
  constructor
  · change Sail.BitVec.zeroExtend (ArmFull.Functions.AddWithCarry (BitVec.setWidth 32 (BitVec.ofNat 64 (k + 1))) (~~~1#32) 1#1).1 64 = BitVec.ofNat 64 k
    rw [hawc.1, hsub]
    simp only [Sail.BitVec.zeroExtend, BitVec.zeroExtend]; bv_omega
  · rw [condHolds_ne _ (if BitVec.ofNat 32 k == 0#32 then 1#1 else 0#1) (by rw [hawc.2, hsub])]
    by_cases h0 : k = 0
    · subst h0; decide
    · have hne : (BitVec.ofNat 32 k == 0#32) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq; apply h0
        have := congrArg BitVec.toNat heq; simp [Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)] at this; exact this
      rw [hne]; simp [h0]

/-! ## Offset & alignment helpers -/

private theorem ldpOff_0a : LoadStore.LdpOffset.offset ⟨1, 0, 9, 1, 8⟩ = 0#64 := by decide +kernel
private theorem ldpOff_16a : LoadStore.LdpOffset.offset ⟨1, 2, 10, 1, 8⟩ = 16#64 := by decide +kernel
private theorem stpOff_0s : LoadStore.StpOffset.offset ⟨1, 0, 9, 31, 8⟩ = 0#64 := by decide +kernel
private theorem stpOff_16s : LoadStore.StpOffset.offset ⟨1, 2, 10, 31, 8⟩ = 16#64 := by decide +kernel
private theorem stpOff_32s : LoadStore.StpOffset.offset ⟨1, 4, 30, 31, 29⟩ = 32#64 := by decide +kernel
private theorem stpOff_48s : LoadStore.StpOffset.offset ⟨1, 6, 19, 31, 20⟩ = 48#64 := by decide +kernel
private theorem ldpOff_0s : LoadStore.LdpOffset.offset ⟨1, 0, 9, 31, 8⟩ = 0#64 := by decide +kernel
private theorem ldpOff_16s : LoadStore.LdpOffset.offset ⟨1, 2, 10, 31, 8⟩ = 16#64 := by decide +kernel
private theorem ldpOff_32s : LoadStore.LdpOffset.offset ⟨1, 4, 30, 31, 29⟩ = 32#64 := by decide +kernel
private theorem ldpOff_48s : LoadStore.LdpOffset.offset ⟨1, 6, 19, 31, 20⟩ = 48#64 := by decide +kernel
private theorem stpOff_0r : LoadStore.StpOffset.offset ⟨1, 0, 9, 19, 8⟩ = 0#64 := by decide +kernel
private theorem stpOff_16r : LoadStore.StpOffset.offset ⟨1, 2, 10, 19, 8⟩ = 16#64 := by decide +kernel

private theorem align16_shift (sp d : BitVec 64) (hd : d.toNat % 16 = 0)
    (hsp : (sp != ArmFull.Functions.Align_bits sp 16) = false) :
    ((sp + d) != ArmFull.Functions.Align_bits (sp + d) 16) = false ∧
    Mem.Store.isAligned (sp + d) 8 = true := by
  have h1 : (sp == ArmFull.Functions.Align_bits sp 16) = true := by
    unfold bne at hsp; cases h : (sp == ArmFull.Functions.Align_bits sp 16) <;> simp_all
  have h0 : sp = ArmFull.Functions.Align_bits sp 16 := eq_of_beq h1
  have hmod_sp : sp.toNat % 16 = 0 := by
    have h2 := congrArg BitVec.toNat h0; rw [align_bits16_toNat] at h2; omega
  have hmod_sum : (sp + d).toNat % 16 = 0 := by rw [BitVec.toNat_add]; omega
  refine ⟨?_, ?_⟩
  · have heq : sp + d = ArmFull.Functions.Align_bits (sp + d) 16 := by
      apply BitVec.eq_of_toNat_eq; rw [align_bits16_toNat]; omega
    rw [← heq]; simp [bne]
  · unfold Mem.Store.isAligned; rw [show (sp + d).toNat % 8 = 0 by omega]; rfl

/-! ## Memory & frame helpers -/

theorem readOK_of_agree {s₀ : State} {V V' : Bytes} {p : BitVec 64} {n : Nat} {v : BitVec (n * 8)}
    (h : ReadOK s₀ V p n v) (hEq : ∀ j < n, V' (p + BitVec.ofNat 64 j) = V (p + BitVec.ofNat 64 j)) :
    ReadOK s₀ V' p n v where
  bytes := fun j hj => (hEq j hj).trans (h.bytes j hj)
  normal := h.normal
  low := h.low

theorem readOK_patch_stp16 {s₀ : State} {V : Bytes} {p lo hi : BitVec 64}
    (hNorm : ∀ j < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (p + BitVec.ofNat 64 j))
    (hLow : p.toNat + 16 ≤ 2 ^ 55) :
    ReadOK s₀ (patch V p 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE lo hi).extractLsb' (8 * j) 8)) p 16 (pair16 lo hi) where
  bytes := fun j hj => by
    unfold patch
    have hsub : (p + BitVec.ofNat 64 j - p).toNat = j := by
      rw [show p + BitVec.ofNat 64 j - p = BitVec.ofNat 64 j by bv_omega, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [hsub, hj, ↓reduceIte]; rfl
  normal := hNorm
  low := hLow

theorem readOK_patch_disjoint {s₀ : State} {V : Bytes} {p a : BitVec 64} {n m : Nat}
    {f : Nat → BitVec 8} {v : BitVec (m * 8)}
    (h : ReadOK s₀ V a m v) (hd : Disjoint64 p n a m) :
    ReadOK s₀ (patch V p n f) a m v where
  bytes := fun j hj => by
    unfold patch
    have hge : ¬ (a + BitVec.ofNat 64 j - p).toNat < n := by have := hd j hj; omega
    rw [ite_eq_right hge]; exact h.bytes j hj
  normal := h.normal
  low := h.low

theorem patch_eq_of_disj {V : Bytes} {p q : BitVec 64} {n : Nat} {f : Nat → BitVec 8}
    (hd : Disjoint64 p n q 1) : patch V p n f q = V q := by
  unfold patch
  have hge : ¬ (q - p).toNat < n := by
    have := hd 0 (by omega)
    rw [BitVec.add_zero] at this
    omega
  rw [ite_eq_right hge]

/-- Stack-frame hypotheses for `ct_sc_sqr_n`: 112 bytes below entry `sp`
(`[sp - 112 .. sp - 1]`), covering `ct_sc_sqr_n`'s 64-byte frame plus `ct_sc_mul`'s 48-byte frame. -/
structure SqrNStackOK (E : Env) (s₀ : State) (sp : BitVec 64) : Prop where
  hSpAl : (sp != ArmFull.Functions.Align_bits sp 16) = false
  hSpLo : 112 ≤ sp.toNat
  hSpHi : sp.toNat ≤ 2 ^ 55
  hWr0 : WriteOK E s₀ (sp + (-112#64)) 16
  hWr1 : WriteNormalOK E s₀ (sp + (-96#64)) 16
  hWr2 : WriteNormalOK E s₀ (sp + (-80#64)) 16
  hWr3 : WriteNormalOK E s₀ (sp + (-64#64)) 16
  hWr4 : WriteNormalOK E s₀ (sp + (-48#64)) 16
  hWr5 : WriteNormalOK E s₀ (sp + (-32#64)) 16
  hWr6 : WriteNormalOK E s₀ (sp + (-16#64)) 16
  hNorm : ∀ j < 112, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (sp + (-112#64) + BitVec.ofNat 64 j)

theorem SqrNStackOK.ofBudget {E : Env} {s : State} {sp : BitVec 64}
    (h : CalleeFrame.StackBudget E s (sp + (-112#64)) 112) : SqrNStackOK E s sp := by
  have low := h.low
  have al := h.alignBits 7 (by decide)
  rw [show sp + (-112#64) + BitVec.ofNat 64 (16 * 7) = sp by bv_omega] at al
  refine ⟨al, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.normal⟩
  · bv_omega
  · bv_omega
  · have w := h.write16 (k := 0) (by decide)
    rwa [show sp + (-112#64) + BitVec.ofNat 64 (16 * 0) = sp + (-112#64) by bv_omega] at w
  · have w := h.writeNormal16 (k := 1) (by decide)
    rwa [show sp + (-112#64) + BitVec.ofNat 64 (16 * 1) = sp + (-96#64) by bv_omega] at w
  · have w := h.writeNormal16 (k := 2) (by decide)
    rwa [show sp + (-112#64) + BitVec.ofNat 64 (16 * 2) = sp + (-80#64) by bv_omega] at w
  · have w := h.writeNormal16 (k := 3) (by decide)
    rwa [show sp + (-112#64) + BitVec.ofNat 64 (16 * 3) = sp + (-64#64) by bv_omega] at w
  · have w := h.writeNormal16 (k := 4) (by decide)
    rwa [show sp + (-112#64) + BitVec.ofNat 64 (16 * 4) = sp + (-48#64) by bv_omega] at w
  · have w := h.writeNormal16 (k := 5) (by decide)
    rwa [show sp + (-112#64) + BitVec.ofNat 64 (16 * 5) = sp + (-32#64) by bv_omega] at w
  · have w := h.writeNormal16 (k := 6) (by decide)
    rwa [show sp + (-112#64) + BitVec.ofNat 64 (16 * 6) = sp + (-16#64) by bv_omega] at w

private theorem norm_slice {s₀ : State} {sp : BitVec 64}
    (hNorm : ∀ j < 112, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (sp + (-112#64) + BitVec.ofNat 64 j))
    (off : Nat) (hoff : off + 16 ≤ 112) (d : BitVec 64) (hd : (-112#64) + BitVec.ofNat 64 off = d) :
    ∀ j < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (sp + d + BitVec.ofNat 64 j) := by
  intro j hj
  have h := hNorm (off + j) (by omega)
  have heq : sp + (-112#64) + BitVec.ofNat 64 (off + j) = sp + d + BitVec.ofNat 64 j := by
    rw [← hd]; bv_omega
  rwa [heq] at h

abbrev BlSiteOK (E : Env) (pc targetPC : BitVec 64) (blOff : BitVec 26) :=
  CalleeFrame.BlSite E pc targetPC (Branch.BL.encode blOff) blOff

private theorem ne_ge19_le2 {r k : Nat} (h19 : 19 ≤ r) (hk : k ≤ 2) : r ≠ k := by omega
private theorem ne_ge19_lt30 {r : Nat} (h29 : r ≤ 29) : r ≠ 30 := by omega
private theorem ne_ge21_20 {r : Nat} (h21 : 21 ≤ r) : r ≠ 20 := by omega
private theorem ge19_of_ge21 {r : Nat} (h21 : 21 ≤ r) : 19 ≤ r := by omega
private theorem le29_of_le28 {r : Nat} (h28 : r ≤ 28) : r ≤ 29 := by omega
private theorem ne_rc_lo {r k : Nat} (h : r = 2 ∨ (20 ≤ r ∧ r ≤ 28)) (hk : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 19 ∨ k = 29) : r ≠ k := by omega
private theorem ne_epilogue {r k : Nat} (h19 : 19 ≤ r) (h19ne : r ≠ 19) (h20ne : r ≠ 20) (h29ne : r ≠ 29) (h30ne : r ≠ 30)
    (hk : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 19 ∨ k = 20 ∨ k = 29 ∨ k = 30) : r ≠ k := by omega
private theorem range_21_28 {r : Nat} (hr : r < 31) (h19 : 19 ≤ r) (h19ne : r ≠ 19) (h20ne : r ≠ 20) (h29ne : r ≠ 29) (h30ne : r ≠ 30) :
    21 ≤ r ∧ r ≤ 28 := by omega

/-! ## Single loop-body step (`[11 .. 15)`: `block2` + `bl ct_sc_mul`) -/

private theorem sqr_loop_step (E : Env) (good : E.Safe) (det : CodeDet E.code) (s₀ : State)
    (base mulBase : BitVec 64) (blOff : BitVec 26)
    (hCode : Gen.CtScSqrNBlocks.CodeAt E base)
    (hMulCode : Gen.CtScMulBlocks.CodeAt E mulBase)
    (hBl : BlSiteOK E (pcAt base 14) (Gen.CtScMulBlocks.pcAt mulBase 0) blOff)
    (hRetLow : (pcAt base 15).toNat < 2 ^ 55)
    (sp : BitVec 64) (hStk : SqrNStackOK E s₀ sp)
    (x29_0 x30_0 x20_0 x19_0 : BitVec 64) (V0 : Bytes)
    (g : Vector (BitVec 64) 31) (fl : Option (BitVec 4)) (V : Bytes) (cur : Limbs4)
    (hV0 : ∀ q, Disjoint64 (sp + (-112#64)) 112 q 1 → V q = V0 q)
    (hCurLo : ReadOK s₀ V (sp + (-64#64)) 16 (pair16 cur.d0 cur.d1))
    (hCurHi : ReadOK s₀ V (sp + (-48#64)) 16 (pair16 cur.d2 cur.d3))
    (hSavFP : ReadOK s₀ V (sp + (-32#64)) 16 (pair16 x29_0 x30_0))
    (hSav19 : ReadOK s₀ V (sp + (-16#64)) 16 (pair16 x20_0 x19_0)) :
    ∃ g15 V15,
      (∀ (r : Nat) (hr : r < 31), 19 ≤ r → r ≤ 29 → g15[r]'hr = g[r]'hr) ∧
      (∀ q, Disjoint64 (sp + (-112#64)) 112 q 1 → V15 q = V0 q) ∧
      ReadOK s₀ V15 (sp + (-64#64)) 16 (pair16 (scMul cur cur).d0 (scMul cur cur).d1) ∧
      ReadOK s₀ V15 (sp + (-48#64)) 16 (pair16 (scMul cur cur).d2 (scMul cur cur).d3) ∧
      ReadOK s₀ V15 (sp + (-32#64)) 16 (pair16 x29_0 x30_0) ∧
      ReadOK s₀ V15 (sp + (-16#64)) 16 (pair16 x20_0 x19_0) ∧
      Contract E (pcAt base 11) (pcAt base 15)
        (atState s₀ g (sp + (-64#64)) fl V)
        (atState s₀ g15 (sp + (-64#64)) none V15) := by
  let sp' := sp + (-64#64)
  have hB2 := block2 E good det s₀ base g sp' fl V hCode ⟨trivial⟩
  let g14 := b2_g_14 base g sp' fl V
  have hg14_0 : g14[0]'(by decide) = sp' := by
    unfold g14 b2_g_14 b2_g_13 b2_g_12
    rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)]
    exact addImm_sp0 _ _ _ 0#5
  have hg14_1 : g14[1]'(by decide) = sp' := by
    unfold g14 b2_g_14 b2_g_13
    rw [gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)]
    exact addImm_sp0 _ _ _ 1#5
  have hg14_2 : g14[2]'(by decide) = sp' := by
    unfold g14 b2_g_14; rw [gpr_set_eq (by decide)]; exact addImm_sp0 _ _ _ 2#5
  have hg14_hi : ∀ (r : Nat) (hr : r < 31), 19 ≤ r → g14[r]'hr = g[r]'hr := by
    intro r hr h19
    unfold g14 b2_g_14 b2_g_13 b2_g_12
    rw [gpr_set_ne hr (ne_ge19_le2 h19 (by decide)), gpr_set_ne hr (ne_ge19_le2 h19 (by decide)), gpr_set_ne hr (ne_ge19_le2 h19 (by decide))]
  let g14' := g14.setIfInBounds 30 (pcAt base 14 + 4#64)
  have hpc15 := pcAt_14_15 base
  have ⟨hSp'Al, hAlSp'0⟩ := align16_shift sp (-64#64) (by decide) hStk.hSpAl
  have ⟨_, hAlSp'16⟩ := align16_shift sp (-48#64) (by decide) hStk.hSpAl
  have hsp'm48 : sp' + (-48#64) = sp + (-112#64) := sp_sub_add sp (-64#64) (-48#64) (-112#64) (by decide)
  have hsp'm32 : sp' + (-32#64) = sp + (-96#64) := sp_sub_add sp (-64#64) (-32#64) (-96#64) (by decide)
  have hsp'm16 : sp' + (-16#64) = sp + (-80#64) := sp_sub_add sp (-64#64) (-16#64) (-80#64) (by decide)
  have hsp'p16 : sp' + 16#64 = sp + (-48#64) := sp_sub_add sp (-64#64) 16#64 (-48#64) (by decide)
  have hs0 : sp + (-112#64) + BitVec.ofNat 64 0 = sp + (-112#64) := BitVec.add_zero _
  have hs16 : sp + (-112#64) + BitVec.ofNat 64 16 = sp + (-96#64) := sp_sub_add sp (-112#64) 16#64 (-96#64) (by decide)
  have hs32 : sp + (-112#64) + BitVec.ofNat 64 32 = sp + (-80#64) := sp_sub_add sp (-112#64) 32#64 (-80#64) (by decide)
  have hs48 : sp + (-112#64) + BitVec.ofNat 64 48 = sp' := sp_sub_add sp (-112#64) 48#64 (-64#64) (by decide)
  have hs64 : sp + (-112#64) + BitVec.ofNat 64 64 = sp + (-48#64) := sp_sub_add sp (-112#64) 64#64 (-48#64) (by decide)
  have hs80 : sp + (-112#64) + BitVec.ofNat 64 80 = sp + (-32#64) := sp_sub_add sp (-112#64) 80#64 (-32#64) (by decide)
  have hs96 : sp + (-112#64) + BitVec.ofNat 64 96 = sp + (-16#64) := sp_sub_add sp (-112#64) 96#64 (-16#64) (by decide)
  have hd0_48 : Disjoint64 (sp + (-112#64)) 16 sp' 16 := by
    rw [← hs0, ← hs48]; exact sp_disj16 sp hStk.hSpLo 0 48 (by decide) (by decide) (Or.inl (by decide))
  have hd16_48 : Disjoint64 (sp + (-96#64)) 16 sp' 16 := by
    rw [← hs16, ← hs48]; exact sp_disj16 sp hStk.hSpLo 16 48 (by decide) (by decide) (Or.inl (by decide))
  have hd0_64 : Disjoint64 (sp + (-112#64)) 16 (sp + (-48#64)) 16 := by
    rw [← hs0, ← hs64]; exact sp_disj16 sp hStk.hSpLo 0 64 (by decide) (by decide) (Or.inl (by decide))
  have hd16_64 : Disjoint64 (sp + (-96#64)) 16 (sp + (-48#64)) 16 := by
    rw [← hs16, ← hs64]; exact sp_disj16 sp hStk.hSpLo 16 64 (by decide) (by decide) (Or.inl (by decide))
  have hd32_64 : Disjoint64 (sp + (-80#64)) 16 (sp + (-48#64)) 16 := by
    rw [← hs32, ← hs64]; exact sp_disj16 sp hStk.hSpLo 32 64 (by decide) (by decide) (Or.inl (by decide))
  have hd48_0 : Disjoint64 sp' 16 (sp + (-112#64)) 16 := by
    rw [← hs0, ← hs48]; exact sp_disj16 sp hStk.hSpLo 48 0 (by decide) (by decide) (Or.inr (by decide))
  have hd64_0 : Disjoint64 (sp + (-48#64)) 16 (sp + (-112#64)) 16 := by
    rw [← hs0, ← hs64]; exact sp_disj16 sp hStk.hSpLo 64 0 (by decide) (by decide) (Or.inr (by decide))
  have hd64_48 : Disjoint64 (sp + (-48#64)) 16 sp' 16 := by
    rw [← hs64, ← hs48]; exact sp_disj16 sp hStk.hSpLo 64 48 (by decide) (by decide) (Or.inr (by decide))
  have hMul := ct_sc_mul_ret_contract E good det s₀ mulBase hMulCode g14' sp' none V
    sp' sp' sp' (pcAt base 15) (words 15) cur cur
    (hCode.1 15 (by decide)) hRetLow
    (by unfold g14'; rw [gpr_set_ne (by decide) (by decide)]; exact hg14_0)
    (by unfold g14'; rw [gpr_set_ne (by decide) (by decide)]; exact hg14_1)
    (by unfold g14'; rw [gpr_set_ne (by decide) (by decide)]; exact hg14_2)
    (by unfold g14'; rw [gpr_set_eq (by decide)]; exact hpc15)
    hSp'Al
    (by rw [hsp'm48]; exact hStk.hWr0)
    (by rw [hsp'm32]; exact hStk.hWr1)
    (by rw [hsp'm16]; exact hStk.hWr2)
    (by rw [hsp'm48]; exact norm_slice hStk.hNorm 0 (by decide) (-112#64) (by decide))
    (by rw [hsp'm32]; exact norm_slice hStk.hNorm 16 (by decide) (-96#64) (by decide))
    (by rw [hsp'm16]; exact norm_slice hStk.hNorm 32 (by decide) (-80#64) (by decide))
    (by rw [hsp'm48, ← hs0]; exact sp_low16 sp hStk.hSpLo hStk.hSpHi 0 (by decide))
    (by rw [hsp'm32, ← hs16]; exact sp_low16 sp hStk.hSpLo hStk.hSpHi 16 (by decide))
    (by rw [hsp'm16, ← hs32]; exact sp_low16 sp hStk.hSpLo hStk.hSpHi 32 (by decide))
    (by rw [hsp'm48]; exact hd0_48)
    (by rw [hsp'm48]; exact hd0_48)
    (by rw [hsp'm32]; exact hd16_48)
    (by rw [hsp'm48, hsp'p16]; exact hd0_64)
    (by rw [hsp'm32, hsp'p16]; exact hd16_64)
    (by rw [hsp'm16, hsp'p16]; exact hd32_64)
    (by rw [hsp'm48, hsp'p16]; exact hd0_64)
    (by rw [hsp'm32, hsp'p16]; exact hd16_64)
    (by rw [hsp'm16, hsp'p16]; exact hd32_64)
    (by rw [hsp'm48]; exact hd48_0)
    (by rw [hsp'm48, hsp'p16]; exact hd64_0)
    hCurLo (by rw [hsp'p16]; exact hCurHi) hCurLo (by rw [hsp'p16]; exact hCurHi)
    hStk.hWr3 hAlSp'0 (by rw [hsp'p16]; exact hStk.hWr4) (by rw [hsp'p16]; exact hAlSp'16)
  obtain ⟨g15, hcal15, hMulC⟩ := hMul
  let V15 := patchLimbs4 (patchStack48 V sp' (g14'[24]'(by decide)) (g14'[23]'(by decide))
    (g14'[22]'(by decide)) (g14'[21]'(by decide)) (g14'[20]'(by decide)) (g14'[19]'(by decide)))
    sp' (scMul cur cur)
  have hBlC : Contract E (pcAt base 14) (pcAt base 15) (atState s₀ g14 sp' fl V) (atState s₀ g15 sp' none V15) := by
    exact callSnap good det hBl hpc15 hMulC
  have hV15_out : ∀ q, Disjoint64 (sp + (-112#64)) 112 q 1 → V15 q = V0 q := by
    intro q hq
    have hV15_eq : V15 q = V q := by
      unfold V15 patchLimbs4 patchStack48
      rw [hsp'p16, hsp'm16, hsp'm32, hsp'm48, ← hs64, ← hs48, ← hs32, ← hs16]
      rw [patch_eq_of_disj (sp_disj_out sp q hStk.hSpLo hq 64 (by decide)),
          patch_eq_of_disj (sp_disj_out sp q hStk.hSpLo hq 48 (by decide)),
          patch_eq_of_disj (sp_disj_out sp q hStk.hSpLo hq 32 (by decide)),
          patch_eq_of_disj (sp_disj_out sp q hStk.hSpLo hq 16 (by decide))]
      rw [← hs0, patch_eq_of_disj (sp_disj_out sp q hStk.hSpLo hq 0 (by decide))]
    exact hV15_eq.trans (hV0 q hq)
  have hV15_agree_hi : ∀ p, Disjoint64 (sp + (-112#64)) 80 p 16 →
      ∀ j < 16, V15 (p + BitVec.ofNat 64 j) = V (p + BitVec.ofNat 64 j) := by
    intro p hp j hj
    unfold V15 patchLimbs4 patchStack48
    rw [hsp'p16, hsp'm16, hsp'm32, hsp'm48, ← hs64, ← hs48, ← hs32, ← hs16]
    rw [patch_eq_of_disj (sp_disj_hi sp p hStk.hSpLo hp 64 (by decide) j hj),
        patch_eq_of_disj (sp_disj_hi sp p hStk.hSpLo hp 48 (by decide) j hj),
        patch_eq_of_disj (sp_disj_hi sp p hStk.hSpLo hp 32 (by decide) j hj),
        patch_eq_of_disj (sp_disj_hi sp p hStk.hSpLo hp 16 (by decide) j hj)]
    rw [← hs0, patch_eq_of_disj (sp_disj_hi sp p hStk.hSpLo hp 0 (by decide) j hj)]
  have hCurLo' : ReadOK s₀ V15 sp' 16 (pair16 (scMul cur cur).d0 (scMul cur cur).d1) := by
    unfold V15 patchLimbs4
    have h1 := readOK_patch_stp16 (V := patchStack48 V sp' (g14'[24]'(by decide)) (g14'[23]'(by decide))
      (g14'[22]'(by decide)) (g14'[21]'(by decide)) (g14'[20]'(by decide)) (g14'[19]'(by decide)))
      (p := sp') (lo := (scMul cur cur).d0) (hi := (scMul cur cur).d1)
      (norm_slice hStk.hNorm 48 (by decide) (-64#64) (by decide))
      (by rw [← hs48]; exact sp_low16 sp hStk.hSpLo hStk.hSpHi 48 (by decide))
    rw [hsp'p16]
    exact readOK_patch_disjoint h1 hd64_48
  have hCurHi' : ReadOK s₀ V15 (sp + (-48#64)) 16 (pair16 (scMul cur cur).d2 (scMul cur cur).d3) := by
    unfold V15 patchLimbs4
    rw [← hsp'p16]
    exact readOK_patch_stp16
      (by rw [hsp'p16]; exact norm_slice hStk.hNorm 64 (by decide) (-48#64) (by decide))
      (by rw [hsp'p16, ← hs64]; exact sp_low16 sp hStk.hSpLo hStk.hSpHi 64 (by decide))
  refine ⟨g15, V15, ?_, hV15_out, hCurLo', hCurHi', ?_, ?_, Contract.seq hB2 hBlC⟩
  · intro r hr h19 h29
    rw [hcal15 r hr h19]; unfold g14'; rw [gpr_set_ne hr (ne_ge19_lt30 h29), hg14_hi r hr h19]
  · exact readOK_of_agree hSavFP (hV15_agree_hi _ (by rw [← hs80]; exact sp_disj_hi_slot sp hStk.hSpLo 80 (by decide)))
  · exact readOK_of_agree hSav19 (hV15_agree_hi _ (by rw [← hs96]; exact sp_disj_hi_slot sp hStk.hSpLo 96 (by decide)))

/-! ## Loop induction (`[11 .. 17)`) -/

/-- Live values at word 11. The low 32-bit counter still has k + 1
iterations to perform. Both saved pairs remain readable across each BL. -/
structure LoopHead (s₀ : State) (sp rPtr : BitVec 64) (orig : Vector (BitVec 64) 31)
    (V0 : Bytes) (k : Nat) (g : Vector (BitVec 64) 31) (V : Bytes) (cur : Limbs4) : Prop where
  dst : g[19] = rPtr
  remaining : g[20] = BitVec.ofNat 64 (k + 1)
  outside : ∀ q, Disjoint64 (sp + (-112#64)) 112 q 1 → V q = V0 q
  lo : ReadOK s₀ V (sp + (-64#64)) 16 (pair16 cur.d0 cur.d1)
  hi : ReadOK s₀ V (sp + (-48#64)) 16 (pair16 cur.d2 cur.d3)
  link : ReadOK s₀ V (sp + (-32#64)) 16 (pair16 (orig[29]'(by decide)) (orig[30]'(by decide)))
  saved : ReadOK s₀ V (sp + (-16#64)) 16 (pair16 (orig[20]'(by decide)) (orig[19]'(by decide)))

/-- The state predicate used by the loop description. The zero-count
branch bypasses this header, so k is strictly smaller than n. -/
def LoopInv (s₀ : State) (sp rPtr : BitVec 64) (orig : Vector (BitVec 64) 31)
    (V0 : Bytes) (a : Limbs4) (n k : Nat) (s : State) : Prop :=
  k < n ∧ n < 2 ^ 32 ∧ ∃ g fl V, atState s₀ g (sp + (-64#64)) fl V s ∧
    (∀ (i : Nat) (hi : i < 31), 21 ≤ i → i ≤ 28 → g[i]'hi = orig[i]'hi) ∧
    LoopHead s₀ sp rPtr orig V0 k g V (scSqrN a (n - 1 - k))

theorem sqr_loop_iter (E : Env) (good : E.Safe) (det : CodeDet E.code) (s₀ : State)
    (base mulBase : BitVec 64) (blOff : BitVec 26)
    (hCode : Gen.CtScSqrNBlocks.CodeAt E base)
    (hMulCode : Gen.CtScMulBlocks.CodeAt E mulBase)
    (hBl : BlSiteOK E (pcAt base 14) (Gen.CtScMulBlocks.pcAt mulBase 0) blOff)
    (hRetLow : (pcAt base 15).toNat < 2 ^ 55)
    (hLoopLow : (Table.destination (pcAt base 16) (⟨524283, 1⟩ : Branch.BCond.Fields).imm19).toNat < 2 ^ 55)
    (sp : BitVec 64) (hStk : SqrNStackOK E s₀ sp)
    (rPtr : BitVec 64) (orig : Vector (BitVec 64) 31) (V0 : Bytes) :
    ∀ (k : Nat) (_hk : k + 1 < 2 ^ 32)
      (g : Vector (BitVec 64) 31) (fl : Option (BitVec 4)) (V : Bytes) (cur : Limbs4),
      LoopHead s₀ sp rPtr orig V0 k g V cur →
      ∃ g' fl' V',
        g'[19]'(by decide) = rPtr ∧
        (∀ (r : Nat) (hr : r < 31), 21 ≤ r → r ≤ 28 → g'[r]'hr = g[r]'hr) ∧
        (∀ q, Disjoint64 (sp + (-112#64)) 112 q 1 → V' q = V0 q) ∧
        ReadOK s₀ V' (sp + (-64#64)) 16 (pair16 (scSqrN cur (k + 1)).d0 (scSqrN cur (k + 1)).d1) ∧
        ReadOK s₀ V' (sp + (-48#64)) 16 (pair16 (scSqrN cur (k + 1)).d2 (scSqrN cur (k + 1)).d3) ∧
        ReadOK s₀ V' (sp + (-32#64)) 16 (pair16 (orig[29]'(by decide)) (orig[30]'(by decide))) ∧
        ReadOK s₀ V' (sp + (-16#64)) 16 (pair16 (orig[20]'(by decide)) (orig[19]'(by decide))) ∧
        Contract E (pcAt base 11) (pcAt base 17)
          (atState s₀ g (sp + (-64#64)) fl V)
          (atState s₀ g' (sp + (-64#64)) fl' V') := by
  intro k
  induction k with
  | zero =>
    intro _hk g fl V cur head
    obtain ⟨hg19,hg20,hV0,hCurLo,hCurHi,hSavFP,hSav19⟩ := head
    obtain ⟨g15, V15, hcal15, hV15_out, hCurLo', hCurHi', hSavFP', hSav19', hStepC⟩ :=
      sqr_loop_step E good det s₀ base mulBase blOff hCode hMulCode hBl hRetLow
        sp hStk (orig[29]'(by decide)) (orig[30]'(by decide)) (orig[20]'(by decide)) (orig[19]'(by decide)) V0 g fl V cur hV0 hCurLo hCurHi hSavFP hSav19
    have hg15_20 : g15[20]'(by decide) = BitVec.ofNat 64 1 :=
      (hcal15 20 (by decide) (by decide) (by decide)).trans hg20
    have hdec := subs32_dec_val_ne (pcAt base 15) (sp + (-64#64)) g15 0 (by decide) hg15_20
    have hB3 := block3_fall E good det s₀ base g15 (sp + (-64#64)) none V15 hCode ⟨trivial⟩ hLoopLow
      (by unfold b3_fl_16; exact hdec.2.trans (by decide))
    refine ⟨b3_g_16 base g15 (sp + (-64#64)) none V15, some (b3_fl_16 base g15 (sp + (-64#64)) none V15), V15,
      ?_, ?_, hV15_out, hCurLo', hCurHi', hSavFP', hSav19', Contract.seq hStepC hB3⟩
    · unfold b3_g_16; rw [gpr_set_ne (by decide) (by decide), hcal15 19 (by decide) (by decide) (by decide), hg19]
    · intro r hr h21 h28; unfold b3_g_16; rw [gpr_set_ne hr (ne_ge21_20 h21), hcal15 r hr (ge19_of_ge21 h21) (le29_of_le28 h28)]
  | succ k ih =>
    intro hk g fl V cur head
    obtain ⟨hg19,hg20,hV0,hCurLo,hCurHi,hSavFP,hSav19⟩ := head
    obtain ⟨g15, V15, hcal15, hV15_out, hCurLo', hCurHi', hSavFP', hSav19', hStepC⟩ :=
      sqr_loop_step E good det s₀ base mulBase blOff hCode hMulCode hBl hRetLow
        sp hStk (orig[29]'(by decide)) (orig[30]'(by decide)) (orig[20]'(by decide)) (orig[19]'(by decide)) V0 g fl V cur hV0 hCurLo hCurHi hSavFP hSav19
    have hg15_20 : g15[20]'(by decide) = BitVec.ofNat 64 (k + 1 + 1) :=
      (hcal15 20 (by decide) (by decide) (by decide)).trans hg20
    have hdec := subs32_dec_val_ne (pcAt base 15) (sp + (-64#64)) g15 (k + 1) hk hg15_20
    have hB3 := block3_taken E good det s₀ base g15 (sp + (-64#64)) none V15 hCode ⟨trivial⟩ hLoopLow
      (by unfold b3_fl_16; exact hdec.2.trans (by simp))
    have hNext := ih (by omega) (b3_g_16 base g15 (sp + (-64#64)) none V15)
      (some (b3_fl_16 base g15 (sp + (-64#64)) none V15)) V15 (scMul cur cur)
      ⟨(by unfold b3_g_16; rw [gpr_set_ne (by decide) (by decide), hcal15 19 (by decide) (by decide) (by decide), hg19]),
      (by unfold b3_g_16; rw [gpr_set_eq (by decide)]; exact hdec.1),
      hV15_out, hCurLo', hCurHi', hSavFP', hSav19'⟩
    obtain ⟨g', fl', V', hg'19, hcal', hV'0, hResLo, hResHi, hSavFP'', hSav19'', hTailC⟩ := hNext
    rw [scSqrN_step] at hResLo hResHi
    refine ⟨g', fl', V', hg'19, ?_, hV'0, hResLo, hResHi, hSavFP'', hSav19'',
      Contract.seq hStepC (Contract.seq hB3 hTailC)⟩
    intro r hr h21 h28
    rw [hcal' r hr h21 h28]; unfold b3_g_16; rw [gpr_set_ne hr (ne_ge21_20 h21), hcal15 r hr (ge19_of_ge21 h21) (le29_of_le28 h28)]

/-! ## Top-level `ct_sc_sqr_n` contract (pre-RET and through-RET) -/

theorem ct_sc_sqr_n_contract (E : Env) (good : E.Safe) (det : CodeDet E.code) (s₀ : State)
    (base mulBase : BitVec 64) (blOff : BitVec 26)
    (hCode : Gen.CtScSqrNBlocks.CodeAt E base)
    (hMulCode : Gen.CtScMulBlocks.CodeAt E mulBase)
    (hBl : BlSiteOK E (pcAt base 14) (Gen.CtScMulBlocks.pcAt mulBase 0) blOff)
    (hRetLow : (pcAt base 15).toNat < 2 ^ 55)
    (hCbzLow : (Table.destination (pcAt base 9) (⟨0, 8, 2⟩ : Branch.CBZ.Fields).imm19).toNat < 2 ^ 55)
    (hLoopLow : (Table.destination (pcAt base 16) (⟨524283, 1⟩ : Branch.BCond.Fields).imm19).toNat < 2 ^ 55)
    (g : Vector (BitVec 64) 31) (sp : BitVec 64) (fl : Option (BitVec 4)) (V : Bytes)
    (rPtr aPtr : BitVec 64) (n : Nat) (hn : n < 2 ^ 32) (a : Limbs4)
    (hx0 : g[0]'(by decide) = rPtr) (hx1 : g[1]'(by decide) = aPtr)
    (hx2 : (g[2]'(by decide)).extractLsb' 0 32 = BitVec.ofNat 32 n)
    (hStk : SqrNStackOK E s₀ sp)
    (hDisjA : Disjoint64 (sp + (-112#64)) 112 aPtr 32)
    (hDisjR : Disjoint64 (sp + (-112#64)) 112 rPtr 32)
    (hReadALo : ReadOK s₀ V aPtr 16 (pair16 a.d0 a.d1))
    (hReadAHi : ReadOK s₀ V (aPtr + 16#64) 16 (pair16 a.d2 a.d3))
    (hWrRLo : WriteNormalOK E s₀ rPtr 16) (hAlRLo : Mem.Store.isAligned rPtr 8 = true)
    (hWrRHi : WriteNormalOK E s₀ (rPtr + 16#64) 16) (hAlRHi : Mem.Store.isAligned (rPtr + 16#64) 8 = true) :
    ∃ g' fl' V_stk,
      (∀ (r : Nat) (hr : r < 31), 19 ≤ r → g'[r]'hr = g[r]'hr) ∧
      (∀ q, Disjoint64 (sp + (-112#64)) 112 q 1 → V_stk q = V q) ∧
      Contract E (pcAt base 0) (pcAt base 24)
        (atState s₀ g sp fl V)
        (atState s₀ g' sp fl' (patchLimbs4 V_stk rPtr (scSqrN a n))) := by
  let sp' := sp + (-64#64)
  have hsp1 : b0_sp_1 base g sp fl V a.d0 a.d1 a.d2 a.d3 = sp' := addImm_sub64 _ _ _
  have ⟨hSp'Al, hAlSp0⟩ := align16_shift sp (-64#64) (by decide) hStk.hSpAl
  have ⟨_, hAlSp16⟩ := align16_shift sp (-48#64) (by decide) hStk.hSpAl
  have ⟨_, hAlSp32⟩ := align16_shift sp (-32#64) (by decide) hStk.hSpAl
  have ⟨_, hAlSp48⟩ := align16_shift sp (-16#64) (by decide) hStk.hSpAl
  have hs48 : sp + (-112#64) + BitVec.ofNat 64 48 = sp + (-64#64) := sp_sub_add sp (-112#64) 48#64 (-64#64) (by decide)
  have hs64 : sp + (-112#64) + BitVec.ofNat 64 64 = sp + (-48#64) := sp_sub_add sp (-112#64) 64#64 (-48#64) (by decide)
  have hs80 : sp + (-112#64) + BitVec.ofNat 64 80 = sp + (-32#64) := sp_sub_add sp (-112#64) 80#64 (-32#64) (by decide)
  have hs96 : sp + (-112#64) + BitVec.ofNat 64 96 = sp + (-16#64) := sp_sub_add sp (-112#64) 96#64 (-16#64) (by decide)
  have haddr_2 : baseOf (b0_g_2 base g sp fl V a.d0 a.d1 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 a.d2 a.d3) 31#5 + LoadStore.StpOffset.offset ⟨1, 6, 19, 31, 20⟩ = sp + (-16#64) := by
    simp only [baseOf, show (31#5 : BitVec 5).toNat = 31 by decide, ↓reduceIte]; rw [hsp1, stpOff_48s]; exact sp_sub_add sp (-64#64) 48#64 (-16#64) (by decide)
  have haddr_4 : baseOf (b0_g_4 base g sp fl V a.d0 a.d1 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 a.d2 a.d3) 31#5 + LoadStore.StpOffset.offset ⟨1, 4, 30, 31, 29⟩ = sp + (-32#64) := by
    simp only [baseOf, show (31#5 : BitVec 5).toNat = 31 by decide, ↓reduceIte]; rw [hsp1, stpOff_32s]; exact sp_sub_add sp (-64#64) 32#64 (-32#64) (by decide)
  have haddr_6 : baseOf (b0_g_6 base g sp fl V a.d0 a.d1 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 a.d2 a.d3) 31#5 + LoadStore.StpOffset.offset ⟨1, 0, 9, 31, 8⟩ = sp + (-64#64) := by
    simp only [baseOf, show (31#5 : BitVec 5).toNat = 31 by decide, ↓reduceIte]; rw [hsp1, stpOff_0s, BitVec.add_zero]
  have haddr_8 : baseOf (b0_g_8 base g sp fl V a.d0 a.d1 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 a.d2 a.d3) 31#5 + LoadStore.StpOffset.offset ⟨1, 2, 10, 31, 8⟩ = sp + (-48#64) := by
    simp only [baseOf, show (31#5 : BitVec 5).toNat = 31 by decide, ↓reduceIte]; rw [hsp1, stpOff_16s]; exact sp_sub_add sp (-64#64) 16#64 (-48#64) (by decide)
  have hg4_19 : (b0_g_4 base g sp fl V a.d0 a.d1 a.d2 a.d3)[19]'(by decide) = rPtr := by
    unfold b0_g_4
    rw [show (LogicalShift.Orr.operands ⟨1, 0, 0, 0, 31, 19⟩).Rd.toNat = 19 by decide]
    rw [gpr_set_eq (by decide), orr64_mov_val _ 0 19 (by decide)]; change (b0_g_2 base g sp fl V a.d0 a.d1 a.d2 a.d3)[0]'(by decide) = rPtr
    unfold b0_g_2; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), hx0]
  have hg6_1 : (b0_g_6 base g sp fl V a.d0 a.d1 a.d2 a.d3)[1]'(by decide) = aPtr := by
    unfold b0_g_6; rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_4; rw [show (LogicalShift.Orr.operands ⟨1, 0, 0, 0, 31, 19⟩).Rd.toNat = 19 by decide, gpr_set_ne (by decide) (by decide)]
    unfold b0_g_2; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), hx1]
  have hg8_hi : ∀ (r : Nat) (hr : r < 31), (r = 2 ∨ (20 ≤ r ∧ r ≤ 28)) →
      (b0_g_8 base g sp fl V a.d0 a.d1 a.d2 a.d3)[r]'hr = g[r]'hr := by
    intro r hr hrc
    unfold b0_g_8; rw [gpr_set_ne hr (ne_rc_lo hrc (by decide)), gpr_set_ne hr (ne_rc_lo hrc (by decide))]
    unfold b0_g_6; rw [gpr_set_ne hr (ne_rc_lo hrc (by decide))]
    unfold b0_g_4; rw [show (LogicalShift.Orr.operands ⟨1, 0, 0, 0, 31, 19⟩).Rd.toNat = 19 by decide, gpr_set_ne hr (ne_rc_lo hrc (by decide))]
    unfold b0_g_2; rw [gpr_set_ne hr (ne_rc_lo hrc (by decide)), gpr_set_ne hr (ne_rc_lo hrc (by decide))]
  have hg8_19 : (b0_g_8 base g sp fl V a.d0 a.d1 a.d2 a.d3)[19]'(by decide) = rPtr := by
    unfold b0_g_8; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]
    unfold b0_g_6; rw [gpr_set_ne (by decide) (by decide)]; exact hg4_19
  have hV3 : b0_V_3 base g sp fl V a.d0 a.d1 a.d2 a.d3 = patch V (sp + (-16#64)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (g[20]'(by decide)) (g[19]'(by decide))).extractLsb' (8 * j) 8) := by
    unfold b0_V_3; rw [haddr_2, storeData64_onGpr _ 20#5 (by decide), storeData64_onGpr _ 19#5 (by decide)]
    simp only [BitVec.toNat_ofNat]; unfold b0_g_2
    rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]
  have hV5 : b0_V_5 base g sp fl V a.d0 a.d1 a.d2 a.d3 = patch (b0_V_3 base g sp fl V a.d0 a.d1 a.d2 a.d3) (sp + (-32#64)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE (g[29]'(by decide)) (g[30]'(by decide))).extractLsb' (8 * j) 8) := by
    unfold b0_V_5; rw [haddr_4, storeData64_onGpr _ 29#5 (by decide), storeData64_onGpr _ 30#5 (by decide)]
    simp only [BitVec.toNat_ofNat]; unfold b0_g_4
    rw [show (LogicalShift.Orr.operands ⟨1, 0, 0, 0, 31, 19⟩).Rd.toNat = 19 by decide, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]
    unfold b0_g_2; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]
  have hV7 : b0_V_7 base g sp fl V a.d0 a.d1 a.d2 a.d3 = patch (b0_V_5 base g sp fl V a.d0 a.d1 a.d2 a.d3) (sp + (-64#64)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE a.d0 a.d1).extractLsb' (8 * j) 8) := by
    unfold b0_V_7; rw [haddr_6, storeData64_onGpr _ 8#5 (by decide), storeData64_onGpr _ 9#5 (by decide)]
    simp only [BitVec.toNat_ofNat]; unfold b0_g_6; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]
    unfold b0_g_4; rw [show (LogicalShift.Orr.operands ⟨1, 0, 0, 0, 31, 19⟩).Rd.toNat = 19 by decide, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]
    unfold b0_g_2; rw [gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide), gpr_set_eq (by decide)]
  have hV9 : b0_V_9 base g sp fl V a.d0 a.d1 a.d2 a.d3 = patch (b0_V_7 base g sp fl V a.d0 a.d1 a.d2 a.d3) (sp + (-48#64)) 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE a.d2 a.d3).extractLsb' (8 * j) 8) := by
    unfold b0_V_9; rw [haddr_8, storeData64_onGpr _ 8#5 (by decide), storeData64_onGpr _ 10#5 (by decide)]
    simp only [BitVec.toNat_ofNat]; unfold b0_g_8; rw [gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide), gpr_set_eq (by decide)]
  have hOk0 : Block0Ok E s₀ base g sp fl V a.d0 a.d1 a.d2 a.d3 := {
    hRead_1 := by rw [baseOf_gpr _ _ 1#5 (by decide), ldpOff_0a]; simp only [BitVec.toNat_ofNat, BitVec.add_zero, hx1]; exact hReadALo
    hWr_2 := by rw [haddr_2]; exact hStk.hWr6
    hAl_2 := by rw [haddr_2]; exact hAlSp48
    hSp_2 := fun _ => by rw [hsp1]; exact hSp'Al
    hWr_4 := by rw [haddr_4]; exact hStk.hWr5
    hAl_4 := by rw [haddr_4]; exact hAlSp32
    hSp_4 := fun _ => by rw [hsp1]; exact hSp'Al
    hWr_6 := by rw [haddr_6]; exact hStk.hWr3
    hAl_6 := by rw [haddr_6]; exact hAlSp0
    hSp_6 := fun _ => by rw [hsp1]; exact hSp'Al
    hRead_7 := by
      rw [baseOf_gpr _ _ 1#5 (by decide), ldpOff_16a]; simp only [BitVec.toNat_ofNat, hg6_1]
      rw [hV7, hV5, hV3]
      refine readOK_patch_disjoint (readOK_patch_disjoint (readOK_patch_disjoint hReadAHi ?_) ?_) ?_
      · rw [← hs96]; exact sp_disj_buf sp aPtr hStk.hSpLo hDisjA 96 16 (by decide) (by decide)
      · rw [← hs80]; exact sp_disj_buf sp aPtr hStk.hSpLo hDisjA 80 16 (by decide) (by decide)
      · rw [← hs48]; exact sp_disj_buf sp aPtr hStk.hSpLo hDisjA 48 16 (by decide) (by decide)
    hWr_8 := by rw [haddr_8]; exact hStk.hWr4
    hAl_8 := by rw [haddr_8]; exact hAlSp16
    hSp_8 := fun _ => by rw [hsp1]; exact hSp'Al
  }
  have hV9_out : ∀ q, Disjoint64 (sp + (-112#64)) 112 q 1 → b0_V_9 base g sp fl V a.d0 a.d1 a.d2 a.d3 q = V q := by
    intro q hq
    rw [hV9, hV7, hV5, hV3, ← hs64, ← hs48, ← hs80, ← hs96]
    rw [patch_eq_of_disj (sp_disj_out sp q hStk.hSpLo hq 64 (by decide)),
        patch_eq_of_disj (sp_disj_out sp q hStk.hSpLo hq 48 (by decide)),
        patch_eq_of_disj (sp_disj_out sp q hStk.hSpLo hq 80 (by decide)),
        patch_eq_of_disj (sp_disj_out sp q hStk.hSpLo hq 96 (by decide))]
  have hV9_aLo : ReadOK s₀ (b0_V_9 base g sp fl V a.d0 a.d1 a.d2 a.d3) (sp + (-64#64)) 16 (pair16 a.d0 a.d1) := by
    rw [hV9, hV7]
    exact readOK_patch_disjoint (readOK_patch_stp16 (norm_slice hStk.hNorm 48 (by decide) (-64#64) (by decide))
      (by rw [← hs48]; exact sp_low16 sp hStk.hSpLo hStk.hSpHi 48 (by decide)))
      (by rw [← hs64, ← hs48]; exact sp_disj16 sp hStk.hSpLo 64 48 (by decide) (by decide) (Or.inr (by decide)))
  have hV9_aHi : ReadOK s₀ (b0_V_9 base g sp fl V a.d0 a.d1 a.d2 a.d3) (sp + (-48#64)) 16 (pair16 a.d2 a.d3) := by
    rw [hV9]
    exact readOK_patch_stp16 (norm_slice hStk.hNorm 64 (by decide) (-48#64) (by decide))
      (by rw [← hs64]; exact sp_low16 sp hStk.hSpLo hStk.hSpHi 64 (by decide))
  have hV9_savFP : ReadOK s₀ (b0_V_9 base g sp fl V a.d0 a.d1 a.d2 a.d3) (sp + (-32#64)) 16 (pair16 (g[29]'(by decide)) (g[30]'(by decide))) := by
    rw [hV9, hV7, hV5]
    exact readOK_patch_disjoint (readOK_patch_disjoint
      (readOK_patch_stp16 (norm_slice hStk.hNorm 80 (by decide) (-32#64) (by decide))
        (by rw [← hs80]; exact sp_low16 sp hStk.hSpLo hStk.hSpHi 80 (by decide)))
      (by rw [← hs48, ← hs80]; exact sp_disj16 sp hStk.hSpLo 48 80 (by decide) (by decide) (Or.inl (by decide))))
      (by rw [← hs64, ← hs80]; exact sp_disj16 sp hStk.hSpLo 64 80 (by decide) (by decide) (Or.inl (by decide)))
  have hV9_sav19 : ReadOK s₀ (b0_V_9 base g sp fl V a.d0 a.d1 a.d2 a.d3) (sp + (-16#64)) 16 (pair16 (g[20]'(by decide)) (g[19]'(by decide))) := by
    rw [hV9, hV7, hV5, hV3]
    exact readOK_patch_disjoint (readOK_patch_disjoint (readOK_patch_disjoint
      (readOK_patch_stp16 (norm_slice hStk.hNorm 96 (by decide) (-16#64) (by decide))
        (by rw [← hs96]; exact sp_low16 sp hStk.hSpLo hStk.hSpHi 96 (by decide)))
      (by rw [← hs80, ← hs96]; exact sp_disj16 sp hStk.hSpLo 80 96 (by decide) (by decide) (Or.inl (by decide))))
      (by rw [← hs48, ← hs96]; exact sp_disj16 sp hStk.hSpLo 48 96 (by decide) (by decide) (Or.inl (by decide))))
      (by rw [← hs64, ← hs96]; exact sp_disj16 sp hStk.hSpLo 64 96 (by decide) (by decide) (Or.inl (by decide)))
  have hTo17 : ∃ g17 fl17 V17,
      g17[19]'(by decide) = rPtr ∧
      (∀ (r : Nat) (hr : r < 31), 21 ≤ r → r ≤ 28 → g17[r]'hr = g[r]'hr) ∧
      (∀ q, Disjoint64 (sp + (-112#64)) 112 q 1 → V17 q = V q) ∧
      ReadOK s₀ V17 (sp + (-64#64)) 16 (pair16 (scSqrN a n).d0 (scSqrN a n).d1) ∧
      ReadOK s₀ V17 (sp + (-48#64)) 16 (pair16 (scSqrN a n).d2 (scSqrN a n).d3) ∧
      ReadOK s₀ V17 (sp + (-32#64)) 16 (pair16 (g[29]'(by decide)) (g[30]'(by decide))) ∧
      ReadOK s₀ V17 (sp + (-16#64)) 16 (pair16 (g[20]'(by decide)) (g[19]'(by decide))) ∧
      Contract E (pcAt base 0) (pcAt base 17) (atState s₀ g sp fl V) (atState s₀ g17 sp' fl17 V17) := by
    cases n with
    | zero =>
      have hcbz : cbzIsZero 0#1 2#5 (b0_g_8 base g sp fl V a.d0 a.d1 a.d2 a.d3) = true := by
        rw [cbz32_eq _ 2#5 (by decide)]; change (((b0_g_8 base g sp fl V a.d0 a.d1 a.d2 a.d3)[2]'(by decide)).extractLsb' 0 32 == 0#32) = _; rw [hg8_hi 2 (by decide) (Or.inl rfl), hx2]; decide
      have hB0 := block0_taken E good det s₀ base g sp fl V a.d0 a.d1 a.d2 a.d3 hCode hOk0 hCbzLow hcbz
      unfold block0_out atSnap at hB0; rw [hsp1] at hB0
      exact ⟨b0_g_8 base g sp fl V a.d0 a.d1 a.d2 a.d3, none, b0_V_9 base g sp fl V a.d0 a.d1 a.d2 a.d3,
        hg8_19, fun r hr h21 h28 => hg8_hi r hr (Or.inr ⟨Nat.le_of_succ_le h21, h28⟩),
        hV9_out, hV9_aLo, hV9_aHi, hV9_savFP, hV9_sav19, hB0⟩
    | succ m =>
      have hcbz : cbzIsZero 0#1 2#5 (b0_g_8 base g sp fl V a.d0 a.d1 a.d2 a.d3) = false := by
        rw [cbz32_eq _ 2#5 (by decide)]; change (((b0_g_8 base g sp fl V a.d0 a.d1 a.d2 a.d3)[2]'(by decide)).extractLsb' 0 32 == 0#32) = _; rw [hg8_hi 2 (by decide) (Or.inl rfl), hx2]
        have hne : BitVec.ofNat 32 (m + 1) ≠ 0#32 := by
          intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt hn] at this
        simp [hne]
      have hB0 := block0_fall E good det s₀ base g sp fl V a.d0 a.d1 a.d2 a.d3 hCode hOk0 hCbzLow hcbz
      unfold block0_out atSnap at hB0; rw [hsp1] at hB0
      have hB1 := block1 E good det s₀ base (b0_g_8 base g sp fl V a.d0 a.d1 a.d2 a.d3) sp' none
        (b0_V_9 base g sp fl V a.d0 a.d1 a.d2 a.d3) hCode ⟨trivial⟩
      let g11 := b1_g_11 base (b0_g_8 base g sp fl V a.d0 a.d1 a.d2 a.d3) sp' none (b0_V_9 base g sp fl V a.d0 a.d1 a.d2 a.d3)
      have hg11_20 : g11[20]'(by decide) = BitVec.ofNat 64 (m + 1) := by
        unfold g11 b1_g_11
        rw [show (LogicalShift.Orr.operands ⟨0, 0, 2, 0, 31, 20⟩).Rd.toNat = 20 by decide, gpr_set_eq (by decide)]
        rw [orr32_mov_val _ 2 20 (by decide)]; change BitVec.zeroExtend 64 (((b0_g_8 base g sp fl V a.d0 a.d1 a.d2 a.d3)[2]'(by decide)).extractLsb' 0 32) = _; rw [hg8_hi 2 (by decide) (Or.inl rfl), hx2]
        exact zext32_ofNat (m + 1) hn
      have hg11_19 : g11[19]'(by decide) = rPtr := by
        unfold g11 b1_g_11
        rw [show (LogicalShift.Orr.operands ⟨0, 0, 2, 0, 31, 20⟩).Rd.toNat = 20 by decide, gpr_set_ne (by decide) (by decide), hg8_19]
      have hg11_hi : ∀ (r : Nat) (hr : r < 31), 21 ≤ r → r ≤ 28 → g11[r]'hr = g[r]'hr := by
        intro r hr h21 h28
        unfold g11 b1_g_11
        rw [show (LogicalShift.Orr.operands ⟨0, 0, 2, 0, 31, 20⟩).Rd.toNat = 20 by decide, gpr_set_ne hr (ne_ge21_20 h21)]
        exact hg8_hi r hr (Or.inr ⟨Nat.le_of_succ_le h21, h28⟩)
      have hLoop := sqr_loop_iter E good det s₀ base mulBase blOff hCode hMulCode hBl hRetLow hLoopLow sp hStk rPtr g V
        m hn g11 none (b0_V_9 base g sp fl V a.d0 a.d1 a.d2 a.d3) a
        ⟨hg11_19, hg11_20, hV9_out, hV9_aLo, hV9_aHi, hV9_savFP, hV9_sav19⟩
      obtain ⟨g17, fl17, V17, hg17_19, hcal17, hV17_out, hResLo, hResHi, hSavFP', hSav19', hLoopC⟩ := hLoop
      refine ⟨g17, fl17, V17, hg17_19, fun r hr h21 h28 => (hcal17 r hr h21 h28).trans (hg11_hi r hr h21 h28),
        hV17_out, hResLo, hResHi, hSavFP', hSav19', Contract.seq hB0 (Contract.seq hB1 hLoopC)⟩
  obtain ⟨g17, fl17, V17, hg17_19, hcal17, hV17_out, hResLo, hResHi, hSavFP', hSav19', hPre17⟩ := hTo17
  let res := scSqrN a n
  have haddr_19 : baseOf (b4_g_19 base g17 sp' fl17 V17 res.d0 res.d1 (g[29]'(by decide)) (g[30]'(by decide)) res.d2 res.d3 (g[20]'(by decide)) (g[19]'(by decide))) sp' 19#5 + LoadStore.StpOffset.offset ⟨1, 0, 9, 19, 8⟩ = rPtr := by
    rw [baseOf_gpr _ _ 19#5 (by decide), stpOff_0r]; simp only [BitVec.toNat_ofNat, BitVec.add_zero]
    unfold b4_g_19 b4_g_18; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), hg17_19]
  have haddr_21 : baseOf (b4_g_21 base g17 sp' fl17 V17 res.d0 res.d1 (g[29]'(by decide)) (g[30]'(by decide)) res.d2 res.d3 (g[20]'(by decide)) (g[19]'(by decide))) sp' 19#5 + LoadStore.StpOffset.offset ⟨1, 2, 10, 19, 8⟩ = rPtr + 16#64 := by
    rw [baseOf_gpr _ _ 19#5 (by decide), stpOff_16r]; simp only [BitVec.toNat_ofNat]
    unfold b4_g_21 b4_g_19 b4_g_18; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), hg17_19]
  have hV20 : b4_V_20 base g17 sp' fl17 V17 res.d0 res.d1 (g[29]'(by decide)) (g[30]'(by decide)) res.d2 res.d3 (g[20]'(by decide)) (g[19]'(by decide)) =
      patch V17 rPtr 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE res.d0 res.d1).extractLsb' (8 * j) 8) := by
    unfold b4_V_20; rw [haddr_19, storeData64_onGpr _ 8#5 (by decide), storeData64_onGpr _ 9#5 (by decide)]
    simp only [BitVec.toNat_ofNat]; unfold b4_g_19
    rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]
    unfold b4_g_18; rw [gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide), gpr_set_eq (by decide)]
  have hV22 : b4_V_22 base g17 sp' fl17 V17 res.d0 res.d1 (g[29]'(by decide)) (g[30]'(by decide)) res.d2 res.d3 (g[20]'(by decide)) (g[19]'(by decide)) =
      patchLimbs4 V17 rPtr res := by
    unfold b4_V_22 patchLimbs4; rw [hV20, haddr_21, storeData64_onGpr _ 8#5 (by decide), storeData64_onGpr _ 10#5 (by decide)]
    simp only [BitVec.toNat_ofNat]; unfold b4_g_21; rw [gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide), gpr_set_eq (by decide)]
  have hDisjR0_s48 : Disjoint64 rPtr 16 (sp + (-48#64)) 16 := by
    rw [← hs64]; apply disj_symm_16; have := sp_disj_buf sp rPtr hStk.hSpLo hDisjR 64 0 (by decide) (by decide)
    simpa only [BitVec.add_zero] using this
  have hDisjR0_s16 : Disjoint64 rPtr 16 (sp + (-16#64)) 16 := by
    rw [← hs96]; apply disj_symm_16; have := sp_disj_buf sp rPtr hStk.hSpLo hDisjR 96 0 (by decide) (by decide)
    simpa only [BitVec.add_zero] using this
  have hDisjR1_s16 : Disjoint64 (rPtr + 16#64) 16 (sp + (-16#64)) 16 := by
    rw [← hs96]; apply disj_symm_16; exact sp_disj_buf sp rPtr hStk.hSpLo hDisjR 96 16 (by decide) (by decide)
  have hOk4 : Block4Ok E s₀ base g17 sp' fl17 V17 res.d0 res.d1 (g[29]'(by decide)) (g[30]'(by decide)) res.d2 res.d3 (g[20]'(by decide)) (g[19]'(by decide)) := {
    hRead_17 := by simp only [baseOf, show (31#5 : BitVec 5).toNat = 31 by decide, ↓reduceIte]; rw [ldpOff_0s, BitVec.add_zero]; exact hResLo
    hSp_17 := fun _ => hSp'Al
    hRead_18 := by simp only [baseOf, show (31#5 : BitVec 5).toNat = 31 by decide, ↓reduceIte]; rw [ldpOff_32s, sp_sub_add sp (-64#64) 32#64 (-32#64) (by decide)]; exact hSavFP'
    hSp_18 := fun _ => hSp'Al
    hWr_19 := by rw [haddr_19]; exact hWrRLo
    hAl_19 := by rw [haddr_19]; exact hAlRLo
    hRead_20 := by
      simp only [baseOf, show (31#5 : BitVec 5).toNat = 31 by decide, ↓reduceIte]; rw [ldpOff_16s, sp_sub_add sp (-64#64) 16#64 (-48#64) (by decide), hV20]
      exact readOK_patch_disjoint hResHi hDisjR0_s48
    hSp_20 := fun _ => hSp'Al
    hWr_21 := by rw [haddr_21]; exact hWrRHi
    hAl_21 := by rw [haddr_21]; exact hAlRHi
    hRead_22 := by
      simp only [baseOf, show (31#5 : BitVec 5).toNat = 31 by decide, ↓reduceIte]; rw [ldpOff_48s, sp_sub_add sp (-64#64) 48#64 (-16#64) (by decide), hV22]
      unfold patchLimbs4
      exact readOK_patch_disjoint (readOK_patch_disjoint hSav19' hDisjR0_s16) hDisjR1_s16
    hSp_22 := fun _ => hSp'Al
  }
  have hB4 := block4 E good det s₀ base g17 sp' fl17 V17 res.d0 res.d1 (g[29]'(by decide)) (g[30]'(by decide)) res.d2 res.d3 (g[20]'(by decide)) (g[19]'(by decide)) hCode hOk4
  unfold block4_out atSnap at hB4
  have hsp24 : b4_sp_24 base g17 sp' fl17 V17 res.d0 res.d1 (g[29]'(by decide)) (g[30]'(by decide)) res.d2 res.d3 (g[20]'(by decide)) (g[19]'(by decide)) = sp := by
    unfold b4_sp_24; rw [addImm_add64, sp_sub_add sp (-64#64) 64#64 0#64 (by decide), BitVec.add_zero]
  rw [hsp24, hV22] at hB4
  refine ⟨b4_g_23 base g17 sp' fl17 V17 res.d0 res.d1 (g[29]'(by decide)) (g[30]'(by decide)) res.d2 res.d3 (g[20]'(by decide)) (g[19]'(by decide)), fl17, V17, ?_, hV17_out, Contract.seq hPre17 hB4⟩
  intro r hr h19
  by_cases h19eq : r = 19
  · subst h19eq; unfold b4_g_23; rw [gpr_set_eq (by decide)]
  · by_cases h20eq : r = 20
    · subst h20eq; unfold b4_g_23; rw [gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)]
    · by_cases h29eq : r = 29
      · subst h29eq; unfold b4_g_23 b4_g_21 b4_g_19
        rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide),
            gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide),
            gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)]
      · by_cases h30eq : r = 30
        · subst h30eq; unfold b4_g_23 b4_g_21 b4_g_19
          rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide),
              gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide),
              gpr_set_eq (by decide)]
        · unfold b4_g_23 b4_g_21 b4_g_19 b4_g_18
          rw [gpr_set_ne hr (ne_epilogue h19 h19eq h20eq h29eq h30eq (by decide)),
              gpr_set_ne hr (ne_epilogue h19 h19eq h20eq h29eq h30eq (by decide)),
              gpr_set_ne hr (ne_epilogue h19 h19eq h20eq h29eq h30eq (by decide)),
              gpr_set_ne hr (ne_epilogue h19 h19eq h20eq h29eq h30eq (by decide)),
              gpr_set_ne hr (ne_epilogue h19 h19eq h20eq h29eq h30eq (by decide)),
              gpr_set_ne hr (ne_epilogue h19 h19eq h20eq h29eq h30eq (by decide)),
              gpr_set_ne hr (ne_epilogue h19 h19eq h20eq h29eq h30eq (by decide)),
              gpr_set_ne hr (ne_epilogue h19 h19eq h20eq h29eq h30eq (by decide))]
          have h21_28 := range_21_28 hr h19 h19eq h20eq h29eq h30eq
          exact hcal17 r hr h21_28.1 h21_28.2

/-- Full `ct_sc_sqr_n` contract through `RET` (jumping to `retPC = g[30]`), ready for
direct composition via `callSnap` in `ct_sc_inv`. -/
theorem ct_sc_sqr_n_ret_contract (E : Env) (good : E.Safe) (det : CodeDet E.code) (s₀ : State)
    (base mulBase : BitVec 64) (blOff : BitVec 26)
    (hCode : Gen.CtScSqrNBlocks.CodeAt E base)
    (hRetInst : E.code (pcAt base 24) (words 24))
    (hMulCode : Gen.CtScMulBlocks.CodeAt E mulBase)
    (hBl : BlSiteOK E (pcAt base 14) (Gen.CtScMulBlocks.pcAt mulBase 0) blOff)
    (hRetLow : (pcAt base 15).toNat < 2 ^ 55)
    (hCbzLow : (Table.destination (pcAt base 9) (⟨0, 8, 2⟩ : Branch.CBZ.Fields).imm19).toNat < 2 ^ 55)
    (hLoopLow : (Table.destination (pcAt base 16) (⟨524283, 1⟩ : Branch.BCond.Fields).imm19).toNat < 2 ^ 55)
    (g : Vector (BitVec 64) 31) (sp : BitVec 64) (fl : Option (BitVec 4)) (V : Bytes)
    (rPtr aPtr retPC : BitVec 64) (retW : BitVec 32) (n : Nat) (hn : n < 2 ^ 32) (a : Limbs4)
    (hRetCode : E.code retPC retW) (hRetPCLow : retPC.toNat < 2 ^ 55)
    (hx0 : g[0]'(by decide) = rPtr) (hx1 : g[1]'(by decide) = aPtr)
    (hx2 : (g[2]'(by decide)).extractLsb' 0 32 = BitVec.ofNat 32 n)
    (hx30 : g[30]'(by decide) = retPC)
    (hStk : SqrNStackOK E s₀ sp)
    (hDisjA : Disjoint64 (sp + (-112#64)) 112 aPtr 32)
    (hDisjR : Disjoint64 (sp + (-112#64)) 112 rPtr 32)
    (hReadALo : ReadOK s₀ V aPtr 16 (pair16 a.d0 a.d1))
    (hReadAHi : ReadOK s₀ V (aPtr + 16#64) 16 (pair16 a.d2 a.d3))
    (hWrRLo : WriteNormalOK E s₀ rPtr 16) (hAlRLo : Mem.Store.isAligned rPtr 8 = true)
    (hWrRHi : WriteNormalOK E s₀ (rPtr + 16#64) 16) (hAlRHi : Mem.Store.isAligned (rPtr + 16#64) 8 = true) :
    ∃ g' V_stk,
      (∀ (r : Nat) (hr : r < 31), 19 ≤ r → g'[r]'hr = g[r]'hr) ∧
      (∀ q, Disjoint64 (sp + (-112#64)) 112 q 1 → V_stk q = V q) ∧
      Contract E (pcAt base 0) retPC
        (atState s₀ g sp fl V)
        (atState s₀ g' sp none (patchLimbs4 V_stk rPtr (scSqrN a n))) := by
  obtain ⟨g', fl', V_stk, hcal, hVstk, hbody⟩ := ct_sc_sqr_n_contract E good det s₀ base mulBase blOff
    hCode hMulCode hBl hRetLow hCbzLow hLoopLow g sp fl V rPtr aPtr n hn a
    hx0 hx1 hx2 hStk hDisjA hDisjR hReadALo hReadAHi hWrRLo hAlRLo hWrRHi hAlRHi
  refine ⟨g', V_stk, hcal, hVstk, retSnap good det hbody ⟨hRetInst, ⟨_, hRetCode⟩, hRetPCLow⟩
    ((hcal 30 (by decide) (by decide)).trans hx30)⟩

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScSqrN
end
