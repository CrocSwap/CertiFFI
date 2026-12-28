/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtHmacSha256Blocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Frame
public import CertiFFI.Card.Walk.ByteResult

/-! HMAC entry register layout and frame stores. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.Front
open CertiFFI.Card Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtHmacSha256Blocks
open IsaWitness.Forms.Impl.Forms
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes)

theorem allocated :
    b0_sp_1 base g sp fl V = sp - 304#64 := by
  unfold b0_sp_1
  rw [IsaWitness.Release.Export.KitL1.addSubImmU_val64 _ _ _ rfl]
  rfl

private theorem moveX (u : Vector (BitVec 64) 31) (dst x : BitVec 5) :
    (LogicalShift.result .LogicalOp_ORR false ⟨1#1,dst,31#5,x,0#2,0#6⟩ (IsaWitness.Release.Export.KitL1.onGpr u)).1 =
      IsaWitness.Release.Export.KitL1.rd64G x u := by
  change 0#64 ||| (IsaWitness.Release.Export.KitL1.rd64G x u <<< (0 : Nat)) = _
  rw [BitVec.shiftLeft_zero, BitVec.zero_or]

attribute [local simp] b0_g_13 b0_g_11 b0_g_10 b0_g_9 b0_g_8 b0_g_7 b0_g_6 b0_g_4 b0_g_3
  LogicalShift.Orr.operands block0_out allocated

theorem arguments :
    let t := block0_out base g sp fl V
    t.sp = sp - 304#64 ∧ t.g[11] = g[1] ∧ t.g[19] = g[0] ∧ t.g[20] = g[1] ∧
      low t.g[21] = low g[3] ∧ t.g[22] = g[2] := by
  simp (disch := decide) [moveX, read64, mov, read]

theorem setup :
    let t := block0_out base g sp fl V
    t.g[8] = t.sp + 72#64 ∧ t.g[9] = 32#64 ∧ t.g[10] = 54#64 ∧ t.g[29] = t.sp + 208#64 := by
  have count (r : Vector (BitVec 64) 31) :
      IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0,0,32,9⟩ r = 32#64 := by
    change IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0,0,32,9⟩ (Vector.replicate 31 0) = _
    decide +kernel
  have ipad (r : Vector (BitVec 64) 31) :
      IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0,0,54,10⟩ r = 54#64 := by
    change IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0,0,54,10⟩ (Vector.replicate 31 0) = _
    decide +kernel
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64]
  exact ⟨rfl, count _, ipad _, rfl⟩

theorem stores :
    let p := sp - 304#64
    let v := Frame.push V p 272 (IsaWitness.Release.Export.SvebM1b.pair16 g[22] g[21])
    let w := Frame.push v p 288 (IsaWitness.Release.Export.SvebM1b.pair16 g[20] g[19])
    let x := Frame.push w p 208 (IsaWitness.Release.Export.SvebM1b.pair16 g[29] g[30])
    let y := Frame.push x p 224 (IsaWitness.Release.Export.SvebM1b.pair16 g[28] g[27])
    let z := Frame.push y p 240 (IsaWitness.Release.Export.SvebM1b.pair16 g[26] g[25])
    (block0_out base g sp fl V).V = Frame.push z p 256 (IsaWitness.Release.Export.SvebM1b.pair16 g[24] g[23]) := by
  have store (u : Vector (BitVec 64) 31) (a : BitVec 5) (ha : a.toNat < 31) :
      IsaWitness.Forms.Impl.LdstKit.storeData 64 a (IsaWitness.Release.Export.KitL1.onGpr u) = u[a.toNat] := by
    change IsaWitness.Release.Export.KitL1.rd64G a u = _
    exact read64 u a ha
  simp (disch := decide) [b0_V_16, b0_V_15, b0_V_14, b0_V_12, b0_V_5, b0_V_2,
    baseOf, store]
  <;> rfl

theorem frame (q : BitVec 64) (outside : 96 ≤ (q - (sp - 304#64 + 208#64)).toNat) :
    (block0_out base g sp fl V).V q = V q := by
  rw [stores]
  unfold Frame.push Walk.patch
  repeat rw [ite_eq_right (by
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at outside ⊢
    omega)]

structure Slots (E : Env) (s₀ : State) (p : BitVec 64) : Prop where
  stack : stackOK p 31#5
  write : ∀ i, i < 6 → WriteOK E s₀ (p + BitVec.ofNat 64 (208 + 16 * i)) 16
  align : ∀ i, i < 6 → Mem.Store.isAligned (p + BitVec.ofNat 64 (208 + 16 * i)) 8 = true
  normal : ∀ j, 208 ≤ j → j < 304 → IsaWitness.Release.Export.ReadReadyView.NormalLeaf
    (seeReset s₀) (p + BitVec.ofNat 64 j)
  bound : p.toNat + 304 ≤ 2 ^ 55

structure Saved (s₀ : State) (v : Walk.Bytes) (p : BitVec 64)
    (r : Vector (BitVec 64) 31) : Prop where
  pair29 : ReadOK s₀ v (p + 208#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 r[29] r[30])
  pair28 : ReadOK s₀ v (p + 224#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 r[28] r[27])
  pair26 : ReadOK s₀ v (p + 240#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 r[26] r[25])
  pair24 : ReadOK s₀ v (p + 256#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 r[24] r[23])
  pair22 : ReadOK s₀ v (p + 272#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 r[22] r[21])
  pair20 : ReadOK s₀ v (p + 288#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 r[20] r[19])

variable {E : Env} {s₀ : State}

theorem access (h : Slots E s₀ (sp - 304#64)) :
    Block0Ok E s₀ base g sp fl V := by
  have write (i : Nat) (hi : i < 6) :
      WriteNormalOK E s₀ (sp - 304#64 + BitVec.ofNat 64 (208 + 16 * i)) 16 := by
    refine ⟨h.write i hi, ?_⟩
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.normal _ (by omega) (by omega)
  constructor <;> simp [baseOf]
  · exact write 4 (by decide)
  · exact h.align 4 (by decide)
  · exact h.stack
  · exact write 5 (by decide)
  · exact h.align 5 (by decide)
  · exact h.stack
  · exact write 0 (by decide)
  · exact h.align 0 (by decide)
  · exact h.stack
  · exact write 1 (by decide)
  · exact h.align 1 (by decide)
  · exact h.stack
  · exact write 2 (by decide)
  · exact h.align 2 (by decide)
  · exact h.stack
  · exact write 3 (by decide)
  · exact h.align 3 (by decide)
  · exact h.stack

theorem saved (h : Slots E s₀ (sp - 304#64)) :
    Saved s₀ (block0_out base g sp fl V).V (sp - 304#64) g := by
  rw [stores]
  generalize sp - 304#64 = p at h ⊢
  have ready (i : Nat) (lo : 208 ≤ i) (hi : i ≤ 288) (v : Walk.Bytes) (d : BitVec 128)
      (rd : ∀ j, j < 16 → v (p + BitVec.ofNat 64 i + BitVec.ofNat 64 j) =
        some (d.extractLsb' (8 * j) 8)) :
      ReadOK s₀ v (p + BitVec.ofNat 64 i) 16 d := by
    refine ⟨rd, ?_, ?_⟩
    · intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h.normal _ (by omega) (by omega)
    · have := h.bound
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  refine ⟨ready 208 (by decide) (by decide) _ _ ?_,
    ready 224 (by decide) (by decide) _ _ ?_,
    ready 240 (by decide) (by decide) _ _ ?_,
    ready 256 (by decide) (by decide) _ _ ?_,
    ready 272 (by decide) (by decide) _ _ ?_,
    ready 288 (by decide) (by decide) _ _ ?_⟩
  all_goals
    intro j hj
    unfold Frame.push Walk.patch
    repeat rw [ite_eq_right (by
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega)]
    have off (x : BitVec 64) : (x + BitVec.ofNat 64 j - x).toNat = j := by
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rw [off, ite_eq_left hj]

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.Front
end
