/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignInnerBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Restore
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.NextFront

/-! Allocate the signing frame and set up the secret-key decoder. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
open CertiFFI.Card Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaSignInnerBlocks
open IsaWitness.Forms.Impl.Forms
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Std.UserView
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes)

theorem allocated : b0_sp_1 base g sp fl V = sp - 288#64 := by
  unfold b0_sp_1
  rw [IsaWitness.Release.Export.KitL1.addSubImmU_val64 _ _ _ rfl]
  rfl

attribute [local simp] b0_g_3 b0_g_4 b0_g_6 b0_g_7 b0_g_10 b0_g_12 b0_g_13
  LogicalShift.Orr.operands block0_out allocated

theorem arguments :
    let t := block0_out base g sp fl V
    t.sp = sp - 288#64 ∧ t.g[19] = g[0] ∧ t.g[20] = g[2] ∧ t.g[21] = g[1] ∧
      low t.g[22] = low g[4] ∧ t.g[23] = g[3] ∧ t.g[0] = (sp - 288#64) + 104#64 ∧
      t.g[1] = g[1] ∧ t.g[29] = (sp - 288#64) + 208#64 := by
  simp (disch := decide) [moveX,read64,mov,read,IsaWitness.Release.Export.KitL1.addSubImmU_val64]
  exact ⟨rfl,rfl⟩

theorem savedReg (i : Fin 31) (lo : 26 ≤ i.val) (hi : i.val < 28) :
    (block0_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

theorem stores :
    let p := sp - 288#64
    let a := SHA.Frame.push V p 272 (IsaWitness.Release.Export.SvebM1b.pair16 g[20] g[19])
    let b := SHA.Frame.push a p 208 (IsaWitness.Release.Export.SvebM1b.pair16 g[29] g[30])
    let d := SHA.Frame.push b p 224 (IsaWitness.Release.Export.SvebM1b.pair16 g[28] g[25])
    let e := SHA.Frame.push d p 240 (IsaWitness.Release.Export.SvebM1b.pair16 g[24] g[23])
    (block0_out base g sp fl V).V = SHA.Frame.push e p 256 (IsaWitness.Release.Export.SvebM1b.pair16 g[22] g[21]) := by
  have store (u : Vector (BitVec 64) 31) (a : BitVec 5) (ha : a.toNat < 31) :
      IsaWitness.Forms.Impl.LdstKit.storeData 64 a (IsaWitness.Release.Export.KitL1.onGpr u) = u[a.toNat] := by
    change IsaWitness.Release.Export.KitL1.rd64G a u = _
    exact read64 u a ha
  simp (disch := decide) [b0_V_11,b0_V_9,b0_V_8,b0_V_5,b0_V_2,baseOf,store]
  <;> rfl

theorem frame (q : BitVec 64) (away : 80 ≤ (q - (sp - 288#64 + 208#64)).toNat) :
    (block0_out base g sp fl V).V q = V q := by
  rw [stores]
  unfold SHA.Frame.push Walk.patch
  repeat rw [ite_eq_right (by
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at away ⊢
    omega)]

structure Slots (E : Env) (s₀ : State) (p : BitVec 64) : Prop where
  stack : stackOK p 31#5
  pair : ∀ i : Nat, i = 208 ∨ i = 224 ∨ i = 240 ∨ i = 256 ∨ i = 272 →
    WriteNormalOK E s₀ (p + BitVec.ofNat 64 i) 16 ∧
    Mem.Store.isAligned (p + BitVec.ofNat 64 i) 8 = true
  normal : SHA.Compression.Normal s₀ p 288
  bound : p.toNat + 288 ≤ 2 ^ 55

theorem access {E : Env} {s₀ : State} (slots : Slots E s₀ (sp - 288#64)) :
    Block0Ok E s₀ base g sp fl V := by
  constructor <;> simp [baseOf]
  · exact (slots.pair 272 (by decide)).1
  · exact (slots.pair 272 (by decide)).2
  · exact slots.stack
  · exact (slots.pair 208 (by decide)).1
  · exact (slots.pair 208 (by decide)).2
  · exact slots.stack
  · exact (slots.pair 224 (by decide)).1
  · exact (slots.pair 224 (by decide)).2
  · exact slots.stack
  · exact (slots.pair 240 (by decide)).1
  · exact (slots.pair 240 (by decide)).2
  · exact slots.stack
  · exact (slots.pair 256 (by decide)).1
  · exact (slots.pair 256 (by decide)).2
  · exact slots.stack

theorem saved {E : Env} {s₀ : State} (slots : Slots E s₀ (sp - 288#64)) :
    Saved s₀ (block0_out base g sp fl V).V (sp - 288#64) g := by
  rw [stores]
  have bound := slots.bound
  constructor <;> constructor
  all_goals
    first
    | intro j hj
      unfold SHA.Frame.push Walk.patch
      repeat rw [ite_eq_right (by
        simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
        omega)]
      rw [show ∀ k : BitVec 64, (k + BitVec.ofNat 64 j - k).toNat = j from by
        intro k; simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]; omega]
      rw [ite_eq_left hj]
    | intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact slots.normal _ (by omega)
    | rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
end
