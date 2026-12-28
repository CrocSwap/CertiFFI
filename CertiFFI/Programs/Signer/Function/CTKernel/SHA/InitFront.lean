/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtRfc6979InitBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.NextFront

/-! Initialization saves seven registers above the 129-byte seed. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init.Front
open CertiFFI.Card Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtRfc6979InitBlocks
open IsaWitness.Forms.Impl.Forms
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Std.UserView
open Next (single moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes)

theorem allocated : b0_sp_1 base g sp fl V = sp - 240#64 := by
  unfold b0_sp_1
  rw [IsaWitness.Release.Export.KitL1.addSubImmU_val64 _ _ _ rfl]
  rfl

attribute [local simp] b0_g_3 b0_g_4 b0_g_6 b0_g_7 b0_g_9 b0_g_10 b0_g_12
  LogicalShift.Orr.operands block0_out allocated

theorem arguments :
    let t := block0_out base g sp fl V
    t.sp = sp - 240#64 ∧ t.g[19] = g[0] ∧ low t.g[20] = low g[4] ∧ t.g[21] = g[3] ∧
      t.g[22] = g[1] ∧ t.g[0] = (sp - 240#64) + 8#64 ∧ t.g[1] = g[2] := by
  simp (disch := decide) [moveX,read64,mov,read,IsaWitness.Release.Export.KitL1.addSubImmU_val64]
  <;> rfl

theorem savedReg (i : Fin 31) (lo : 24 ≤ i.val) (hi : i.val < 29) :
    (block0_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

theorem stores :
    let p := sp - 240#64
    let a := Frame.push V p 208 (IsaWitness.Release.Export.SvebM1b.pair16 g[22] g[21])
    let b := Frame.push a p 224 (IsaWitness.Release.Export.SvebM1b.pair16 g[20] g[19])
    let d := Frame.push b p 176 (IsaWitness.Release.Export.SvebM1b.pair16 g[29] g[30])
    (block0_out base g sp fl V).V = single d (p + 192#64) g[23] := by
  have store (u : Vector (BitVec 64) 31) (a : BitVec 5) (ha : a.toNat < 31) :
      IsaWitness.Forms.Impl.LdstKit.storeData 64 a (IsaWitness.Release.Export.KitL1.onGpr u) = u[a.toNat] := by
    change IsaWitness.Release.Export.KitL1.rd64G a u = _
    exact read64 u a ha
  have one : b0_V_11 base g sp fl V =
      single (b0_V_8 base g sp fl V) (b0_sp_1 base g sp fl V + 192#64)
        (b0_g_10 base g sp fl V)[23] := rfl
  simp (disch := decide) [one,b0_V_8,b0_V_5,b0_V_2,baseOf,store]
  <;> rfl

theorem frame (q : BitVec 64) (away : 64 ≤ (q - (sp - 240#64 + 176#64)).toNat) :
    (block0_out base g sp fl V).V q = V q := by
  rw [stores]
  unfold single Frame.push Walk.patch
  repeat rw [ite_eq_right (by
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at away ⊢
    omega)]

structure Slots (E : Env) (s₀ : State) (p : BitVec 64) : Prop where
  stack : stackOK p 31#5
  pair : ∀ i : Nat, i = 176 ∨ i = 208 ∨ i = 224 →
    WriteNormalOK E s₀ (p + BitVec.ofNat 64 i) 16 ∧
    Mem.Store.isAligned (p + BitVec.ofNat 64 i) 8 = true
  single : WriteOK E s₀ (p + 192#64) 8
  align : Mem.Store.isAligned (p + 192#64) 8 = true
  normal : Compression.Normal s₀ p 240
  bound : p.toNat + 240 ≤ 2 ^ 55

theorem access {E : Env} {s₀ : State} (slots : Slots E s₀ (sp - 240#64)) :
    Block0Ok E s₀ base g sp fl V := by
  constructor <;> simp [baseOf]
  · exact (slots.pair 208 (by decide)).1
  · exact (slots.pair 208 (by decide)).2
  · exact slots.stack
  · exact (slots.pair 224 (by decide)).1
  · exact (slots.pair 224 (by decide)).2
  · exact slots.stack
  · exact (slots.pair 176 (by decide)).1
  · exact (slots.pair 176 (by decide)).2
  · exact slots.stack
  · exact slots.single
  · exact slots.align
  · exact slots.stack

structure Saved (s₀ : State) (v : Walk.Bytes) (p : BitVec 64)
    (r : Vector (BitVec 64) 31) : Prop where
  pair29 : ReadOK s₀ v (p + 176#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 r[29] r[30])
  reg23 : ReadOK s₀ v (p + 192#64) 8 r[23]
  pair22 : ReadOK s₀ v (p + 208#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 r[22] r[21])
  pair20 : ReadOK s₀ v (p + 224#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 r[20] r[19])

theorem saved {E : Env} {s₀ : State} (slots : Slots E s₀ (sp - 240#64)) :
    Saved s₀ (block0_out base g sp fl V).V (sp - 240#64) g := by
  rw [stores]
  have bound := slots.bound
  constructor <;> constructor
  all_goals
    first
    | intro j hj
      unfold single Frame.push Walk.patch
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

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init.Front
end
