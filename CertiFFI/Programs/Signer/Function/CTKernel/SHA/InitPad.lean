/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtHmacSha256Blocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Frame
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Copy

/-! Inner HMAC pad fill and initial SHA state before the first compression call. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.InitPad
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

section
attribute [local simp] block2_out b2_g_22 b2_g_23 b2_g_24 b2_g_25 b2_g_26 b2_g_27
  b2_g_29 b2_g_31 b2_g_32 b2_g_33 b2_g_34 b2_g_35 b2_g_37 b2_g_38 b2_g_39 b2_g_40
  b2_g_41 b2_g_42 b2_g_43 b2_g_44

theorem sp_eq : (block2_out base g sp fl V).sp = sp := rfl

theorem args :
    let t := block2_out base g sp fl V
    t.g[0] = sp + 8#64 ∧ t.g[1] = sp + 72#64 := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64]
  <;> exact ⟨rfl, rfl⟩

theorem untouched (i : Fin 31) (lo : 10 ≤ i.val) :
    (block2_out base g sp fl V).g[i.val] = g[i.val] := by
  simp (disch := omega)

private theorem movz (a : BitVec 2) (b : BitVec 16) (x : BitVec 64) :
    MoveWide.moveResult .MoveWideOp_Z a b x = MoveWide.moveResult .MoveWideOp_Z a b 0#64 := by
  rfl

theorem fill :
    (b2_g_27 base g sp fl V)[8] = 0x3636363636363636#64 := by
  have zr (r : Vector (BitVec 64) 31) : IsaWitness.Release.Export.KitL1.rd64G 31#5 r = 0#64 := rfl
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.logicalImmG, IsaWitness.Release.Export.KitL1.logicalOperandG, LogicalImm.width, read64, zr]
  <;> decide +kernel

theorem first :
    (b2_g_35 base g sp fl V)[8] = 0xbb67ae856a09e667#64 ∧
    (b2_g_35 base g sp fl V)[9] = 0xa54ff53a3c6ef372#64 := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.moveWideG, read64, movz]
  <;> decide +kernel

theorem last :
    (b2_g_44 base g sp fl V)[8] = 0x9b05688c510e527f#64 ∧
    (b2_g_44 base g sp fl V)[9] = 0x5be0cd191f83d9ab#64 := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.moveWideG, read64, movz]
  <;> decide +kernel

end

def fillPair := IsaWitness.Release.Export.SvebM1b.pair16 0x3636363636363636#64 0x3636363636363636#64
def ivLo := IsaWitness.Release.Export.SvebM1b.pair16 0xbb67ae856a09e667#64 0xa54ff53a3c6ef372#64
def ivHi := IsaWitness.Release.Export.SvebM1b.pair16 0x9b05688c510e527f#64 0x5be0cd191f83d9ab#64

theorem stores :
    let x := Frame.push V sp 104 fillPair
    let y := Frame.push x sp 120 fillPair
    let z := Frame.push y sp 8 ivLo
    (block2_out base g sp fl V).V = Frame.push z sp 24 ivHi := by
  have store (u : Vector (BitVec 64) 31) (a : BitVec 5) (ha : a.toNat < 31) :
      IsaWitness.Forms.Impl.LdstKit.storeData 64 a (IsaWitness.Release.Export.KitL1.onGpr u) = u[a.toNat] := by
    change IsaWitness.Release.Export.KitL1.rd64G a u = _
    exact read64 u a ha
  have fill' : (b2_g_29 base g sp fl V)[8] = 0x3636363636363636#64 := by
    simp [b2_g_29, fill]
  simp (disch := decide) [block2_out, b2_V_45, b2_V_36, b2_V_30, b2_V_28, baseOf, store,
    fill', fill, (first base g sp fl V).1, (first base g sp fl V).2,
    (last base g sp fl V).1, (last base g sp fl V).2]
  <;> rfl

theorem frame (q : BitVec 64) (state : 32 ≤ (q - (sp + 8#64)).toNat)
    (pad : 32 ≤ (q - (sp + 104#64)).toNat) :
    (block2_out base g sp fl V).V q = V q := by
  rw [stores]
  unfold Frame.push Walk.patch
  repeat rw [ite_eq_right (by
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at state pad ⊢
    omega)]

open CertiFFI.Programs.Signer.Function.Card.EcdsaSign KernelLayout

private theorem ivBytes : ∀ i : Fin 32,
    (if i.val < 16 then ivLo.extractLsb' (8 * i.val) 8
      else ivHi.extractLsb' (8 * (i.val - 16)) 8) =
      (byte (Sha.nativeState Sha.initial) i).toBitVec := by
  decide +kernel

private theorem padBytes : ∀ i : Fin 16, fillPair.extractLsb' (8 * i.val) 8 = 0x36#8 := by
  decide +kernel

theorem initial :
    Buffer (block2_out base g sp fl V).V (sp + 8#64) (Sha.nativeState Sha.initial) := by
  rw [stores]
  intro i
  rw [← ivBytes]
  unfold Frame.push Walk.patch
  by_cases h : i.val < 16
  · rw [ite_eq_right (by
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega)]
    rw [show (sp + 8#64 + BitVec.ofNat 64 i.val - (sp + 8#64)).toNat = i.val by
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega, ite_eq_left h, ite_eq_left h]
  · rw [show (sp + 8#64 + BitVec.ofNat 64 i.val - (sp + 24#64)).toNat = i.val - 16 by
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega, ite_eq_left (by omega), ite_eq_right h]

theorem pad {key : Bytes 32} {src : BitVec 64} (h : Copy.Progress V src (sp + 72#64) key 0x36 32) :
    Buffer (block2_out base g sp fl V).V (sp + 72#64) (keyBlock key 0x36) := by
  rw [keyBlock_eq]
  intro i
  by_cases lo : i.val < 32
  · let j : Fin 32 := ⟨i.val,lo⟩
    rw [show i = (⟨j.val,by omega⟩ : Fin 64) from rfl, Sha.pad_key]
    refine (frame base g sp fl V _ ?_ ?_).trans (h.written j lo)
    all_goals
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
  · let j : Fin 32 := ⟨i.val - 32,by omega⟩
    rw [show i = (⟨32+j.val,by omega⟩ : Fin 64) from Fin.ext (by simp [j]; omega),
      Sha.pad_fill, stores]
    unfold Frame.push Walk.patch
    repeat rw [ite_eq_right (by
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega)]
    by_cases early : j.val < 16
    · rw [ite_eq_right (by
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega)]
      rw [show (sp + 72#64 + BitVec.ofNat 64 (32+j.val) - (sp + 104#64)).toNat = j.val by
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega, ite_eq_left early]
      exact congrArg some (padBytes ⟨j.val,early⟩)
    · have lt : j.val - 16 < 16 := by omega
      rw [show (sp + 72#64 + BitVec.ofNat 64 (32+j.val) - (sp + 120#64)).toNat = j.val - 16 by
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega, ite_eq_left lt]
      exact congrArg some (padBytes ⟨j.val - 16,lt⟩)

theorem access {E : Env} {s₀ : State} (stack : stackOK sp 31#5)
    (write : ∀ i : Nat, i = 8 ∨ i = 24 ∨ i = 104 ∨ i = 120 →
      WriteNormalOK E s₀ (sp + BitVec.ofNat 64 i) 16 ∧
      Mem.Store.isAligned (sp + BitVec.ofNat 64 i) 8 = true) :
    Block2Ok E s₀ base g sp fl V := by
  constructor <;> try simp [baseOf]
  · exact (write 104 (by decide)).1
  · exact (write 104 (by decide)).2
  · exact stack
  · exact (write 120 (by decide)).1
  · exact (write 120 (by decide)).2
  · exact stack
  · exact (write 8 (by decide)).1
  · exact (write 8 (by decide)).2
  · exact stack
  · exact (write 24 (by decide)).1
  · exact (write 24 (by decide)).2
  · exact stack

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.InitPad
end
