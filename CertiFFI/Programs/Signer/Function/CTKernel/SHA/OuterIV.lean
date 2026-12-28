/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.LengthStore
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtHmacSha256Blocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Frame
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Copy

/-! Outer HMAC pad fill and reconstruction of the initial SHA state. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.OuterIV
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
attribute [local simp] block19_out b19_g_146 b19_g_147 b19_g_148 b19_g_149 b19_g_153 b19_g_154

theorem sp_eq : (block19_out base g sp fl V).sp = sp := rfl

theorem args :
    let t := block19_out base g sp fl V
    t.g[0] = sp + 8#64 ∧ t.g[1] = sp + 72#64 := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64]
  <;> exact ⟨rfl, rfl⟩

theorem untouched (i : Fin 31) (lo : 10 ≤ i.val) :
    (block19_out base g sp fl V).g[i] = g[i] := by
  simp (disch := omega)

private theorem movz (a : BitVec 2) (b : BitVec 16) (x : BitVec 32) :
    MoveWide.moveResult .MoveWideOp_Z a b x = MoveWide.moveResult .MoveWideOp_Z a b 0#32 := by
  rfl

theorem fill :
    (b19_g_149 base g sp fl V)[8] = 0x5c5c5c5c5c5c5c5c#64 := by
  have zr (r : Vector (BitVec 64) 31) : IsaWitness.Release.Export.KitL1.rd64G 31#5 r = 0#64 := rfl
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.logicalImmG, IsaWitness.Release.Export.KitL1.logicalOperandG, LogicalImm.width, read64, zr]
  <;> decide +kernel

theorem missing :
    low (b19_g_154 base g sp fl V)[8] = 0xbb67ae85#32 := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.moveWideG,read,movz]
  <;> decide +kernel

end

def fillPair := IsaWitness.Release.Export.SvebM1b.pair16 0x5c5c5c5c5c5c5c5c#64 0x5c5c5c5c5c5c5c5c#64

def push8 (v : Walk.Bytes) (p : BitVec 64) (i : Nat) (w : BitVec 64) :=
  Walk.patch v (p + BitVec.ofNat 64 i) 8 (fun j => w.extractLsb' (8 * j) 8)

variable (c : LengthStore.Constants g)
include c

theorem stores :
    let a := push8 V sp 16 0xa54ff53a3c6ef372#64
    let x := Frame.push a sp 104 fillPair
    let y := Frame.push x sp 120 fillPair
    let b := push8 y sp 24 0x9b05688c510e527f#64
    let z := push8 b sp 8 0xbb67ae856a09e667#64
    (block19_out base g sp fl V).V = push8 z sp 32 0x5be0cd191f83d9ab#64 := by
  have store (u : Vector (BitVec 64) 31) (a : BitVec 5) (ha : a.toNat < 31) :
      IsaWitness.Forms.Impl.LdstKit.storeData 64 a (IsaWitness.Release.Export.KitL1.onGpr u) = u[a.toNat] := by
    change IsaWitness.Release.Export.KitL1.rd64G a u = _
    exact read64 u a ha
  have word (u : Vector (BitVec 64) 31) (a : BitVec 5) (ha : a.toNat < 31) :
      IsaWitness.Forms.Impl.LdstKit.storeData 32 a (IsaWitness.Release.Export.KitL1.onGpr u) = low u[a.toNat] := by
    change IsaWitness.Release.Export.KitL1.rd32G a u = _
    exact read u a ha
  have r (i : Nat) (hi : 19 ≤ i) (lt : i < 31) :
      (b19_g_149 base g sp fl V)[i] = g[i] ∧
      (b19_g_154 base g sp fl V)[i] = g[i] := by
    simp (disch := omega) [b19_g_154,b19_g_153,b19_g_149,b19_g_148,b19_g_147,b19_g_146]
  simp (disch := decide) [block19_out,b19_V_157,b19_V_156,b19_V_155,b19_V_152,b19_V_151,
    b19_V_150,baseOf,store,word,fill,missing,
    (r 21 (by decide) (by decide)).1,(r 24 (by decide) (by decide)).1,(r 27 (by decide) (by decide)).2,(r 22 (by decide) (by decide)).2,
    (r 26 (by decide) (by decide)).2,(r 28 (by decide) (by decide)).2,(r 25 (by decide) (by decide)).2,
    c.word0,c.word2,c.word3,c.word4,c.word5,c.word6,c.word7]
  <;> rfl

theorem frame (q : BitVec 64) (state : 32 ≤ (q - (sp + 8#64)).toNat)
    (pad : 32 ≤ (q - (sp + 104#64)).toNat) :
    (block19_out base g sp fl V).V q = V q := by
  rw [stores base g sp fl V c]
  unfold push8 Frame.push Walk.patch
  repeat rw [ite_eq_right (by
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at state pad ⊢
    omega)]

open CertiFFI.Programs.Signer.Function.Card.EcdsaSign KernelLayout

omit c in
private theorem ivBytes : ∀ i : Fin 32,
    (if i.val < 8 then (0xbb67ae856a09e667#64).extractLsb' (8 * i.val) 8
     else if i.val < 16 then (0xa54ff53a3c6ef372#64).extractLsb' (8 * (i.val - 8)) 8
     else if i.val < 24 then (0x9b05688c510e527f#64).extractLsb' (8 * (i.val - 16)) 8
     else (0x5be0cd191f83d9ab#64).extractLsb' (8 * (i.val - 24)) 8) =
      (byte (Sha.nativeState Sha.initial) i).toBitVec := by
  decide +kernel

theorem initial :
    Buffer (block19_out base g sp fl V).V (sp + 8#64) (Sha.nativeState Sha.initial) := by
  rw [stores base g sp fl V c]
  intro i
  rw [← ivBytes]
  unfold push8 Frame.push Walk.patch
  have diff (k : Nat) (lo : k ≤ i.val) :
      (sp + 8#64 + BitVec.ofNat 64 i.val - (sp + BitVec.ofNat 64 (8+k))).toNat = i.val - k := by
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have skip (k n : Nat) (hk : k ≤ 120) (hn : n ≤ 16)
      (away : i.val + 8 < k ∨ k + n ≤ i.val + 8) :
      ¬ (sp + 8#64 + BitVec.ofNat 64 i.val - (sp + BitVec.ofNat 64 k)).toNat < n := by
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  by_cases a : i.val < 8
  · rw [ite_eq_right (skip 32 8 (by decide) (by decide) (by omega)),
      diff 0 (by omega),Nat.sub_zero,ite_eq_left a,ite_eq_left a]
  rw [ite_eq_right a]
  by_cases b : i.val < 16
  · rw [ite_eq_right (skip 32 8 (by decide) (by decide) (by omega)),
      ite_eq_right (skip 8 8 (by decide) (by decide) (by omega)),
      ite_eq_right (skip 24 8 (by decide) (by decide) (by omega)),
      ite_eq_right (skip 120 16 (by decide) (by decide) (by omega)),
      ite_eq_right (skip 104 16 (by decide) (by decide) (by omega)),
      diff 8 (by omega),ite_eq_left (by omega),ite_eq_left b]
  rw [ite_eq_right b]
  by_cases d : i.val < 24
  · rw [ite_eq_right (skip 32 8 (by decide) (by decide) (by omega)),
      ite_eq_right (skip 8 8 (by decide) (by decide) (by omega)),
      diff 16 (by omega),ite_eq_left (by omega),ite_eq_left d]
  · rw [diff 24 (by omega),ite_eq_left (by omega),ite_eq_right d]

omit c in
private theorem padBytes : ∀ i : Fin 16, fillPair.extractLsb' (8 * i.val) 8 = 0x5c#8 := by
  decide +kernel

theorem pad {key : Bytes 32} {src : BitVec 64} (h : Copy.Progress V src (sp + 72#64) key 0x5c 32) :
    Buffer (block19_out base g sp fl V).V (sp + 72#64) (keyBlock key 0x5c) := by
  rw [keyBlock_eq]
  intro i
  by_cases lo : i.val < 32
  · let j : Fin 32 := ⟨i.val,lo⟩
    rw [show i = (⟨j.val,by omega⟩ : Fin 64) from rfl, Sha.pad_key]
    refine (frame base g sp fl V c _ ?_ ?_).trans (h.written j lo)
    all_goals
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
  · let j : Fin 32 := ⟨i.val - 32,by omega⟩
    rw [show i = (⟨32+j.val,by omega⟩ : Fin 64) from Fin.ext (by simp [j]; omega),
      Sha.pad_fill, stores base g sp fl V c]
    unfold push8 Frame.push Walk.patch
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

omit c in
theorem access {E : Env} {s₀ : State} (stack : stackOK sp 31#5)
    (write : ∀ i : Nat, i = 8 ∨ i = 24 ∨ i = 104 ∨ i = 120 →
      WriteNormalOK E s₀ (sp + BitVec.ofNat 64 i) 16 ∧
      Mem.Store.isAligned (sp + BitVec.ofNat 64 i) 8 = true)
    (words : ∀ i : Nat, i < 4 →
      WriteNormalOK E s₀ (sp + 8#64 + BitVec.ofNat 64 (8 * i)) 8 ∧
      Mem.Store.isAligned (sp + 8#64 + BitVec.ofNat 64 (8 * i)) 4 = true) :
    Block19Ok E s₀ base g sp fl V := by
  simp only [BitVec.add_assoc] at words
  constructor <;> try simp [baseOf]
  · exact (words 1 (by decide)).1
  · exact (words 1 (by decide)).2
  · exact stack
  · exact (write 104 (by decide)).1
  · exact (write 104 (by decide)).2
  · exact stack
  · exact (write 120 (by decide)).1
  · exact (write 120 (by decide)).2
  · exact stack
  · exact (words 2 (by decide)).1
  · exact (words 2 (by decide)).2
  · exact stack
  · exact (words 0 (by decide)).1
  · exact (words 0 (by decide)).2
  · exact stack
  · exact (words 3 (by decide)).1
  · exact (words 3 (by decide)).2
  · exact stack

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.OuterIV
end
