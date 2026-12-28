/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtHmacSha256Blocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Copy
public import CertiFFI.Card.Walk.Compare
public import CertiFFI.Card.Walk.ByteResult
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Frame

/-! Scratch block zeroing and tail-copy setup after the public message loop. -/
open IsaWitness.Release.Export.Walk.WordResult (add64)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.Zero
open CertiFFI.Card Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtHmacSha256Blocks
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes)

attribute [local simp] b9_g_62 b9_g_64 block9_out b10_g_69 b10_g_70 b10_g_71 block10_out
  LogicalShift.Orr.operands

theorem notEmpty (left : 0 < (low g[24]).toNat) :
    cbzIsZero 0#1 24#5 (b9_g_64 base g sp fl V) = false := by
  change ((b9_g_64 base g sp fl V)[24].setWidth 32 == 0#32) = false
  have e : g[24].setWidth 32 ≠ 0#32 := by
    intro eq
    change 0 < (g[24].setWidth 32).toNat at left
    rw [eq] at left
    contradiction
  simp [e]

theorem pointers :
    let t := block9_out base g sp fl V
    t.g[9] = g[29] - 72#64 ∧ t.g[23] = (g[29] - 72#64) + 56#64 := by
  have get (r : Vector (BitVec 64) 31) :
      IsaWitness.Release.Export.KitL1.op64U 9#5 (snapRegs (pcAt base 63) r sp 0#4) = r[9] := rfl
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,get]
  <;> exact ⟨rfl,rfl⟩

theorem setup :
    let t := block10_out base g sp fl V
    t.g[8] = g[29] - 72#64 ∧ t.g[9] = g[22] + g[8] ∧ low t.g[10] = low g[24] := by
  have get (r : Vector (BitVec 64) 31) :
      IsaWitness.Release.Export.KitL1.op64U 29#5 (snapRegs (pcAt base 69) r sp 0#4) = r[29] := rfl
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,get,add64,read64,mov,read]
  <;> rfl

theorem saved (r : Fin 31) (lo : 19 ≤ r.val) (ne : r.val ≠ 23) :
    (block9_out base g sp fl V).g[r.val] = g[r.val] ∧
    (block10_out base g sp fl V).g[r.val] = g[r.val] := by
  simp (disch := omega)

theorem offset : (block9_out base g sp fl V).g[8] = g[8] := by simp
theorem endPtr : (block10_out base g sp fl V).g[23] = g[23] := by simp

def p (g : Vector (BitVec 64) 31) := g[29] - 72#64

private theorem addr (k : BitVec 7) (n : Nat)
    (h : LoadStore.StpOffset.offset ⟨1#1,k,31#5,29#5,31#5⟩ = BitVec.ofNat 64 n - 72#64) :
    g[29] + LoadStore.StpOffset.offset ⟨1#1,k,31#5,29#5,31#5⟩ = p g + BitVec.ofNat 64 n := by
  rw [h]
  unfold p
  bv_omega

theorem stores :
    let x := Frame.push V (p g) 0 0#128
    let y := Frame.push x (p g) 16 0#128
    let z := Frame.push y (p g) 32 0#128
    (block9_out base g sp fl V).V = Frame.push z (p g) 48 0#128 := by
  have zr (u : Vector (BitVec 64) 31) :
      IsaWitness.Forms.Impl.LdstKit.storeData 64 31#5 (IsaWitness.Release.Export.KitL1.onGpr u) = 0#64 := rfl
  simp (disch := decide) [b9_V_67,b9_V_66,b9_V_65,b9_V_63,baseOf,read64,zr]
  rw [addr g 119#7 0 (by decide +kernel),addr g 121#7 16 (by decide +kernel),
    addr g 123#7 32 (by decide +kernel),addr g 125#7 48 (by decide +kernel)]
  <;> rfl

theorem frame (q : BitVec 64) (h : 64 ≤ (q - p g).toNat) :
    (block9_out base g sp fl V).V q = V q := by
  rw [stores]
  unfold Frame.push Walk.patch
  repeat rw [ite_eq_right (by
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at h ⊢
    omega)]

theorem cleared (i : Nat) (hi : i < 64) :
    (block9_out base g sp fl V).V (p g + BitVec.ofNat 64 i) = some 0#8 := by
  rw [stores]
  have zero (j : Nat) : (0#128).extractLsb' (8 * j) 8 = 0#8 := by simp
  unfold Frame.push Walk.patch
  have cases : i < 16 ∨ (16 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 48) ∨ 48 ≤ i := by omega
  rcases cases with h|h|h|h
  all_goals
    repeat rw [ite_eq_right (by
      simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
      omega)]
    rw [ite_eq_left (by
      simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
      omega)]
    simp [zero]

open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView Walk.Region

theorem access {E : Env} {s₀ : State}
    (write : ∀ i : Nat, i < 4 →
      WriteNormalOK E s₀ (p g + BitVec.ofNat 64 (16 * i)) 16 ∧
      Mem.Store.isAligned (p g + BitVec.ofNat 64 (16 * i)) 8 = true) :
    Block9Ok E s₀ base g sp fl V := by
  constructor <;> simp (disch := decide) [baseOf,read64]
  · rw [addr g 119#7 0 (by decide +kernel)]
    exact (write 0 (by decide)).1
  · rw [addr g 119#7 0 (by decide +kernel)]
    exact (write 0 (by decide)).2
  · rw [addr g 121#7 16 (by decide +kernel)]
    exact (write 1 (by decide)).1
  · rw [addr g 121#7 16 (by decide +kernel)]
    exact (write 1 (by decide)).2
  · rw [addr g 123#7 32 (by decide +kernel)]
    exact (write 2 (by decide)).1
  · rw [addr g 123#7 32 (by decide +kernel)]
    exact (write 2 (by decide)).2
  · rw [addr g 125#7 48 (by decide +kernel)]
    exact (write 3 (by decide)).1
  · rw [addr g 125#7 48 (by decide +kernel)]
    exact (write 3 (by decide)).2

attribute [local simp] block20_out b20_g_159 b20_g_160 b20_g_161 b20_g_162

theorem outerSp : (block20_out base g sp fl V).sp = sp := rfl

theorem outerSaved (r : Fin 31) (lo : 19 ≤ r.val) :
    (block20_out base g sp fl V).g[r.val] = g[r.val] := by
  simp (disch := omega)

theorem outerArgs :
    let t := block20_out base g sp fl V
    t.g[9] = p g ∧ t.g[8] = p g + 56#64 ∧ t.g[10] = sp + 40#64 ∧ t.g[11] = 32#64 := by
  have get (r : Vector (BitVec 64) 31) :
      IsaWitness.Release.Export.KitL1.op64U 9#5 (snapRegs (pcAt base 161) r sp 0#4) = r[9] := rfl
  have movz (x : BitVec 32) :
      MoveWide.moveResult .MoveWideOp_Z 0#2 32#16 x =
      MoveWide.moveResult .MoveWideOp_Z 0#2 32#16 0#32 := rfl
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64,get,IsaWitness.Release.Export.KitL1.moveWideG,read,movz]
  <;> exact ⟨rfl,rfl,rfl,by decide +kernel⟩

theorem outerSame :
    (block20_out base g sp fl V).V = (block9_out base g sp fl V).V := by
  have zr (u : Vector (BitVec 64) 31) :
      IsaWitness.Forms.Impl.LdstKit.storeData 64 31#5 (IsaWitness.Release.Export.KitL1.onGpr u) = 0#64 := rfl
  simp (disch := decide) [b20_V_166,b20_V_165,b20_V_164,b20_V_163,
    b9_V_67,b9_V_66,b9_V_65,b9_V_63,baseOf,read64,zr]

theorem outerAccess {E : Env} {s₀ : State}
    (write : ∀ i : Nat, i < 4 →
      WriteNormalOK E s₀ (p g + BitVec.ofNat 64 (16 * i)) 16 ∧
      Mem.Store.isAligned (p g + BitVec.ofNat 64 (16 * i)) 8 = true) :
    Block20Ok E s₀ base g sp fl V := by
  obtain ⟨a,b,c,d,e,f,h,i⟩ := access base g sp fl V write
  simp (disch := decide) [baseOf,read64] at a b c d e f h i
  constructor <;> simp (disch := decide) [baseOf,read64]
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
  · exact h
  · exact i

attribute [local simp] block12_out b12_g_77 b12_g_76 b12_V_78

private theorem off :
    LoadStore.StrbImmU.offset ⟨0#12,8#5,9#5⟩ = 0#64 := by decide +kernel

theorem marker :
    (block12_out base g sp fl V).V = Copy.put V g[8] 128#8 := by
  have imm (u : Vector (BitVec 64) 31) :
      IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0#1,0#2,128#16,9#5⟩ u = 128#64 := by
    change IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0#1,0#2,128#16,9#5⟩ (Vector.replicate 31 0) = _
    decide +kernel
  simp (disch := decide) [baseOf, read64, LoadStore.StrbImmU.dsz, storeByte, off, imm]
  <;> rfl

theorem short (h : (low g[24]).toNat ≤ 55) :
    condHolds 9#4 (b12_fl_77 base g sp fl V) = true := by
  have cmp := (Walk.Counter.compare32 ⟨0,31,24,55,0⟩
    (snapRegs (pcAt base 76) (b12_g_76 base g sp fl V) sp 0#4) (by decide)).2.2
  refine cmp.trans (decide_eq_true ?_)
  change (low (b12_g_76 base g sp fl V)[24]).toNat ≤ 55
  simpa using h

theorem markAccess {E : Env} {s₀ : State} (write : WriteOK E s₀ g[8] 1) :
    Block12Ok E s₀ base g sp fl V := by
  constructor
  simp (disch := decide) [baseOf, read64, off]
  exact write

theorem markSaved (r : Fin 31) (lo : 19 ≤ r.val) :
    (block12_out base g sp fl V).g[r.val] = g[r.val] := by
  simp (disch := omega)

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.Zero
end
