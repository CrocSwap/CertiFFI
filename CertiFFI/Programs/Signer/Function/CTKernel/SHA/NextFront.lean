/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Invariants
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtRfc6979NextBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Frame
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Retry
public import CertiFFI.Card.Walk.WordResult

/-! The next-state prologue, retry decision, and 96-byte frame. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Next
open CertiFFI.Card Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtRfc6979NextBlocks
open IsaWitness.Forms.Impl.Forms
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes) (r : Bool)

theorem moveX (u : Vector (BitVec 64) 31) (dst x : BitVec 5) :
    (LogicalShift.result .LogicalOp_ORR false ⟨1#1,dst,31#5,x,0#2,0#6⟩ (IsaWitness.Release.Export.KitL1.onGpr u)).1 =
      IsaWitness.Release.Export.KitL1.rd64G x u := by
  change 0#64 ||| (IsaWitness.Release.Export.KitL1.rd64G x u <<< (0 : Nat)) = _
  rw [BitVec.shiftLeft_zero,BitVec.zero_or]

def out := block0_out base g sp fl V (Retry.word r)

theorem allocated :
    b0_sp_1 base g sp fl V (Retry.word r) = sp - 96#64 := by
  unfold b0_sp_1
  rw [IsaWitness.Release.Export.KitL1.addSubImmU_val64 _ _ _ rfl]
  rfl

attribute [local simp] b0_g_7 b0_g_5 b0_g_4 b0_g_2 LogicalShift.Orr.operands
  block0_out allocated out

theorem arguments :
    let t := out base g sp fl V r
    t.sp = sp - 96#64 ∧ t.g[19] = g[1] ∧ t.g[20] = g[0] := by
  simp (disch := decide) [moveX,read64]

theorem savedReg (i : Fin 31) (lo : 22 ≤ i.val) (hi : i.val < 29) :
    (out base g sp fl V r).g[i.val] = g[i.val] := by
  simp (disch := omega)

theorem skip :
    cbzIsZero 0#1 8#5 (b0_g_7 base g sp fl V (Retry.word r)) = !r := by
  change ((b0_g_7 base g sp fl V (Retry.word r))[8].setWidth 32 == 0#32) = !r
  simp
  cases r <;> decide +kernel

def single (v : Walk.Bytes) (a x : BitVec 64) :=
  Walk.patch v a 8 (fun j => x.extractLsb' (8 * j) 8)

theorem stores :
    let p := sp - 96#64
    let a := Frame.push V p 80 (IsaWitness.Release.Export.SvebM1b.pair16 g[20] g[19])
    let b := Frame.push a p 48 (IsaWitness.Release.Export.SvebM1b.pair16 g[29] g[30])
    (out base g sp fl V r).V = single b (p + 64#64) g[21] := by
  have store (u : Vector (BitVec 64) 31) (a : BitVec 5) (ha : a.toNat < 31) :
      IsaWitness.Forms.Impl.LdstKit.storeData 64 a (IsaWitness.Release.Export.KitL1.onGpr u) = u[a.toNat] := by
    change IsaWitness.Release.Export.KitL1.rd64G a u = _
    exact read64 u a ha
  have one : b0_V_8 base g sp fl V (Retry.word r) =
      single (b0_V_6 base g sp fl V (Retry.word r))
        (b0_sp_1 base g sp fl V (Retry.word r) + 64#64)
        (b0_g_7 base g sp fl V (Retry.word r))[21] := rfl
  simp (disch := decide) [one,b0_V_6,b0_V_3,baseOf,store]
  <;> rfl

theorem frame (q : BitVec 64)
    (away : 48 ≤ (q - (sp - 96#64 + 48#64)).toNat) :
    (out base g sp fl V r).V q = V q := by
  rw [stores]
  unfold single Frame.push Walk.patch
  repeat rw [ite_eq_right (by
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at away ⊢
    omega)]

structure Slots (E : Env) (s₀ : State) (p : BitVec 64) : Prop where
  stack : stackOK p 31#5
  pair : ∀ i : Nat, i = 48 ∨ i = 80 →
    WriteNormalOK E s₀ (p + BitVec.ofNat 64 i) 16 ∧
    Mem.Store.isAligned (p + BitVec.ofNat 64 i) 8 = true
  single : WriteOK E s₀ (p + 64#64) 8
  align : Mem.Store.isAligned (p + 64#64) 8 = true
  normal : Compression.Normal s₀ p 96
  bound : p.toNat + 96 ≤ 2 ^ 55

theorem access {E : Env} {s₀ : State} (slots : Slots E s₀ (sp - 96#64))
    (flag : Retry.WordAt V g[1] r) (normal : Compression.Normal s₀ (g[1] + 64#64) 4)
    (bound : (g[1] + 64#64).toNat + 4 ≤ 2 ^ 55)
    (align : Mem.Store.isAligned (g[1] + 64#64) 4 = true) :
    Block0Ok E s₀ base g sp fl V (Retry.word r) := by
  have rd : ReadOK s₀ V (g[1] + 64#64) 4 (Retry.word r) := ⟨flag,normal,bound⟩
  constructor <;> simp (disch := decide) [baseOf,read64]
  · exact rd
  · exact align
  · exact (slots.pair 80 (by decide)).1
  · exact (slots.pair 80 (by decide)).2
  · exact slots.stack
  · exact (slots.pair 48 (by decide)).1
  · exact (slots.pair 48 (by decide)).2
  · exact slots.stack
  · exact slots.single
  · exact slots.align
  · exact slots.stack

structure Saved (s₀ : State) (v : Walk.Bytes) (p : BitVec 64)
    (r : Vector (BitVec 64) 31) : Prop where
  pair29 : ReadOK s₀ v (p + 48#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 r[29] r[30])
  reg21 : ReadOK s₀ v (p + 64#64) 8 r[21]
  pair20 : ReadOK s₀ v (p + 80#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 r[20] r[19])

theorem saved {E : Env} {s₀ : State} (slots : Slots E s₀ (sp - 96#64)) :
    Saved s₀ (out base g sp fl V r).V (sp - 96#64) g := by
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

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Next
end
