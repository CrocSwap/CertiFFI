/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtSha256CompressBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Output
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Native
public import CertiFFI.Card.Walk.Compare
public import CertiFFI.Card.Walk.WordResult

/-! Stack allocation and register saves in the generated compression block. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Frame
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card
open Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtSha256CompressBlocks
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes)

open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Std.UserView

def push (v : Walk.Bytes) (p : BitVec 64) (i : Nat) (d : BitVec 128) :=
  Walk.patch v (p + BitVec.ofNat 64 i) 16 (fun j => d.extractLsb' (8 * j) 8)

theorem allocated :
    b0_sp_1 base g sp fl V = sp - 304#64 := by
  unfold b0_sp_1
  rw [IsaWitness.Release.Export.KitL1.addSubImmU_val64 _ _ _ rfl]
  rfl

theorem untouched (i : Fin 31) (h8 : i.val ≠ 8) (h9 : i.val ≠ 9) :
    (block0_out base g sp fl V).g[i.val] = g[i.val] := by
  simp [block0_out, b0_g_3, b0_g_2, Ne.symm h8, Ne.symm h9]

theorem stores :
    let p := sp - 304#64
    let v := push V p 256 (IsaWitness.Release.Export.SvebM1b.pair16 g[29] g[23])
    let w := push v p 272 (IsaWitness.Release.Export.SvebM1b.pair16 g[22] g[21])
    (block0_out base g sp fl V).V = push w p 288 (IsaWitness.Release.Export.SvebM1b.pair16 g[20] g[19]) := by
  have store (u : Vector (BitVec 64) 31) (a : BitVec 5) (ha : a.toNat < 31) :
      IsaWitness.Forms.Impl.LdstKit.storeData 64 a (IsaWitness.Release.Export.KitL1.onGpr u) = u[a.toNat] := by
    change IsaWitness.Release.Export.KitL1.rd64G a u = _
    exact read64 u a ha
  simp (disch := decide) [block0_out, b0_V_6, b0_V_5, b0_V_4, b0_g_3, b0_g_2,
    baseOf, allocated, store]
  <;> rfl

theorem frame (q : BitVec 64) (outside : 304 ≤ (q - (sp - 304#64)).toNat) :
    (block0_out base g sp fl V).V q = V q := by
  rw [stores]
  unfold push Walk.patch
  repeat rw [ite_eq_right (by
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at outside ⊢
    omega)]

structure Slots (E : Env) (s₀ : State) (p : BitVec 64) : Prop where
  stack : stackOK p 31#5
  write : ∀ i, i < 3 → WriteOK E s₀ (p + BitVec.ofNat 64 (256 + 16 * i)) 16
  align : ∀ i, i < 3 → Mem.Store.isAligned (p + BitVec.ofNat 64 (256 + 16 * i)) 8 = true
  normal : ∀ j, 256 ≤ j → j < 304 → IsaWitness.Release.Export.ReadReadyView.NormalLeaf
    (seeReset s₀) (p + BitVec.ofNat 64 j)
  bound : p.toNat + 304 ≤ 2 ^ 55

variable {E : Env} {s₀ : State}

theorem access (h : Slots E s₀ (sp - 304#64)) :
    Block0Ok E s₀ base g sp fl V := by
  have write (i : Nat) (hi : i < 3) :
      WriteNormalOK E s₀ (sp - 304#64 + BitVec.ofNat 64 (256 + 16 * i)) 16 := by
    refine ⟨h.write i hi, ?_⟩
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.normal _ (by omega) (by omega)
  constructor <;> simp [baseOf, allocated]
  · exact write 0 (by decide)
  · exact h.align 0 (by decide)
  · exact h.stack
  · exact write 1 (by decide)
  · exact h.align 1 (by decide)
  · exact h.stack
  · exact write 2 (by decide)
  · exact h.align 2 (by decide)
  · exact h.stack

theorem saved (h : Slots E s₀ (sp - 304#64)) :
    Output.Saved s₀ (block0_out base g sp fl V).V (sp - 304#64) g := by
  rw [stores]
  generalize sp - 304#64 = p at h ⊢
  have ready (i : Nat) (lo : 256 ≤ i) (hi : i ≤ 288) (v : Walk.Bytes) (d : BitVec 128)
      (read : ∀ j, j < 16 → v (p + BitVec.ofNat 64 i + BitVec.ofNat 64 j) =
        some (d.extractLsb' (8 * j) 8)) :
      ReadOK s₀ v (p + BitVec.ofNat 64 i) 16 d := by
    refine ⟨read, ?_, ?_⟩
    · intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h.normal _ (by omega) (by omega)
    · have := h.bound
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  refine ⟨ready 288 (by decide) (by decide) _ _ ?_, ready 272 (by decide) (by decide) _ _ ?_,
    ready 256 (by decide) (by decide) _ _ ?_⟩
  all_goals
    intro j hj
    unfold push Walk.patch
    repeat rw [ite_eq_right (by
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega)]
    have off (x : BitVec 64) : (x + BitVec.ofNat 64 j - x).toNat = j := by
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rw [off, ite_eq_left hj]

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Frame
end
