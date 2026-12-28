/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtSha256CompressBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Stack
public import CertiFFI.Card.Walk.Compare
public import CertiFFI.Card.Rules.Release.Export.KitLoadVal

/-! Mathematical output of the generated SHA block-input loop. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Input
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card
open Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open Gen.CtSha256CompressBlocks
set_option autoImplicit false
set_option maxRecDepth 8192

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes) (d : BitVec 32)

theorem counter (k : Nat) (count : (g[9].setWidth 32).toNat = k+1) :
    (block1_out base g sp fl V d).g[9] = BitVec.ofNat 64 k ∧
    condHolds 1#4 (b1_fl_7 base g sp fl V d) = (k != 0) := by
  have h := IsaWitness.Release.Export.Walk.Counter.countdown ⟨0,9,9,1,0⟩ (snapRegs (pcAt base 6) g sp 0#4) k
    (by decide) rfl count
  constructor
  · simp only [block1_out, b1_g_10, b1_g_9, b1_g_8, b1_g_7, Vector.getElem_setIfInBounds,
      show (8 = 9) = False by decide, show (10 = 9) = False by decide,
      show (1 = 9) = False by decide, ↓reduceIte]
    exact h.1
  · unfold condHolds
    exact IsaWitness.Release.Export.Walk.Counter.branch_ne _ k h.2

theorem source :
    baseOf (b1_g_7 base g sp fl V d) sp 1#5 = g[1] := by
  change (b1_g_7 base g sp fl V d)[1] = _
  simp [b1_g_7]

theorem target :
    baseOf (b1_g_9 base g sp fl V d) sp 8#5 = g[8] := by
  change (b1_g_9 base g sp fl V d)[8] = _
  simp [b1_g_9, b1_g_8, b1_g_7]

theorem cursors :
    (block1_out base g sp fl V d).g[1] = g[1] + 4#64 ∧
    (block1_out base g sp fl V d).g[8] = g[8] + 4#64 := by
  constructor
  · simp [block1_out, b1_g_10, b1_g_9, b1_g_8, source]
    <;> rfl
  · simp [block1_out, b1_g_10, target]
    <;> rfl

theorem untouched (i : Fin 31) (h1 : i.val ≠ 1) (h8 : i.val ≠ 8)
    (h9 : i.val ≠ 9) (h10 : i.val ≠ 10) :
    (block1_out base g sp fl V d).g[i.val] = g[i.val] := by
  simp [block1_out, b1_g_10, b1_g_9, b1_g_8, b1_g_7,
    Ne.symm h1, Ne.symm h8, Ne.symm h9, Ne.symm h10]

theorem loaded :
    IsaWitness.Release.Export.KitL1.rd32G 10#5 (b1_g_8 base g sp fl V d) = d := by
  change ((b1_g_8 base g sp fl V d)[10]).extractLsb' 0 32 = d
  simp [b1_g_8]
  change (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false d).extractLsb' 0 32 = d
  apply BitVec.eq_of_toNat_eq
  change (IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false d).toNat % 2^32 = d.toNat
  rw [IsaWitness.Release.Export.KitLoad.loadVal_w_zx (by decide), Nat.mod_eq_of_lt d.isLt]

theorem reversed :
    (b1_g_9 base g sp fl V d)[10] = (Walk.revWord d).setWidth 64 := by
  simp only [b1_g_9, Vector.getElem_setIfInBounds_self, Walk.revWord_value, loaded]

theorem written :
    (block1_out base g sp fl V d).V =
      Walk.patch V g[8] 4 (fun j => (Walk.revWord d).extractLsb' (8 * j) 8) := by
  simp only [block1_out, b1_V_10, target]
  change Walk.patch V g[8] 4
    (fun j => ((b1_g_9 base g sp fl V d)[10].extractLsb' 0 32).extractLsb' (8 * j) 8) = _
  rw [reversed]
  have low (x : BitVec 32) : (x.setWidth 64).extractLsb' 0 32 = x := by
    apply BitVec.eq_of_toNat_eq
    change (x.setWidth 64).toNat % 2^32 = x.toNat
    rw [BitVec.toNat_setWidth]
    have := x.isLt
    omega
  simp only [low]

/-- The stack pointer is stable throughout the load loop. Only the
initialized prefix and the two current pointers move. -/
structure Progress (addr : BitVec 64) (b : Bytes 64) (n : Nat) (t : StateSnap) : Prop where
  src : t.g[1] = addr + BitVec.ofNat 64 (4 * n)
  dst : t.g[8] = t.sp + BitVec.ofNat 64 (4 * n)
  count : (t.g[9].setWidth 32).toNat = 16 - n
  words : Stack t.V t.sp b n

theorem advance (addr : BitVec 64) (b : Bytes 64) (i : Fin 16)
    (h : Progress addr b i.val ⟨g,sp,fl,V⟩) :
    Progress addr b (i.val+1) (block1_out base g sp fl V (inputLE b i)) ∧
    condHolds 1#4 (b1_fl_7 base g sp fl V (inputLE b i)) = (15 - i.val != 0) := by
  obtain ⟨p, q, count, words⟩ := h
  dsimp only at p q count words
  obtain ⟨src,dst⟩ := cursors base g sp fl V (inputLE b i)
  obtain ⟨val,flag⟩ := counter base g sp fl V (inputLE b i) (15 - i.val) (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, flag⟩
  · rw [src, p, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
  · rw [dst, q, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
    rfl
  · rw [val, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · rw [written, q]
    exact Stack.load i words

theorem frame (q : BitVec 64) (outside : 4 ≤ (q - g[8]).toNat) :
    (block1_out base g sp fl V d).V q = V q := by
  rw [written]
  exact ite_eq_right (Nat.not_lt.mpr outside)

theorem start (b : Bytes 64) : Progress g[1] b 0 (block0_out base g sp fl V) := by
  constructor
  · simp [block0_out, b0_g_3, b0_g_2]
  · simp [block0_out, b0_g_3, b0_g_2]
    change (IsaWitness.Release.Export.KitL1.addSubImmU false ⟨1,8,31,0,0⟩
      (snapRegs (pcAt base 1) g (b0_sp_1 base g sp fl V) 0#4)).1 = _
    rw [IsaWitness.Release.Export.KitL1.addSubImmU_val64 _ _ _ rfl]
    exact BitVec.add_zero _
  · have init (r : Vector (BitVec 64) 31) :
        IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0,0,16,9⟩ r = 16#64 := by
      change IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0,0,16,9⟩ (Vector.replicate 31 0) = _
      decide +kernel
    simp only [block0_out, b0_g_3, Vector.getElem_setIfInBounds_self, init]
    <;> rfl
  · exact Stack.empty _ _ _

open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Std.UserView

/-- Memory requirements independent of the generated intermediate registers. -/
theorem access (E : Env) (s₀ : State) (addr : BitVec 64) (b : Bytes 64) (i : Fin 16)
    (h : Progress addr b i.val ⟨g,sp,fl,V⟩)
    (bytes : ∀ k, ∀ hk : k < 64, V (addr + BitVec.ofNat 64 k) =
      some (b.val[k]'(by rw [b.property]; exact hk)).toBitVec)
    (normal : ∀ k, k < 64 → IsaWitness.Release.Export.ReadReadyView.NormalLeaf
      (seeReset s₀) (addr + BitVec.ofNat 64 k))
    (low : addr.toNat + 64 ≤ 2 ^ 55)
    (write : WriteOK E s₀ (sp + BitVec.ofNat 64 (4 * i.val)) 4)
    (stack : Mem.Store.isAligned (sp + BitVec.ofNat 64 (4 * i.val)) 4 = true) :
    Block1Ok E s₀ base g sp fl V (inputLE b i) := by
  obtain ⟨p,q,_,_⟩ := h
  dsimp only at p q
  constructor <;> simp only [source, target, p, q]
  · constructor
    · exact inputLE_read bytes i
    · intro j hj
      change j < 4 at hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact normal _ (by omega)
    · change (addr + BitVec.ofNat 64 (4 * i.val)).toNat + 4 ≤ 2 ^ 55
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  · exact write
  · exact stack

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Input
end
