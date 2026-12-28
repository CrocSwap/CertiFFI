/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtSha256CompressBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Stack
public import CertiFFI.Card.Walk.Compare
public import CertiFFI.Card.Walk.WordResult

/-! The schedule expansion loop in the generated compression block. -/
open IsaWitness.Release.Export.Walk.WordResult (add64)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Expansion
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
  (fl : Option (BitVec 4)) (V : Walk.Bytes) (a b c : BitVec 32)

attribute [local simp] block3_out b3_g_15 b3_g_16 b3_g_17 b3_g_18 b3_g_19
  b3_g_20 b3_g_21 b3_g_22 b3_g_23 b3_g_24 b3_g_25 b3_g_26 b3_g_27 b3_g_28 b3_g_29 b3_g_30
  LogicalShift.Orr.operands LogicalShift.Eor.operands Extract.Extr.operands
  LoadStore.Ldur.dsz LoadStore.Ldur.regsz

theorem expanded :
    low (block3_out base g sp fl V a b c).g[12] =
      Sha.expandWord (low g[8]) a c b := by
  simp (disch := decide) [add32, mov, eor_ror, eor_lsr, extr, read, low_load]
  rw [Sha.extract_rotate _ 7 (by decide), Sha.extract_rotate _ 17 (by decide)]
  rfl

theorem dest :
    (b3_g_30 base g sp fl V a b c)[11] = g[10] + g[9] := by
  simp (disch := decide) [add64, read64]

theorem nextOffset :
    (b3_g_20 base g sp fl V a b c)[9] = g[9] + 4#64 := by
  simp
  rw [IsaWitness.Release.Export.KitL1.addSubImmU_val64 _ _ _ rfl]
  change (b3_g_16 base g sp fl V a b c)[9] + 4#64 = _
  simp

theorem carry :
    low (block3_out base g sp fl V a b c).g[8] = a := by
  simp [low_load]
  <;> rfl

theorem stored :
    (block3_out base g sp fl V a b c).V =
      Walk.patch V (g[10] + g[9]) 4
        (fun j => (Sha.expandWord (low g[8]) a c b).extractLsb' (8 * j) 8) := by
  change Walk.patch V ((b3_g_30 base g sp fl V a b c)[11] + 0#64) 4
    (fun j => (low (block3_out base g sp fl V a b c).g[12]).extractLsb' (8 * j) 8) = _
  rw [dest, BitVec.add_zero, expanded]

theorem frame (q : BitVec 64) (outside : 4 ≤ (q - (g[10] + g[9])).toNat) :
    (block3_out base g sp fl V a b c).V q = V q := by
  rw [stored]
  exact ite_eq_right (Nat.not_lt.mpr outside)

theorem untouched (i : Fin 31) (hi : i.val < 8 ∨ 16 < i.val) :
    (block2_out base g sp fl V a).g[i.val] = g[i.val] ∧
    (block3_out base g sp fl V a b c).g[i.val] = g[i.val] := by
  simp (disch := omega) [block2_out, b2_g_14, b2_g_13, b2_g_12,
    Vector.getElem_setIfInBounds_ne]

theorem branch (k : Nat) (off : g[9].toNat + 4 + 4 * k = 256) :
    condHolds 1#4 (b3_fl_21 base g sp fl V a b c) = (k != 0) := by
  unfold condHolds
  apply IsaWitness.Release.Export.Walk.Counter.branch_ne _ k
  apply IsaWitness.Release.Export.Walk.Counter.compareEnd ⟨1,31,9,256,0⟩
    (snapRegs (pcAt base 20) (b3_g_20 base g sp fl V a b c) sp 0#4)
    256 4 k rfl rfl _ (by decide)
  change (b3_g_20 base g sp fl V a b c)[9].toNat + 4 * k = 256
  rw [nextOffset, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

structure Progress (msg : Bytes 64) (n : Nat) (t : StateSnap) : Prop where
  carry : low t.g[8] = scheduleView msg n
  off : t.g[9] = BitVec.ofNat 64 (4 * (n+16))
  start : t.g[10] = t.sp
  words : Stack t.V t.sp msg (n+16)

theorem start (msg : Bytes 64) (h : Stack V sp msg 16) :
    Progress msg 0 (block2_out base g sp fl V (scheduleView msg 0)) := by
  constructor
  · simp [block2_out, b2_g_14, b2_g_13, b2_g_12]
    exact low_load _
  · have init (r : Vector (BitVec 64) 31) :
        IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0,0,64,9⟩ r = 64#64 := by
      change IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨0,0,64,9⟩ (Vector.replicate 31 0) = _
      decide +kernel
    simp [block2_out, b2_g_14, b2_g_13]
    exact init _
  · simp [block2_out, b2_g_14]
    rw [IsaWitness.Release.Export.KitL1.addSubImmU_val64 _ _ _ rfl]
    exact BitVec.add_zero _
  · exact h

theorem cursor :
    (block3_out base g sp fl V a b c).g[9] = g[9] + 4#64 ∧
    (block3_out base g sp fl V a b c).g[10] = g[10] := by
  have eq := nextOffset base g sp fl V a b c
  constructor
  · simpa using eq
  · simp

def out (msg : Bytes 64) (n : Nat) :=
  let w := scheduleView msg
  block3_out base g sp fl V (w (n+1)) (w (n+14)) (w (n+9))

theorem advance (msg : Bytes 64) (n : Nat) (hn : n < 48)
    (h : Progress msg n ⟨g,sp,fl,V⟩) :
    Progress msg (n+1) (out base g sp fl V msg n) ∧
    (let w := scheduleView msg
     condHolds 1#4 (b3_fl_21 base g sp fl V (w (n+1)) (w (n+14)) (w (n+9))) =
       (47 - n != 0)) := by
  obtain ⟨val, off, ptr, words⟩ := h
  dsimp only at val off ptr words
  dsimp only [out]
  refine ⟨⟨carry .., ?_, ?_, ?_⟩, branch _ _ _ _ _ _ _ _ _ ?_⟩
  · rw [(cursor ..).1, off, ← BitVec.ofNat_add]
    congr 1
  · rw [(cursor ..).2, ptr]
    rfl
  · rw [stored, val, off, ptr]
    exact Stack.expand hn words
  · rw [off, BitVec.toNat_ofNat]
    omega

open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Std.UserView

structure Slots (E : Env) (s₀ : State) (sp : BitVec 64) : Prop where
  normal : ∀ i, i < 256 → IsaWitness.Release.Export.ReadReadyView.NormalLeaf
    (seeReset s₀) (sp + BitVec.ofNat 64 i)
  low : sp.toNat + 256 ≤ 2 ^ 55
  aligned : ∀ i, i < 64 → Mem.Store.isAligned (sp + BitVec.ofNat 64 (4 * i)) 4 = true
  write : ∀ i, i < 64 → WriteOK E s₀ (sp + BitVec.ofNat 64 (4 * i)) 4

theorem addresses {idx : Nat} (off : g[9] = BitVec.ofNat 64 (4 * (idx+16))) (p : g[10] = sp) :
    let dst := sp + BitVec.ofNat 64 (4 * (idx+16))
    baseOf (b3_g_17 base g sp fl V a b c) sp 11#5 = dst ∧
    baseOf (b3_g_18 base g sp fl V a b c) sp 11#5 = dst ∧
    baseOf (b3_g_19 base g sp fl V a b c) sp 11#5 = dst ∧
    baseOf (b3_g_30 base g sp fl V a b c) sp 11#5 = dst := by
  simp (disch := decide) [baseOf, read64, add64, off, p]

variable {E : Env} {s₀ : State} {msg : Bytes 64} {n : Nat}

theorem readSlot (slots : Slots E s₀ sp) (words : Stack V sp msg n) (hn : n ≤ 64)
    (i : Nat) (hi : i < n) :
    ReadOK s₀ V (sp + BitVec.ofNat 64 (4 * i)) 4 (scheduleView msg i) := by
  refine ⟨words.read i hi, ?_, ?_⟩
  · intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact slots.normal _ (by omega)
  · have := slots.low
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

theorem access (slots : Slots E s₀ sp) (hn : n < 48) (h : Progress msg n ⟨g,sp,fl,V⟩) :
    let w := scheduleView msg
    Block3Ok E s₀ base g sp fl V (w (n+1)) (w (n+14)) (w (n+9)) := by
  obtain ⟨_,off,p,words⟩ := h
  dsimp only at off p words ⊢
  let w := scheduleView msg
  obtain ⟨r1,r2,r3,r4⟩ := addresses base g sp fl V (w (n+1)) (w (n+14)) (w (n+9)) off p
  have eq (k : Nat) (hk : k ≤ 16) :
      sp + BitVec.ofNat 64 (4 * (n+16)) + (0#64 - BitVec.ofNat 64 (4 * (16-k))) =
        sp + BitVec.ofNat 64 (4 * (n+k)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  constructor
  · rw [r1]
    have h := readSlot sp V slots words (by omega) (n+1) (by omega)
    rw [← eq 1 (by decide)] at h
    exact h
  · rw [r1]
    have h := slots.aligned (n+1) (by omega)
    rw [← eq 1 (by decide)] at h
    exact h
  · rw [r2]
    have h := readSlot sp V slots words (by omega) (n+14) (by omega)
    rw [← eq 14 (by decide)] at h
    exact h
  · rw [r2]
    have h := slots.aligned (n+14) (by omega)
    rw [← eq 14 (by decide)] at h
    exact h
  · rw [r3]
    have h := readSlot sp V slots words (by omega) (n+9) (by omega)
    rw [← eq 9 (by decide)] at h
    exact h
  · rw [r3]
    have h := slots.aligned (n+9) (by omega)
    rw [← eq 9 (by decide)] at h
    exact h
  · rw [r4]
    have h := slots.write (n+16) (by omega)
    rw [← eq 16 (by decide)] at h
    exact h
  · rw [r4]
    have h := slots.aligned (n+16) (by omega)
    rw [← eq 16 (by decide)] at h
    exact h

theorem initialAccess (slots : Slots E s₀ sp) (words : Stack V sp msg 16)
    (ok : stackOK sp 31#5) :
    Block2Ok E s₀ base g sp fl V (scheduleView msg 0) := by
  exact ⟨readSlot sp V slots words (by decide) 0 (by decide),
    slots.aligned 0 (by decide), ok⟩

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Expansion
end
