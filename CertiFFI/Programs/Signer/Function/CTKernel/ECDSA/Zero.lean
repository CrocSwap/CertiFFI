/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Verify
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignInnerBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Cursor

/-! The generated failure block unrolls all 65 one-byte stores. Normalize
the memory result as a prefix of writes from the zero register. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Zero
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaSignInnerBlocks
open IsaWitness.Forms.Impl.Forms
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31)
  (sp : BitVec 64) (fl : Option (BitVec 4)) (V : Walk.Bytes)

def writes (r : Vector (BitVec 64) 31) (s : BitVec 64) (v : Walk.Bytes) : Nat → Walk.Bytes
  | 0 => v
  | n+1 =>
    let f : LoadStore.StrbImmU.Fields := ⟨BitVec.ofNat 12 n,19,31⟩
    Walk.patch (writes r s v n) (baseOf r s 19#5 + LoadStore.StrbImmU.offset f)
      (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrbImmU.dsz f)) (fun j =>
        (Sail.BitVec.castWidth (m := IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrbImmU.dsz f) * 8)
          (IsaWitness.Forms.Impl.LdstKit.storeData (LoadStore.StrbImmU.dsz f) 31#5 (IsaWitness.Release.Export.KitL1.onGpr r))).extractLsb' (8*j) 8)

theorem generated :
    (block9_out base g sp fl V).V = writes (b9_g_42 base g sp fl V) sp V 65 := by
  rfl

theorem step (n : Nat) (hn : n < 65) :
    writes g sp V (n+1) = SHA.Copy.put (writes g sp V n) (g[19] + BitVec.ofNat 64 n) 0#8 := by
  have off : LoadStore.StrbImmU.offset ⟨BitVec.ofNat 12 n,19,31⟩ = BitVec.ofNat 64 n := by
    simp [LoadStore.StrbImmU.offset, Sail.BitVec.zeroExtend]
    change ((BitVec.ofNat 12 n).setWidth 64 <<< (0 : Nat)) = _
    rw [BitVec.shiftLeft_zero]
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  rw [writes]
  rw [off]
  simp (disch := decide) [baseOf,read64,SHA.Copy.put]
  simp [LoadStore.StrbImmU.dsz,IsaWitness.Forms.Impl.LdstKit.dbytes]
  rw [show Sail.Int.toNatChecked (Int.ediv 8 8) = 1 by decide +kernel, patch_one]
  rfl

theorem contents (n : Nat) (hn : n ≤ 65) (q : BitVec 64) :
    writes g sp V n q = if (q - g[19]).toNat < n then some 0#8 else V q := by
  induction n with
  | zero => simp [writes]
  | succ n ih =>
    rw [step _ _ _ _ hn]
    by_cases e : q = g[19] + BitVec.ofNat 64 n
    · subst q
      rw [SHA.Copy.put_same,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
        ite_eq_left (by omega)]
    · have ne : (q - g[19]).toNat ≠ n := by
        intro he
        apply e
        rw [← he,BitVec.ofNat_toNat]
        bv_omega
      rw [SHA.Copy.put_other _ _ e, ih (by omega)]
      split <;> split <;> first | rfl | omega

theorem reg : b9_g_42 base g sp fl V = g.setIfInBounds 0 0#64 := by
  unfold b9_g_42
  change g.setIfInBounds 0 (0#64 ||| (0#64 <<< (0 : Nat))) = _
  simp

theorem result :
    let u := block9_out base g sp fl V
    SHA.Buffer u.V g[19] (zeroBytes 65) ∧
    ∀ q, 65 ≤ (q - g[19]).toNat → u.V q = V q := by
  dsimp only
  rw [generated,reg]
  have same : (g.setIfInBounds 0 0#64)[19] = g[19] := by simp
  constructor
  · intro i
    rw [contents _ _ _ _ (by decide),zero_byte]
    rw [same,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,ite_eq_left (by omega)]
    rfl
  · intro q hq
    rw [contents _ _ _ _ (by decide)]
    rw [same,ite_eq_right (Nat.not_lt.mpr hq)]

theorem allowed {E : Env} {s₀ : State}
    (h : ∀ i : Nat, i < 65 → WriteOK E s₀ (g[19] + BitVec.ofNat 64 i) 1) :
    Block9Ok E s₀ base g sp fl V := by
  have write (n : BitVec 12) (hn : n.toNat < 65) :
      WriteOK E s₀ (baseOf (b9_g_42 base g sp fl V) sp 19#5 +
        LoadStore.StrbImmU.offset ⟨n,19,31⟩)
        (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrbImmU.dsz ⟨n,19,31⟩)) := by
    rw [reg]
    simp (disch := decide) [baseOf,read64,LoadStore.StrbImmU.offset, Sail.BitVec.zeroExtend,
      LoadStore.StrbImmU.dsz]
    exact h n.toNat hn
  constructor <;> apply write <;> decide

/-- Both invalid input and exhausted retries enter this block. -/
theorem failure {E : Env} {s₀ : State} (im : Image E base) (es : EcdsaSpec) (a : Inputs)
    (t : StateSnap) (h : ∀ i : Nat, i < 65 → WriteOK E s₀ (t.g[19] + BitVec.ofNat 64 i) 1) :
    Contract E (pcAt base 41) (pcAt base 122) (atSnap s₀ t)
      (holds s₀ (Verified es a t)) := by
  refine establish (block9 E im.good im.det s₀ base t.g t.sp t.fl t.V im.code
    (allowed _ _ _ _ _ h) ?_) ?_
  · unfold pcAt
    rw [jump_taken_eq _ _ _ 122 _ (by decide +kernel)]
    exact im.low 122 (by decide)
  · obtain ⟨out,frame⟩ := result base t.g t.sp t.fl t.V
    refine ⟨rfl,?_,fun q _ => frame q,zeroBytes 65,out,?_⟩
    · intro j lo hi
      simp (disch := omega) [block9_out,reg]
    · simp [block9_out,reg]
      exact .failed

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Zero
end
