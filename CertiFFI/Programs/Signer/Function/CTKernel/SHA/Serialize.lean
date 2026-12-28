/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtHmacSha256Blocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Digest
public import CertiFFI.Card.Walk.UnsignedField
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Invariants

/-! Serialize eight native SHA words in digest order. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.Serialize
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtHmacSha256Blocks
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes) (w : View)

def out := block17_out base g sp fl V (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7)

def put (v : Walk.Bytes) (a : BitVec 64) (x : View) (i : Nat) :=
  Walk.patch v (a + BitVec.ofNat 64 (4 * i)) 8
    (fun j => (Walk.WordPrefix.pair (Walk.revWord (x i))
      (Walk.revWord (x (i+1)))).extractLsb' (8 * j) 8)

theorem put_frame (a q : BitVec 64) (i : Nat) (hi : i ≤ 6)
    (outside : 32 ≤ (q - a).toNat) : put V a w i q = V q := by
  apply ite_eq_right
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at outside ⊢
  omega

theorem pair9 (u : Vector (BitVec 64) 31) :
    IsaWitness.Release.Export.KitStp.stpLEW (IsaWitness.Forms.Impl.LdstKit.storeData 32 8#5 (IsaWitness.Release.Export.KitL1.onGpr u))
      (IsaWitness.Forms.Impl.LdstKit.storeData 32 9#5 (IsaWitness.Release.Export.KitL1.onGpr u)) =
      Walk.WordPrefix.pair (low u[8]) (low u[9]) := rfl

theorem pair10 (u : Vector (BitVec 64) 31) :
    IsaWitness.Release.Export.KitStp.stpLEW (IsaWitness.Forms.Impl.LdstKit.storeData 32 8#5 (IsaWitness.Release.Export.KitL1.onGpr u))
      (IsaWitness.Forms.Impl.LdstKit.storeData 32 10#5 (IsaWitness.Release.Export.KitL1.onGpr u)) =
      Walk.WordPrefix.pair (low u[8]) (low u[10]) := rfl

theorem pair11 (u : Vector (BitVec 64) 31) :
    IsaWitness.Release.Export.KitStp.stpLEW (IsaWitness.Forms.Impl.LdstKit.storeData 32 8#5 (IsaWitness.Release.Export.KitL1.onGpr u))
      (IsaWitness.Forms.Impl.LdstKit.storeData 32 11#5 (IsaWitness.Release.Export.KitL1.onGpr u)) =
      Walk.WordPrefix.pair (low u[8]) (low u[11]) := rfl

attribute [local simp] b17_g_122 b17_g_123 b17_g_124 b17_g_125 b17_g_127 b17_g_128
  b17_g_129 b17_g_131 b17_g_132 b17_g_133 b17_g_135 b17_g_136 b17_g_137 b17_g_139 b17_g_140

theorem store0 :
    b17_V_126 base g sp fl V (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) =
      put (V) (sp + 40#64) w 0 := by
  simp (disch := decide) [b17_V_126,pair9,baseOf,Walk.revWord_value,read,low_zeroExtend,
    low_widen,put]
  <;> rfl

theorem store1 :
    b17_V_130 base g sp fl V (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) =
      put (b17_V_126 base g sp fl V (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7)) (sp + 40#64) w 2 := by
  simp (disch := decide) [b17_V_130,pair11,baseOf,Walk.revWord_value,read,low_zeroExtend,
    low_widen,put,BitVec.add_assoc]
  <;> rfl

theorem store2 :
    b17_V_134 base g sp fl V (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) =
      put (b17_V_130 base g sp fl V (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7)) (sp + 40#64) w 4 := by
  simp (disch := decide) [b17_V_134,pair10,baseOf,Walk.revWord_value,read,low_zeroExtend,
    low_widen,put,BitVec.add_assoc]
  <;> rfl

theorem store3 :
    b17_V_138 base g sp fl V (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) =
      put (b17_V_134 base g sp fl V (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7)) (sp + 40#64) w 6 := by
  simp (disch := decide) [b17_V_138,pair9,baseOf,Walk.revWord_value,read,low_zeroExtend,
    low_widen,put,BitVec.add_assoc]
  <;> rfl

theorem stored (s : Sha256State) :
    Buffer (out base g sp fl V (stateView s)).V (sp + 40#64) (Sha.toBytes s) := by
  apply digest_iff.mpr
  unfold out block17_out
  dsimp only
  rw [store3,store2,store1,store0]
  have a := Walk.WordPrefix.empty V (sp + 40#64) (digestWords s)
  exact (((a.snocPair (by decide)).snocPair (by decide)).snocPair (by decide)).snocPair (by decide)

theorem frame (q : BitVec 64) (outside : 32 ≤ (q - (sp + 40#64)).toNat) :
    (out base g sp fl V w).V q = V q := by
  change b17_V_138 base g sp fl V (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) q = _
  rw [store3,store2,store1,store0]
  repeat rw [put_frame _ _ _ q _ (by decide) outside]

theorem saved (r : Fin 31) (lo : 19 ≤ r.val) :
    (out base g sp fl V w).g[r.val] = g[r.val] := by
  simp (disch := omega) [out,block17_out]

private theorem movz (a : BitVec 2) (b : BitVec 16) (x : BitVec 32) :
    MoveWide.moveResult .MoveWideOp_Z a b x = MoveWide.moveResult .MoveWideOp_Z a b 0#32 := rfl

theorem args :
    let t := out base g sp fl V w
    t.sp = sp ∧ t.g[8] = sp + 72#64 ∧ t.g[9] = 32#64 ∧ t.g[10] = 92#64 := by
  simp (disch := decide) [out,block17_out,IsaWitness.Release.Export.KitL1.addSubImmU_val64,IsaWitness.Release.Export.KitL1.moveWideG,read,movz]
  <;> constructor <;> first | rfl | decide +kernel

structure Space (E : Env) (s₀ : State) (p : BitVec 64) : Prop where
  pair : ∀ i, i < 4 → WriteNormalOK E s₀ (p + BitVec.ofNat 64 (40 + 8 * i)) 8 ∧
      Mem.Store.isAligned (p + BitVec.ofNat 64 (40 + 8 * i)) 4 = true

theorem access {E : Env} {s₀ : State} {s : Sha256State}
    (stack : stackOK sp 31#5) (space : Space E s₀ sp)
    (buf : Buffer V (sp + 8#64) (Sha.nativeState s))
    (normal : Compression.Normal s₀ (sp + 8#64) 32)
    (bound : (sp + 8#64).toNat + 32 ≤ 2 ^ 55) :
    let x := stateView s
    Block17Ok E s₀ base g sp fl V (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) := by
  have pair (v : Walk.Bytes) (i : Nat) (hi : i+1 < 8)
      (same : ∀ q, 32 ≤ (q - (sp + 40#64)).toNat → v q = V q) :
      ReadOK s₀ v (sp + BitVec.ofNat 64 (8 + 4 * i)) 8
        (Walk.Pair32.pair8 (stateView s i) (stateView s (i+1))) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      refine (same _ ?_).trans (load_state buf i hi j hj)
      simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
      omega
    · intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact normal _ (by omega)
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  constructor <;> try simp only [baseOf,show (31#5).toNat = 31 from rfl,↓reduceIte]
  · exact pair V 0 (by decide) (fun _ _ => rfl)
  · exact stack
  · exact pair V 2 (by decide) (fun _ _ => rfl)
  · exact stack
  · exact (space.pair 0 (by decide)).1
  · exact (space.pair 0 (by decide)).2
  · exact stack
  · rw [store0]
    exact pair _ 4 (by decide) (fun q h => put_frame _ _ _ q _ (by decide) h)
  · exact stack
  · exact (space.pair 1 (by decide)).1
  · exact (space.pair 1 (by decide)).2
  · exact stack
  · rw [store1,store0]
    refine pair _ 6 (by decide) ?_
    intro q h
    rw [put_frame _ _ _ q _ (by decide) h,put_frame _ _ _ q _ (by decide) h]
  · exact stack
  · exact (space.pair 2 (by decide)).1
  · exact (space.pair 2 (by decide)).2
  · exact stack
  · exact (space.pair 3 (by decide)).1
  · exact (space.pair 3 (by decide)).2
  · exact stack

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.Serialize
end
