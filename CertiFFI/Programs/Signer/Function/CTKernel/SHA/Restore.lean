/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Serialize
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Front
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtHmacSha256Blocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Digest
public import CertiFFI.Card.Walk.UnsignedField
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Invariants

/-! Final HMAC digest stores and restoration of the caller registers. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.Restore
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

  (r : Vector (BitVec 64) 31)

open Serialize (put put_frame pair9 pair10 pair11)

def out := block23_out base g sp fl V (w 0) (w 1) (w 2) (w 3) r[22] r[21]
    (w 4) (w 5) r[24] r[23] r[26] r[25] (w 6) (w 7) r[28] r[27] r[29] r[30] r[20] r[19]

attribute [local simp] b23_g_185 b23_g_186 b23_g_187 b23_g_188 b23_g_189 b23_g_191 b23_g_192
  b23_g_193 b23_g_195 b23_g_196 b23_g_197 b23_g_198 b23_g_199 b23_g_201 b23_g_202
  b23_g_203 b23_g_204 b23_g_206

theorem store0 :
    b23_V_190 base g sp fl V (w 0) (w 1) (w 2) (w 3) r[22] r[21]
    (w 4) (w 5) r[24] r[23] r[26] r[25] (w 6) (w 7) r[28] r[27] r[29] r[30] r[20] r[19] =
      put (V) g[19] w 0 := by
  simp (disch := decide) [b23_V_190,pair9,baseOf,read64,Walk.revWord_value,read,low_zeroExtend,
    low_widen,put,-BitVec.add_zero]
  <;> rfl

theorem store1 :
    b23_V_194 base g sp fl V (w 0) (w 1) (w 2) (w 3) r[22] r[21]
    (w 4) (w 5) r[24] r[23] r[26] r[25] (w 6) (w 7) r[28] r[27] r[29] r[30] r[20] r[19] =
      put (b23_V_190 base g sp fl V (w 0) (w 1) (w 2) (w 3) r[22] r[21]
    (w 4) (w 5) r[24] r[23] r[26] r[25] (w 6) (w 7) r[28] r[27] r[29] r[30] r[20] r[19]) g[19] w 2 := by
  simp (disch := decide) [b23_V_194,pair11,baseOf,read64,Walk.revWord_value,read,low_zeroExtend,
    low_widen,put]
  <;> rfl

theorem store2 :
    b23_V_200 base g sp fl V (w 0) (w 1) (w 2) (w 3) r[22] r[21]
    (w 4) (w 5) r[24] r[23] r[26] r[25] (w 6) (w 7) r[28] r[27] r[29] r[30] r[20] r[19] =
      put (b23_V_194 base g sp fl V (w 0) (w 1) (w 2) (w 3) r[22] r[21]
    (w 4) (w 5) r[24] r[23] r[26] r[25] (w 6) (w 7) r[28] r[27] r[29] r[30] r[20] r[19]) g[19] w 4 := by
  simp (disch := decide) [b23_V_200,pair10,baseOf,read64,Walk.revWord_value,read,low_zeroExtend,
    low_widen,put]
  <;> rfl

theorem store3 :
    b23_V_205 base g sp fl V (w 0) (w 1) (w 2) (w 3) r[22] r[21]
    (w 4) (w 5) r[24] r[23] r[26] r[25] (w 6) (w 7) r[28] r[27] r[29] r[30] r[20] r[19] =
      put (b23_V_200 base g sp fl V (w 0) (w 1) (w 2) (w 3) r[22] r[21]
    (w 4) (w 5) r[24] r[23] r[26] r[25] (w 6) (w 7) r[28] r[27] r[29] r[30] r[20] r[19]) g[19] w 6 := by
  simp (disch := decide) [b23_V_205,pair9,baseOf,read64,Walk.revWord_value,read,low_zeroExtend,
    low_widen,put]
  <;> rfl

theorem stored (s : Sha256State) :
    Walk.WordPrefix (out base g sp fl V (stateView s) r).V g[19] 8 (digestWords s) := by
  unfold out block23_out
  dsimp only
  rw [store3,store2,store1,store0]
  have a := Walk.WordPrefix.empty V g[19] (digestWords s)
  exact (((a.snocPair (by decide)).snocPair (by decide)).snocPair (by decide)).snocPair (by decide)

theorem frame (q : BitVec 64) (outside : 32 ≤ (q - g[19]).toNat) :
    (out base g sp fl V w r).V q = V q := by
  change b23_V_205 base g sp fl V (w 0) (w 1) (w 2) (w 3) r[22] r[21]
    (w 4) (w 5) r[24] r[23] r[26] r[25] (w 6) (w 7) r[28] r[27] r[29] r[30] r[20] r[19] q = _
  rw [store3,store2,store1,store0]
  repeat rw [put_frame _ _ _ q _ (by decide) outside]

theorem regs (i : Fin 31) (lo : 19 ≤ i.val) :
    (out base g sp fl V w r).g[i.val] = r[i.val] := by
  have split : i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 ∨ i.val = 24 ∨ i.val = 25 ∨ i.val = 26 ∨ i.val = 27 ∨ i.val = 28 ∨ i.val = 29 ∨ i.val = 30 := by omega
  rcases split with h|h|h|h|h|h|h|h|h|h|h|h <;> simp [out,block23_out,h]

theorem stack : (out base g sp fl V w r).sp = sp + 304#64 := by
  simp [out,block23_out,b23_sp_207,IsaWitness.Release.Export.KitL1.addSubImmU_val64]
  <;> rfl

structure Space (E : Env) (s₀ : State) (sp dst : BitVec 64) : Prop where
  write : ∀ i, i < 4 → WriteNormalOK E s₀ (dst + BitVec.ofNat 64 (8 * i)) 8 ∧
    Mem.Store.isAligned (dst + BitVec.ofNat 64 (8 * i)) 4 = true
  apart : ∀ i, i < 304 → 32 ≤ (sp + BitVec.ofNat 64 i - dst).toNat

theorem access {E : Env} {s₀ : State} {s : Sha256State}
    (ok : stackOK sp 31#5) (space : Space E s₀ sp g[19]) (save : Front.Saved s₀ V sp r)
    (buf : Buffer V (sp + 8#64) (Sha.nativeState s))
    (normal : Compression.Normal s₀ (sp + 8#64) 32)
    (bound : (sp + 8#64).toNat + 32 ≤ 2 ^ 55) :
    let x := stateView s
    Block23Ok E s₀ base g sp fl V (x 0) (x 1) (x 2) (x 3) r[22] r[21]
    (x 4) (x 5) r[24] r[23] r[26] r[25] (x 6) (x 7) r[28] r[27] r[29] r[30] r[20] r[19] := by
  have pair (i : Nat) (hi : i+1 < 8) :
      ReadOK s₀ V (sp + BitVec.ofNat 64 (8 + 4 * i)) 8
        (Walk.Pair32.pair8 (stateView s i) (stateView s (i+1))) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    refine ⟨load_state buf i hi,?_,?_⟩
    · intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact normal _ (by omega)
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  have preserve {n : Nat} {d : BitVec (n * 8)} (v : Walk.Bytes) (k : Nat) (lo : k + n ≤ 304)
      (h : ReadOK s₀ V (sp + BitVec.ofNat 64 k) n d)
      (same : ∀ q, 32 ≤ (q - g[19]).toNat → v q = V q) :
      ReadOK s₀ v (sp + BitVec.ofNat 64 k) n d := by
    refine ⟨?_,h.normal,h.low⟩
    intro j hj
    refine (same _ ?_).trans (h.bytes j hj)
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact space.apart _ (by omega)
  constructor <;> try simp (disch := decide) [baseOf,read64]
  · exact pair 0 (by decide)
  · exact ok
  · exact pair 2 (by decide)
  · exact ok
  · exact save.pair22
  · exact ok
  · exact (space.write 0 (by decide)).1
  · exact (space.write 0 (by decide)).2
  · rw [store0]
    refine preserve _ 24 (by decide) (pair 4 (by decide)) ?_
    intro q away
    repeat rw [put_frame _ _ _ q _ (by decide) away]
  · exact ok
  · exact (space.write 1 (by decide)).1
  · exact (space.write 1 (by decide)).2
  · rw [store1,store0]
    refine preserve _ 256 (by decide) save.pair24 ?_
    intro q away
    repeat rw [put_frame _ _ _ q _ (by decide) away]
  · exact ok
  · rw [store1,store0]
    refine preserve _ 240 (by decide) save.pair26 ?_
    intro q away
    repeat rw [put_frame _ _ _ q _ (by decide) away]
  · exact ok
  · rw [store1,store0]
    refine preserve _ 32 (by decide) (pair 6 (by decide)) ?_
    intro q away
    repeat rw [put_frame _ _ _ q _ (by decide) away]
  · exact ok
  · exact (space.write 2 (by decide)).1
  · exact (space.write 2 (by decide)).2
  · rw [store2,store1,store0]
    refine preserve _ 224 (by decide) save.pair28 ?_
    intro q away
    repeat rw [put_frame _ _ _ q _ (by decide) away]
  · exact ok
  · rw [store2,store1,store0]
    refine preserve _ 208 (by decide) save.pair29 ?_
    intro q away
    repeat rw [put_frame _ _ _ q _ (by decide) away]
  · exact ok
  · exact (space.write 3 (by decide)).1
  · exact (space.write 3 (by decide)).2
  · rw [store3,store2,store1,store0]
    refine preserve _ 288 (by decide) save.pair20 ?_
    intro q away
    repeat rw [put_frame _ _ _ q _ (by decide) away]
  · exact ok

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.Restore
end
