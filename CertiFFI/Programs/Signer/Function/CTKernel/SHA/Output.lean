/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtSha256CompressBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Setup
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Native
public import CertiFFI.Card.Walk.Compare
public import CertiFFI.Card.Walk.WordResult

/-! Feed-forward and output stores in the generated compression block. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Output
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
  (fl : Option (BitVec 4)) (V : Walk.Bytes) (r : Vector (BitVec 64) 31)

attribute [local simp] b6_g_83 b6_g_84 b6_g_86 b6_g_87 b6_g_89 b6_g_90
  b6_g_91 b6_g_93 b6_g_94 b6_g_95 b6_g_96

def out := block6_out base g sp fl V r[20] r[19] r[22] r[21] r[29] r[23]

def result := addInitial (Rounds.finalWords g) (Rounds.saved g)

def put (v : Walk.Bytes) (addr : BitVec 64) (x : Lanes) (i : Nat) :=
  Walk.patch v (addr + BitVec.ofNat 64 (4 * i)) 8
    (fun j => (Walk.WordPrefix.pair (x.view i) (x.view (i+1))).extractLsb' (8 * j) 8)

private theorem pair (u : Vector (BitVec 64) 31) :
    IsaWitness.Release.Export.KitStp.stpLEW (IsaWitness.Forms.Impl.LdstKit.storeData 32 8#5 (IsaWitness.Release.Export.KitL1.onGpr u))
      (IsaWitness.Forms.Impl.LdstKit.storeData 32 9#5 (IsaWitness.Release.Export.KitL1.onGpr u)) =
      Walk.WordPrefix.pair (low u[8]) (low u[9]) := by
  rfl

theorem store0 :
    b6_V_85 base g sp fl V r[20] r[19] r[22] r[21] r[29] r[23] =
      put V g[0] (result g) 0 := by
  simp (disch := decide) [b6_V_85, pair, baseOf, read64, add32, read, put, -BitVec.add_zero]
  <;> rfl

theorem store1 :
    b6_V_88 base g sp fl V r[20] r[19] r[22] r[21] r[29] r[23] =
      put (b6_V_85 base g sp fl V r[20] r[19] r[22] r[21] r[29] r[23]) g[0] (result g) 2 := by
  simp (disch := decide) [b6_V_88, pair, baseOf, read64, add32, read, put]
  <;> rfl

theorem store2 :
    b6_V_92 base g sp fl V r[20] r[19] r[22] r[21] r[29] r[23] =
      put (b6_V_88 base g sp fl V r[20] r[19] r[22] r[21] r[29] r[23]) g[0] (result g) 4 := by
  simp (disch := decide) [b6_V_92, pair, baseOf, read64, add32, read, put]
  <;> rfl

theorem store3 :
    b6_V_97 base g sp fl V r[20] r[19] r[22] r[21] r[29] r[23] =
      put (b6_V_92 base g sp fl V r[20] r[19] r[22] r[21] r[29] r[23]) g[0] (result g) 6 := by
  simp (disch := decide) [b6_V_97, pair, baseOf, read64, add32, read, put]
  <;> rfl

theorem stored :
    Walk.WordPrefix (out base g sp fl V r).V g[0] 8 (result g).view := by
  unfold out block6_out
  dsimp only
  rw [store3, store2, store1, store0]
  have a := Walk.WordPrefix.empty V g[0] (result g).view
  exact (((a.snocPair (by decide)).snocPair (by decide)).snocPair (by decide)).snocPair (by decide)

theorem native (s : Sha256State) (msg : Bytes 64)
    (h : result g = lanes (Sha.compress s msg)) :
    Buffer (out base g sp fl V r).V g[0] (Sha.nativeState (Sha.compress s msg)) := by
  have words := stored base g sp fl V r
  rw [h, lanes_view] at words
  exact native_iff.mpr words

theorem restore :
    let t := out base g sp fl V r
    t.sp = sp + 304#64 ∧ t.g[19] = r[19] ∧ t.g[20] = r[20] ∧ t.g[21] = r[21] ∧
    t.g[22] = r[22] ∧ t.g[23] = r[23] ∧ t.g[29] = r[29] := by
  simp [out, block6_out, b6_sp_98]
  rw [IsaWitness.Release.Export.KitL1.addSubImmU_val64 _ _ _ rfl]
  rfl

theorem untouched (i : Fin 31) (hi : 24 ≤ i.val) (ne : i.val ≠ 29) :
    (out base g sp fl V r).g[i.val] = g[i.val] := by
  simp (disch := omega) [out, block6_out, Vector.getElem_setIfInBounds_ne]

theorem put_frame (x : Lanes) (addr q : BitVec 64) (i : Nat) (hi : i ≤ 6)
    (outside : 32 ≤ (q - addr).toNat) : put V addr x i q = V q := by
  apply ite_eq_right
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at outside ⊢
  omega

theorem frame (q : BitVec 64) (outside : 32 ≤ (q - g[0]).toNat) :
    (out base g sp fl V r).V q = V q := by
  change b6_V_97 base g sp fl V r[20] r[19] r[22] r[21] r[29] r[23] q = _
  rw [store3, store2, store1, store0]
  repeat rw [put_frame _ _ _ q _ (by decide) outside]

open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Std.UserView

structure Saved (s₀ : State) (V : Walk.Bytes) (sp : BitVec 64)
    (r : Vector (BitVec 64) 31) : Prop where
  top : ReadOK s₀ V (sp + 288#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 r[20] r[19])
  mid : ReadOK s₀ V (sp + 272#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 r[22] r[21])
  bot : ReadOK s₀ V (sp + 256#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 r[29] r[23])

theorem Saved.transfer {s₀ : State} {v v' : Walk.Bytes} {p : BitVec 64}
    {u : Vector (BitVec 64) 31} (h : Saved s₀ v p u)
    (same : ∀ q, 256 ≤ (q - p).toNat → (q - p).toNat < 304 → v' q = v q) :
    Saved s₀ v' p u := by
  have transfer (i : Nat) (hi : 256 ≤ i) (last : i ≤ 288) (d : BitVec 128)
      (hr : ReadOK s₀ v (p + BitVec.ofNat 64 i) 16 d) :
      ReadOK s₀ v' (p + BitVec.ofNat 64 i) 16 d := by
    refine ⟨?_, hr.normal, hr.low⟩
    intro j hj
    rw [same, hr.bytes _ hj] <;>
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  exact ⟨transfer 288 (by decide) (by decide) _ h.top,
    transfer 272 (by decide) (by decide) _ h.mid,
    transfer 256 (by decide) (by decide) _ h.bot⟩

theorem access (E : Env) (s₀ : State) (save : Saved s₀ V sp r) (ok : stackOK sp 31#5)
    (sep : ∀ q, 256 ≤ (q - sp).toNat → (q - sp).toNat < 304 → 32 ≤ (q - g[0]).toNat)
    (wr : ∀ i, i < 4 → WriteNormalOK E s₀ (g[0] + BitVec.ofNat 64 (8 * i)) 8)
    (al : ∀ i, i < 4 → Mem.Store.isAligned (g[0] + BitVec.ofNat 64 (8 * i)) 4 = true) :
    Block6Ok E s₀ base g sp fl V r[20] r[19] r[22] r[21] r[29] r[23] := by
  have two : Saved s₀ (b6_V_88 base g sp fl V r[20] r[19] r[22] r[21] r[29] r[23]) sp r := by
    apply save.transfer
    intro q lo hi
    rw [store1, store0]
    repeat rw [put_frame _ _ _ q _ (by decide) (sep q lo hi)]
  have three : Saved s₀ (b6_V_92 base g sp fl V r[20] r[19] r[22] r[21] r[29] r[23]) sp r := by
    apply two.transfer
    intro q lo hi
    rw [store2, put_frame _ _ _ q _ (by decide) (sep q lo hi)]
  constructor <;> first | exact ok | simp (disch := decide) [baseOf, read64]
  · exact wr 0 (by decide)
  · exact al 0 (by decide)
  · exact wr 1 (by decide)
  · exact al 1 (by decide)
  · exact two.top
  · exact wr 2 (by decide)
  · exact al 2 (by decide)
  · exact three.mid
  · exact three.bot
  · exact wr 3 (by decide)
  · exact al 3 (by decide)

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Output
end
