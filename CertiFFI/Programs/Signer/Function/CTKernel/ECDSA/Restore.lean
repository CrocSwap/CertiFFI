/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Verify

/-! Common epilogue of both exits. The five register pairs occupy the
last 80 bytes of the 288-byte frame. Registers x26 and x27 pass through. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
open CertiFFI.Card Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

structure Saved (s₀ : State) (v : Walk.Bytes) (p : BitVec 64)
    (r : Vector (BitVec 64) 31) : Prop where
  pair29 : ReadOK s₀ v (p + 208#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 r[29] r[30])
  pair28 : ReadOK s₀ v (p + 224#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 r[28] r[25])
  pair24 : ReadOK s₀ v (p + 240#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 r[24] r[23])
  pair22 : ReadOK s₀ v (p + 256#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 r[22] r[21])
  pair20 : ReadOK s₀ v (p + 272#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 r[20] r[19])

variable {s₀ : State}

theorem Saved.transfer {v w : Walk.Bytes} {p : BitVec 64} {g : Vector (BitVec 64) 31}
    (h : Saved s₀ v p g)
    (mem : ∀ j, 208 ≤ j → j < 288 → w (p + BitVec.ofNat 64 j) = v (p + BitVec.ofNat 64 j)) :
    Saved s₀ w p g := by
  have read {d : BitVec 128} (i : Nat) (lo : 208 ≤ i) (hi : i + 16 ≤ 288)
      (a : ReadOK s₀ v (p + BitVec.ofNat 64 i) 16 d) :
      ReadOK s₀ w (p + BitVec.ofNat 64 i) 16 d := by
    refine ⟨?_,a.normal,a.low⟩
    intro j hj
    refine Eq.trans ?_ (a.bytes j hj)
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact mem _ (by omega) (by omega)
  exact ⟨read 208 (by decide) (by decide) h.pair29,read 224 (by decide) (by decide) h.pair28,
    read 240 (by decide) (by decide) h.pair24,read 256 (by decide) (by decide) h.pair22,
    read 272 (by decide) (by decide) h.pair20⟩

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes) (r : Vector (BitVec 64) 31)

def out := block13_out base g sp fl V r[20] r[19] r[22] r[21] r[24] r[23]
  r[28] r[25] r[29] r[30]

attribute [local simp] b13_g_123 b13_g_124 b13_g_125 b13_g_126 b13_g_127

theorem restored (saved : ∀ i : Fin 31, 26 ≤ i.val → i.val < 28 → g[i.val] = r[i.val])
    (i : Fin 31) (lo : 19 ≤ i.val) : (out base g sp fl V r).g[i.val] = r[i.val] := by
  by_cases mid : 26 ≤ i.val ∧ i.val < 28
  · simp (disch := omega) [out,block13_out,saved i mid.1 mid.2]
  have split : i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 ∨
      i.val = 24 ∨ i.val = 25 ∨ i.val = 28 ∨ i.val = 29 ∨ i.val = 30 := by omega
  rcases split with h|h|h|h|h|h|h|h|h|h <;> simp [out,block13_out,h]
  <;> rfl

theorem stack : (out base g sp fl V r).sp = sp + 288#64 := by
  simp [out,block13_out,b13_sp_128,IsaWitness.Release.Export.KitL1.addSubImmU_val64]
  <;> rfl

theorem retValue : (out base g sp fl V r).g[0] = g[0] := by
  simp [out,block13_out]

theorem exit {E : Env} (ok : stackOK sp 31#5) (saved : Saved s₀ V sp r) :
    Block13Ok E s₀ base g sp fl V r[20] r[19] r[22] r[21] r[24] r[23] r[28] r[25] r[29] r[30] := by
  constructor <;> try simp [baseOf]
  · exact saved.pair20
  · exact ok
  · exact saved.pair22
  · exact ok
  · exact saved.pair24
  · exact ok
  · exact saved.pair28
  · exact ok
  · exact saved.pair29
  · exact ok

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
end
