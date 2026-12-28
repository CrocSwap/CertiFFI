/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitFront

/-! Restore the 240-byte initialization frame without changing memory. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init.Front
open CertiFFI.Card Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtRfc6979InitBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {s₀ : State}

theorem Saved.transfer {v w : Walk.Bytes} {p : BitVec 64} {g : Vector (BitVec 64) 31}
    (h : Saved s₀ v p g)
    (mem : ∀ j, 176 ≤ j → j < 240 → w (p + BitVec.ofNat 64 j) = v (p + BitVec.ofNat 64 j)) :
    Saved s₀ w p g := by
  have read {n : Nat} {d : BitVec (n * 8)} (i : Nat) (lo : 176 ≤ i) (hi : i + n ≤ 240)
      (a : ReadOK s₀ v (p + BitVec.ofNat 64 i) n d) :
      ReadOK s₀ w (p + BitVec.ofNat 64 i) n d := by
    refine ⟨?_,a.normal,a.low⟩
    intro j hj
    refine Eq.trans ?_ (a.bytes j hj)
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact mem _ (by omega) (by omega)
  exact ⟨read 176 (by decide) (by decide) h.pair29,read 192 (by decide) (by decide) h.reg23,
    read 208 (by decide) (by decide) h.pair22,read 224 (by decide) (by decide) h.pair20⟩

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
  (fl : Option (BitVec 4)) (V : Walk.Bytes) (r : Vector (BitVec 64) 31)

def out := block17_out base g sp fl V r[20] r[19] r[23] r[22] r[21] r[29] r[30]

attribute [local simp] b17_g_82 b17_g_83 b17_g_84 b17_g_85

theorem restored (saved : ∀ i : Fin 31, 24 ≤ i.val → i.val < 29 → g[i.val] = r[i.val])
    (i : Fin 31) (lo : 19 ≤ i.val) : (out base g sp fl V r).g[i.val] = r[i.val] := by
  by_cases mid : 24 ≤ i.val ∧ i.val < 29
  · simp (disch := omega) [out,block17_out,saved i mid.1 mid.2]
  have split : i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 ∨
      i.val = 29 ∨ i.val = 30 := by omega
  rcases split with h|h|h|h|h|h|h <;> simp [out,block17_out,h]
  <;> rfl

theorem stack : (out base g sp fl V r).sp = sp + 240#64 := by
  simp [out,block17_out,b17_sp_86,IsaWitness.Release.Export.KitL1.addSubImmU_val64]
  <;> rfl

theorem exit {E : Env} (ok : Slots E s₀ sp) (saved : Saved s₀ V sp r) :
    Block17Ok E s₀ base g sp fl V r[20] r[19] r[23] r[22] r[21] r[29] r[30] := by
  constructor <;> try simp [baseOf]
  · exact saved.pair20
  · exact ok.stack
  · exact saved.reg23
  · exact ok.align
  · exact ok.stack
  · exact saved.pair22
  · exact ok.stack
  · exact saved.pair29
  · exact ok.stack

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init.Front
end
