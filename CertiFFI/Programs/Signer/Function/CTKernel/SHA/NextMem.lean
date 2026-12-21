/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.NextEntry

/-! Preservation of the retry payload, caller saves and state across local writes. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Next
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtRfc6979NextBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {E : Env} {s₀ : State} {c : Call} {t u : StateSnap}

theorem Saved.transfer {v w : Walk.Bytes} {p : BitVec 64} {g : Vector (BitVec 64) 31}
    (h : Saved s₀ v p g)
    (mem : ∀ j, 48 ≤ j → j < 96 → w (p + BitVec.ofNat 64 j) = v (p + BitVec.ofNat 64 j)) :
    Saved s₀ w p g := by
  have read {n : Nat} {d : BitVec (n * 8)} (i : Nat) (lo : 48 ≤ i) (hi : i + n ≤ 96)
      (a : ReadOK s₀ v (p + BitVec.ofNat 64 i) n d) :
      ReadOK s₀ w (p + BitVec.ofNat 64 i) n d := by
    refine ⟨?_,a.normal,a.low⟩
    intro j hj
    refine Eq.trans ?_ (a.bytes j hj)
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact mem _ (by omega) (by omega)
  exact ⟨read 48 (by decide) (by decide) h.pair29,read 64 (by decide) (by decide) h.reg21,
    read 80 (by decide) (by decide) h.pair20⟩

theorem Pair.localStep {k v : Bytes 32} (h : Pair c k v t) (start : Start E c)
    (sp : u.sp = t.sp) (reg : ∀ i : Fin 31, 19 ≤ i.val → i.val < 29 → u.g[i.val] = t.g[i.val])
    (mem : ∀ q, 48 ≤ (q - c.sp).toNat → u.V q = t.V q) :
    Pair c k v u := by
  have far (q : BitVec 64) (out : c.beyond q) : u.V q = t.V q := by
    apply mem
    unfold Call.beyond at out
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat] at out ⊢
    omega
  refine ⟨⟨⟨sp.trans h.sp,(reg 19 (by decide) (by decide)).trans h.src,
    fun i lo hi => (reg i (by omega) hi).trans (h.regs i lo hi),?_,
    fun q out away _ => (far q out).trans (h.outside q out away)⟩,
    (reg 20 (by decide) (by decide)).trans h.dst,
    fun q out away => (far q out).trans (h.outside q out away)⟩,?_,?_⟩
  · apply h.saved.transfer
    intro j lo hi
    apply mem
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · intro i
    exact (far _ (start.sep i.val (by omega))).trans (h.v i)
  · intro i
    refine (far _ ?_).trans (h.k i)
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact start.sep _ (by omega)

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Next
end
