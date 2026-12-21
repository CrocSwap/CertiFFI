/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitFill
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtRfc6979InitRegion
public import CertiFFI.Card.Walk.Snapshot

/-! Initialization writes all 32 bytes of both state halves, leaving retry for the next block. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtRfc6979InitBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region Walk.RegionLoop
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

structure Image (E : Env) (base : BitVec 64) : Prop where
  good : E.Safe
  det : CodeDet E.code
  code : CodeAt E base
  low : ∀ i, i < Gen.CtRfc6979Init.count → (pcAt base i).toNat < 2 ^ 55

variable {E : Env} {base : BitVec 64}

theorem Image.target (im : Image E base) (j : Nat) (hj : j < Gen.CtRfc6979Init.count)
    {i : Nat} {imm : BitVec 19}
    (off : Walk.Table.destination (BitVec.ofNat 64 (4 * i)) imm =
      BitVec.ofNat 64 (4 * j)) :
    (Walk.Table.destination (pcAt base i) imm).toNat < 2 ^ 55 := by
  unfold pcAt
  rw [bcond_taken_eq _ _ _ _ _ off]
  exact im.low j hj

namespace Fill

structure Progress (init : StateSnap) (n : Nat) (t : StateSnap) : Prop where
  sp : t.sp = init.sp
  reg : ∀ i : Fin 31, 19 ≤ i.val → t.g[i.val] = init.g[i.val]
  count : t.g[8] = BitVec.ofNat 64 n
  one : t.g[9] = 1#64
  v : ∀ j, j < n → t.V (init.g[19] + BitVec.ofNat 64 j) = some 1#8
  k : ∀ j, j < n → t.V (init.g[19] + 32#64 + BitVec.ofNat 64 j) = some 0#8
  frame : ∀ q, 64 ≤ (q - init.g[19]).toNat → t.V q = init.V q

variable {init t : StateSnap} {n : Nat} {s₀ : State}

theorem start (base : BitVec 64) (t : StateSnap) :
    Progress t 0 (block7_out base t.g t.sp t.fl t.V) :=
  ⟨rfl,fun i lo => (saved base t.g t.sp t.fl t.V i lo).1,
    (setup base t.g t.sp t.fl t.V).1,(setup base t.g t.sp t.fl t.V).2,
    fun _ h => False.elim (by omega),fun _ h => False.elim (by omega),fun _ _ => rfl⟩

theorem step (base : BitVec 64) (h : Progress init n t) (hi : n < 32) :
    Progress init (n+1) (block8_out base t.g t.sp t.fl t.V) := by
  have addr : t.g[19] + t.g[8] = init.g[19] + BitVec.ofNat 64 n := by
    rw [h.count,show t.g[19] = init.g[19] from h.reg 19 (by decide)]
  have mem := stores base t.g t.sp t.fl t.V h.one
  rw [addr,BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 n),← BitVec.add_assoc] at mem
  obtain ⟨cnt,one⟩ := index base t.g t.sp t.fl t.V
  refine ⟨h.sp,fun i lo => (saved base t.g t.sp t.fl t.V i lo).2.trans (h.reg i lo),
    ?_,one.trans h.one,?_,?_,?_⟩
  · rw [cnt,h.count,BitVec.ofNat_add]
  · intro j hj
    rw [mem,Copy.put_other _ _ (by bv_omega)]
    by_cases e : j = n
    · rw [e,Copy.put_same]
    · rw [Copy.put_other _ _ (by bv_omega)]
      exact h.v j (by omega)
  · intro j hj
    rw [mem]
    by_cases e : j = n
    · rw [e,Copy.put_same]
    · rw [Copy.put_other _ _ (by bv_omega),Copy.put_other _ _ (by bv_omega)]
      exact h.k j (by omega)
  · intro q far
    rw [mem,Copy.put_other _ _ ?_,Copy.put_other _ _ ?_]
    · exact h.frame q far
    all_goals
      intro e
      rw [e] at far
      simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at far
      omega

theorem ok (base : BitVec 64) (h : Progress init n t) (hi : n < 32)
    (wr : ∀ i, i < 64 → WriteOK E s₀ (init.g[19] + BitVec.ofNat 64 i) 1) :
    Block8Ok E s₀ base t.g t.sp t.fl t.V := by
  apply access
  · rw [show t.g[19] = init.g[19] from h.reg 19 (by decide),h.count]
    exact wr n (by omega)
  · rw [show t.g[19] = init.g[19] from h.reg 19 (by decide),h.count,BitVec.add_assoc,← BitVec.ofNat_add]
    exact wr _ (by omega)

theorem contract (im : Image E base)
    (wr : ∀ i, i < 64 → WriteOK E s₀ (init.g[19] + BitVec.ofNat 64 i) 1) :
    Contract E (pcAt base 31) (pcAt base 39) (atSnap s₀ init) (holds s₀ (Progress init 32)) := by
  refine Contract.seq (establish (block7 E im.good im.det s₀ base _ _ _ _ im.code {})
    (start base init)) ?_
  refine contract_dowhile E (pcAt base 33) (pcAt base 39)
    (fun k => holds s₀ (Progress init (31-k))) _ 31 ?_ ?_
  · intro k hk
    apply fromHolds
    intro v h
    have count := h.count
    rw [show 31-k = 31-(k+1)+1 by omega]
    refine establish (block8_taken E im.good im.det s₀ base v.g v.sp v.fl v.V im.code
      (ok base h (by omega) wr) (im.target 33 (by decide) (by decide +kernel)) ?_)
      (step base h (by omega))
    refine (branch base v.g v.sp v.fl v.V (k+1) ?_).trans (by simp)
    rw [count,BitVec.toNat_ofNat]
    omega
  · apply fromHolds
    intro v h
    refine establish (block8_fall E im.good im.det s₀ base v.g v.sp v.fl v.V im.code
      (ok base h (by decide) wr) (im.target 33 (by decide) (by decide +kernel)) ?_)
      (step base h (by decide))
    exact branch base v.g v.sp v.fl v.V 0 (by rw [h.count]; rfl)

end Fill
end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
end
