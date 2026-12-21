/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Invariants

/-! Memory permissions for each block from the initial call and live frame. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Compression
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card
open Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open Gen.CtSha256CompressBlocks
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Std.UserView

variable {E : Env} {base : BitVec 64} {c : Call} {g : Vector (BitVec 64) 31}
  {sp : BitVec 64} {fl : Option (BitVec 4)} {V : Walk.Bytes}

theorem Live.slots (hr : Requirements E base c) (h : Live c ⟨g,sp,fl,V⟩) :
    Expansion.Slots E c.s₀ sp := by
  rw [show sp = c.stack from h.sp]
  exact hr.slots

theorem loadAccess (hr : Requirements E base c) (i : Fin 16) (h : Loading c i.val ⟨g,sp,fl,V⟩) :
    Block1Ok E c.s₀ base g sp fl V (inputLE c.msg i) := by
  have slots := h.1.slots hr
  refine Input.access _ _ _ _ _ _ _ _ _ i h.2 ?_ hr.srcNormal hr.srcLow
    (slots.write i (by omega)) (slots.aligned i (by omega))
  intro j hj
  exact (h.1.outside _ (hr.srcSep j hj)).trans (hr.input ⟨j,hj⟩)

theorem loadedAccess (hr : Requirements E base c) (h : Loading c 16 ⟨g,sp,fl,V⟩) :
    Block2Ok E c.s₀ base g sp fl V (scheduleView c.msg 0) := by
  refine Expansion.initialAccess _ _ _ _ _ (h.1.slots hr) h.2.words ?_
  rw [show sp = c.stack from h.1.sp]
  exact hr.saves.stack

theorem setupAccess (hr : Requirements E base c) (h : ExpandingWords c 48 ⟨g,sp,fl,V⟩) :
    let x := lanes c.state
    Block4Ok E c.s₀ base g sp fl V x.a x.b x.c x.d x.e x.f x.g x.h := by
  refine Setup.access _ _ _ _ _ _ _ _ ?_ ?_ ?_
  all_goals rw [show g[0] = c.dst from h.1.dst]
  · exact fun i => (h.1.outside _ (hr.dstSep _ i.isLt)).trans (hr.native i)
  · exact hr.dstNormal
  · exact hr.dstLow

theorem roundAccess (hr : Requirements E base c) (n : Nat) (hn : n < 64)
    (h : Running c n ⟨g,sp,fl,V⟩) :
    Block5Ok E c.s₀ base g sp fl V (c.keys n) (scheduleView c.msg n) := by
  refine Rounds.access _ _ _ _ _ _ _ _ _ _ _ _ (h.1.slots hr) hn h.2 ?_ (hr.keyAlign n hn)
  have read := hr.keyRead n hn
  refine ⟨?_, read.normal, read.low⟩
  intro j hj
  refine (h.1.outside _ ?_).trans (read.bytes j hj)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hr.keySep _ (by omega)

theorem tailAccess (hr : Requirements E base c) (h : Finished c ⟨g,sp,fl,V⟩) :
    let r := c.init.g
    Block6Ok E c.s₀ base g sp fl V r[20] r[19] r[22] r[21] r[29] r[23] := by
  have stk : sp = c.stack := h.1.sp
  have dst : g[0] = c.dst := h.1.dst
  refine Output.access _ _ _ _ _ _ _ _ h.1.saved ?_ ?_ ?_ ?_
  · rw [stk]
    exact hr.saves.stack
  · intro q _ hi
    rw [dst]
    rw [stk] at hi
    apply Nat.le_of_not_lt
    intro bad
    have hq := hr.dstSep (q - c.dst).toNat (by omega)
    have eq : c.dst + BitVec.ofNat 64 (q - c.dst).toNat = q := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [eq] at hq
    exact Nat.not_le.mpr hi hq
  · rw [dst]
    intro i hi
    refine ⟨hr.dstWrite i hi, ?_⟩
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hr.dstNormal _ (by omega)
  · rw [dst]
    exact hr.dstAlign

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Compression
end
