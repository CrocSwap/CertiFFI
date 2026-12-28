/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.NextMAC

/-! The two V updates use the current K. Only the last one initializes the output count. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Next
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtRfc6979NextBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

structure ValueArgs (c : Call) (k v : Bytes 32) (t : StateSnap) : Prop extends Pair c k v t where
  result : t.g[0] = c.src
  key : t.g[1] = c.src + 32#64
  msg : t.g[2] = c.src
  count : (low t.g[3]).toNat = 32

structure Generated (c : Call) (k v : Bytes 32) (t : StateSnap) : Prop extends Pair c k v t where
  count : t.g[21] = 32#64

variable {E : Env} {base : BitVec 64} {c : Call} {t u : StateSnap}

theorem Pair.setup {k v : Bytes 32} (h : Pair c k v t) (sp : u.sp = t.sp) (mem : u.V = t.V)
    (r : ∀ i : Fin 31, 19 ≤ i.val → i.val ≠ 21 → i.val < 29 → u.g[i.val] = t.g[i.val]) :
    Pair c k v u := by
  refine ⟨⟨⟨sp.trans h.sp,(r 19 (by decide) (by decide) (by decide)).trans h.src,
    fun i lo hi => (r i (by omega) (by omega) hi).trans (h.regs i lo hi),?_,?_⟩,
    (r 20 (by decide) (by decide) (by decide)).trans h.dst,?_⟩,?_,?_⟩
  all_goals rw [mem]
  · exact h.saved
  · exact h.frame
  · exact h.outside
  · exact h.v
  · exact h.k

attribute [local simp] block4_out b4_g_23 b4_g_24 b4_g_25 b4_g_26
  block5_out b5_g_28 b5_g_29 b5_g_30 b5_g_31 b5_g_32 LogicalShift.Orr.operands

private theorem movz (x : BitVec 32) :
    MoveWide.moveResult .MoveWideOp_Z 0#2 32#16 x =
      MoveWide.moveResult .MoveWideOp_Z 0#2 32#16 0#32 := rfl

theorem args4 {k v : Bytes 32} (base : BitVec 64) (h : Pair c k v t) :
    ValueArgs c k v (block4_out base t.g t.sp t.fl t.V) := by
  refine ⟨h.setup rfl rfl ?_,?_,?_,?_,?_⟩
  · intro i lo ne hi
    simp (disch := omega)
  · simp (disch := decide) [moveX,read64,h.src]
  · rw [← h.src]
    simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64]
    <;> rfl
  · simp (disch := decide) [moveX,read64,h.src]
  · simp (disch := decide) [IsaWitness.Release.Export.KitL1.moveWideG,Walk.WordResult.read,movz]
    <;> decide +kernel

theorem args5 {k v : Bytes 32} (base : BitVec 64) (h : Pair c k v t) :
    ValueArgs c k v (block5_out base t.g t.sp t.fl t.V) := by
  refine ⟨h.setup rfl rfl ?_,?_,?_,?_,?_⟩
  · intro i lo ne hi
    simp (disch := omega)
  · simp (disch := decide) [moveX,read64,h.src]
  · rw [← h.src]
    simp (disch := decide) [IsaWitness.Release.Export.KitL1.addSubImmU_val64]
    <;> rfl
  · simp (disch := decide) [moveX,read64,h.src]
  · simp (disch := decide) [IsaWitness.Release.Export.KitL1.moveWideG,Walk.WordResult.read,movz]
    <;> decide +kernel

theorem count5 (base : BitVec 64) (t : StateSnap) :
    (block5_out base t.g t.sp t.fl t.V).g[21] = 32#64 := by
  simp (disch := decide) [IsaWitness.Release.Export.KitL1.moveWideG,Walk.WordResult.read,movz]
  <;> decide +kernel

theorem value {k v : Bytes 32} (im : Image E base) (start : Start E c) (eng : Engine E base c)
    (i : Nat) (hi : i+1 < Gen.CtRfc6979Next.count) (site : CallAt E base i)
    (h : ValueArgs c k v t) :
    Contract E (pcAt base i) (pcAt base (i+1)) (atSnap c.s₀ t)
      (holds c.s₀ (Result c t (Hmac.mac k v.val))) := by
  refine mac im start eng i hi site h.toLive (.inl h.result) ?_ ?_ ?_
    (h.count.trans v.property.symm) (.inl v.property)
  · rw [h.result,h.key,h.msg,v.property]
    exact eng.generate
  · rw [h.key]
    exact h.k
  · rw [h.msg]
    exact Seed.segment h.v

theorem updated {k v : Bytes 32} (start : Start E c) (h : ValueArgs c k v t)
    (post : Result c t (Hmac.mac k v.val) u) :
    Pair c k (Hmac.mac k v.val) u := by
  refine ⟨post.toLive,?_,?_⟩
  · have data := post.data
    rw [h.result] at data
    exact data
  · intro j
    refine (post.same _ ?_ ?_).trans (h.k j)
    · rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact start.sep _ (by omega)
    · rw [h.result]
      simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
      omega

theorem second {k v : Bytes 32} (im : Image E base) (start : Start E c) (eng : Engine E base c) :
    Contract E (pcAt base 22) (pcAt base 27) (holds c.s₀ (Pair c k v))
      (holds c.s₀ (Pair c k (Hmac.mac k v.val))) := by
  apply fromHolds
  intro s h
  have pre := args4 base h
  refine Contract.seq (block4 E im.good im.det c.s₀ base s.g s.sp s.fl s.V im.code {}) ?_
  refine Contract.conseq (fun _ p => p) (value im start eng 26 (by decide) eng.second pre) ?_
  rintro _ ⟨w,post,snap⟩
  exact ⟨w,updated start pre post,snap⟩

theorem last {k v : Bytes 32} (im : Image E base) (start : Start E c) (eng : Engine E base c) :
    Contract E (pcAt base 27) (pcAt base 33) (holds c.s₀ (Pair c k v))
      (holds c.s₀ (Generated c k (Hmac.mac k v.val))) := by
  apply fromHolds
  intro s h
  have pre := args5 base h
  refine Contract.seq (block5 E im.good im.det c.s₀ base s.g s.sp s.fl s.V im.code {}) ?_
  refine Contract.conseq (fun _ p => p) (value im start eng 32 (by decide) eng.last pre) ?_
  rintro _ ⟨w,post,snap⟩
  exact ⟨w,⟨updated start pre post,(post.regs' 21 (by decide) (by decide)).trans
    (count5 base s)⟩,snap⟩

theorem generate (im : Image E base) (start : Start E c) (eng : Engine E base c)
    (a : Copy.Access E c.s₀ c.src (c.sp + 15#64) 32)
    (w : WriteOK E c.s₀ (c.sp + 47#64) 1) :
    Contract E (pcAt base 0) (pcAt base 33) (atSnap c.s₀ c.init)
      (holds c.s₀ (Generated c (Hmac.generate c.state).2.k (Hmac.generate c.state).1)) := by
  have h := enter im start
  cases e : c.state.retry
  · simp only [Hmac.generate,e,Bool.false_eq_true,↓reduceIte] at h ⊢
    exact Contract.seq h (last im start eng)
  · simp only [Hmac.generate,e,↓reduceIte] at h ⊢
    exact Contract.seq h (Contract.seq (copy im start a) (Contract.seq (tagged im start w)
      (Contract.seq (first im start eng) (Contract.seq (second im start eng) (last im start eng)))))

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Next
end
