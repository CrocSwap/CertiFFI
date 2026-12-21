/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.EnvelopeCall

/-! Full post-state of the envelope, including all three scrub requirements. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Envelope
open CertiFFI.Card Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaSignEnvelopeBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

open CertiFFI.Programs.Signer.Function.Card.EcdsaSign

structure Post (c : Call) (v : SysSnap) : Prop where
  sp : v.sp = c.init.sp
  regs : ∀ j : Fin 31, 19 ≤ j.val → v.g[j.val] = c.init.g[j.val]
  clear : ∀ i, i < 4096 → v.V (c.bottom + BitVec.ofNat 64 i) = some 0#8
  slot : ∀ i, i < 8 → v.V (c.init.sp - 16#64 + BitVec.ofNat 64 i) = some 0#8
  zero : ∀ j : Fin 31, 1 ≤ j.val → j.val ≤ 18 → v.g[j.val] = 0#64
  flags : v.fl = some 6#4
  dit : v.dit = c.init.dit
  ssbs : v.ssbs = 1#1
  frame : ∀ q, c.outside q → 65 ≤ (q - c.init.g[0]).toNat → v.V q = c.init.V q
  output : ∃ b : Bytes 65, SHA.Buffer v.V c.init.g[0] b ∧ Finish c.es c.a v.g[0] b

def result (base : BitVec 64) (c : Call) (u : StateSnap) :=
  finish base u.g u.sp u.fl 1#1 0#1 u.V c.init.dit c.init.g[29] c.init.g[30]

variable {E : Env} {c : Call} {u : StateSnap} {q : BitVec 64}

theorem top (h : Clean c u) : u.sp + 4096#64 = c.sp := by
  rw [h.sp,Call.bottom,BitVec.sub_add_cancel]

theorem slotAddr (c : Call) : c.sp + 16#64 = c.init.sp - 16#64 := by
  unfold Call.sp
  bv_omega

theorem resultMem (base : BitVec 64) (h : Clean c u) :
    (result base c u).V = erase u.V (c.sp + 16#64) := by
  simp only [result,finish,block3_out,erased,top h]

theorem resultSame (base : BitVec 64) (h : Clean c u) (far : c.outside q) :
    (result base c u).V q = u.V q := by
  rw [resultMem base h]
  have away := outsideTop far
  apply ite_eq_right
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at away ⊢
  omega

theorem post (base : BitVec 64) (a : Start E c) (h : Clean c u) : Post c (result base c u) := by
  have sys := restored base u.g u.sp u.fl 1#1 0#1 u.V c.init.dit c.init.g[29] c.init.g[30]
  have r := preserved base u.g u.sp u.fl 1#1 0#1 u.V c.init.dit c.init.g[29] c.init.g[30]
  refine ⟨?_,?_,?_,?_,zeroed _ _ _ _ _ _ _ _ _ _,flags _ _ _ _ _ _ _ _ _ _,sys.1,sys.2,?_,?_⟩
  · unfold result
    rw [popped,h.sp,Call.bottom,Call.sp]
    bv_omega
  · intro j hj
    by_cases hi : j.val ≤ 28
    · exact (r j (.inr hj) hi).trans (h.regs j hj hi)
    obtain ⟨fp,lr⟩ := pairRestored base u.g u.sp u.fl 1#1 0#1 u.V c.init.dit c.init.g[29] c.init.g[30]
    have ends : j = 29 ∨ j = 30 := by omega
    rcases ends with rfl|rfl
    · exact fp
    · exact lr
  · intro i hi
    rw [resultMem base h]
    unfold erase Walk.patch
    rw [ite_eq_right]
    · exact h.clear i hi
    · unfold Call.bottom
      simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
      omega
  · intro i hi
    rw [resultMem base h,slotAddr]
    apply ite_eq_left
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · intro q far away
    exact (resultSame base h far).trans (h.frame q far away)
  · obtain ⟨b,buf,res⟩ := h.output
    refine ⟨b,?_,?_⟩
    · intro j
      rw [resultSame base h (a.dstSep _ j.isLt)]
      exact buf j
    · rw [show (result base c u).g[0] = u.g[0] from r 0 (.inl rfl) (by decide)]
      exact res

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Envelope
end
