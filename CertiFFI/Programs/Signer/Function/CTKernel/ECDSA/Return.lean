/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Restore

/-! Both exits of sign_inner restore the same stack and return through
the incoming link. The only visible memory changes are the signature
and the 4096-byte stack window reserved by the envelope. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card Walk.OpStep
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

structure Call where
  s₀ : State
  init : StateSnap
  es : EcdsaSpec
  a : Inputs

def Call.sp (c : Call) := c.init.sp - 288#64
def Call.dst (c : Call) := c.init.g[0]
def Call.outside (c : Call) (q : BitVec 64) :=
  4096 ≤ (q - (c.init.sp - 4096#64)).toNat

structure Exit (c : Call) (t : StateSnap) : Prop where
  sp : t.sp = c.sp
  regs : ∀ j : Fin 31, 26 ≤ j.val → j.val < 28 → t.g[j.val] = c.init.g[j.val]
  saved : Saved c.s₀ t.V c.sp c.init.g
  frame : ∀ q, c.outside q → 65 ≤ (q - c.dst).toNat → t.V q = c.init.V q
  output : ∃ b : Bytes 65, SHA.Buffer t.V c.dst b ∧ Finish c.es c.a t.g[0] b

structure Post (c : Call) (t : StateSnap) : Prop where
  sp : t.sp = c.init.sp
  regs : ∀ j : Fin 31, 19 ≤ j.val → t.g[j.val] = c.init.g[j.val]
  frame : ∀ q, c.outside q → 65 ≤ (q - c.dst).toNat → t.V q = c.init.V q
  output : ∃ b : Bytes 65, SHA.Buffer t.V c.dst b ∧ Finish c.es c.a t.g[0] b

variable {E : Env} {base : BitVec 64} {c : Call} {t : StateSnap}

theorem post (base : BitVec 64) (h : Exit c t) :
    Post c (out base t.g t.sp t.fl t.V c.init.g) := by
  refine ⟨(stack _ _ _ _ _ _).trans ?_,
    restored base t.g t.sp t.fl t.V c.init.g h.regs,h.frame,?_⟩
  · rw [h.sp]
    unfold Call.sp
    bv_omega
  · obtain ⟨b,buf,done'⟩ := h.output
    have mem : (out base t.g t.sp t.fl t.V c.init.g).V = t.V := by
      simp only [out,block13_out]
    exact ⟨b, Eq.mp (congrArg (fun v => SHA.Buffer v c.dst b) mem.symm) buf,
      Eq.mp (congrArg (fun x => Finish c.es c.a x b)
        (retValue base t.g t.sp t.fl t.V c.init.g).symm) done'⟩

theorem restore (im : Image E base) (ok : stackOK c.sp 31#5) :
    Contract E (pcAt base 122) (pcAt base 128)
      (holds c.s₀ (Exit c)) (holds c.s₀ (Post c)) := by
  apply fromHolds
  intro v h
  let r := c.init.g
  exact establish (block13 E im.good im.det c.s₀ base v.g v.sp v.fl v.V r[20] r[19] r[22]
    r[21] r[24] r[23] r[28] r[25] r[29] r[30] im.code
    (exit base v.g v.sp v.fl v.V r (by rw [h.sp]; exact ok) (by rw [h.sp]; exact h.saved)))
    (post base h)

theorem resume {w : BitVec 32} (im : Image E base) (ok : stackOK c.sp 31#5)
    (ret : E.code (pcAt base 128) (Gen.CtEcdsaSignInner.words 128))
    (next : E.code c.init.g[30] w) (low : c.init.g[30].toNat < 2 ^ 55) :
    Contract E (pcAt base 122) c.init.g[30] (holds c.s₀ (Exit c)) (holds c.s₀ (Post c)) := by
  rw [show Gen.CtEcdsaSignInner.words 128 = Branch.RET.encode ⟨30#5⟩ by decide +kernel] at ret
  refine Contract.seq (restore im ok) (returnThroughLR im.good im.det ret next low ?_ ?_)
  · exact fun _ h => h.regs 30 (by decide)
  · exact fun _ h => ⟨h.sp,h.regs,h.frame,h.output⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
end
