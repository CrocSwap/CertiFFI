/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Permissions
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.NextPost
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaAttemptBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaVerifyKeyBlocks

/-! Bridge from the two ECDSA bodies, stopping at RET, to the inner
loop. Each body receives its actual arguments and access permissions
after BL and must restore the incoming link. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace A
def start (base : BitVec 64) := Gen.CtEcdsaAttemptBlocks.pcAt base 0
def finish (base : BitVec 64) := Gen.CtEcdsaAttemptBlocks.pcAt base 119
end A

namespace V
def start (base : BitVec 64) := Gen.CtEcdsaVerifyKeyBlocks.pcAt base 0
def finish (base : BitVec 64) := Gen.CtEcdsaVerifyKeyBlocks.pcAt base 100
end V

structure BeforeRet (v : StateSnap) (post : StateSnap → Prop) (u : StateSnap) : Prop where
  lr : u.g[30] = v.g[30]
  result : post u

structure Bodies (E : Env) (base : BitVec 64) (c : Call) : Prop where
  attempt : ∀ b v, AttemptArgs c b v → AttemptAccess E c.s₀ v →
    Contract E (A.start base) (A.finish base) (atSnap c.s₀ v)
      (holds c.s₀ (BeforeRet v (AttemptPost c.es c.a b v)))
  verify : ∀ b v, VerifyArgs c b v → VerifyAccess E c.s₀ v →
    Contract E (V.start base) (V.finish base) (atSnap c.s₀ v)
      (holds c.s₀ (BeforeRet v (VerifyPost c.es c.a b v)))

structure Links (E : Env) (base : BitVec 64) : Prop where
  attempt : ∃ imm, Link E (pcAt base 35) (A.start base) imm
  attemptEntry : E.code (A.start base) (Gen.CtEcdsaAttempt.words 0)
  attemptLow : (A.start base).toNat < 2^55
  attemptRet : E.code (A.finish base) (Gen.CtEcdsaAttempt.words 119)
  verify : ∃ imm, Link E (pcAt base 113) (V.start base) imm
  verifyEntry : E.code (V.start base) (Gen.CtEcdsaVerifyKey.words 0)
  verifyLow : (V.start base).toNat < 2^55
  verifyRet : E.code (V.finish base) (Gen.CtEcdsaVerifyKey.words 100)

variable {E : Env} {base : BitVec 64} {c : Call} {t : StateSnap}

theorem AttemptArgs.link {b : Bytes 32} (h : AttemptArgs c b t) (pc : BitVec 64) :
    AttemptArgs c b (linked pc t) := by
  constructor <;> simp [linked]
  · exact h.sp
  · exact h.dst
  · exact h.key
  · exact h.msg
  · exact h.src
  · exact h.skBytes
  · exact h.msgBytes
  · exact h.nonceBytes
  · simpa using h.keySep
  · simpa using h.msgSep
  · simpa using h.nonceSep
  · exact h.dstSep
  · exact h.frame

theorem VerifyArgs.link {b : Bytes 64} (h : VerifyArgs c b t) (pc : BitVec 64) :
    VerifyArgs c b (linked pc t) := by
  constructor <;> simp [linked]
  · exact h.sp
  · exact h.key
  · exact h.msg
  · exact h.ptr
  · exact h.skBytes
  · exact h.msgBytes
  · exact h.sigBytes
  · exact h.keySep
  · exact h.msgSep
  · exact h.sigSep
  · exact h.frame

theorem through {pc start finish : BitVec 64} {w z : BitVec 32} {imm : BitVec 26}
    {s₀ : State} {P Q : StateSnap → Prop}
    (good : E.Safe) (det : CodeDet E.code) (bl : Link E pc start imm)
    (target : E.code start w) (low : start.toNat < 2^55)
    (ret : E.code finish (Branch.RET.encode ⟨30#5⟩))
    (resume : E.code (pc + 4#64) z) (small : (pc + 4#64).toNat < 2^55)
    (body : Contract E start finish (atSnap s₀ (linked pc t))
      (holds s₀ (BeforeRet (linked pc t) P)))
    (post : ∀ u, P u → Q u)
    (forget : ∀ u, P u → P {u with fl := none}) :
    Contract E pc (pc + 4#64) (atSnap s₀ t) (holds s₀ Q) := by
  apply Walk.OpStep.call good det bl target low
  refine Contract.seq body (Contract.conseq (fun _ p => p)
    (returnThroughLR (P := BeforeRet (linked pc t) P) good det ret resume small ?_ ?_) ?_)
  · intro u h
    rw [h.lr]; simp [linked]
  · exact fun u h => ⟨h.lr,forget u h.result⟩
  · rintro z ⟨u,h,hu⟩
    exact ⟨u,post u h.result,hu⟩

theorem composed (im : Image E base) (p : Permissions E c) (l : Links E base)
    (bodies : Bodies E base c) : Sites E base c := by
  constructor
  · intro nonce v h
    obtain ⟨imm,bl⟩ := l.attempt
    have args := h.link (pcAt base 35)
    have body := bodies.attempt nonce _ args (p.attempt args)
    have ret := l.attemptRet
    rw [show Gen.CtEcdsaAttempt.words 119 = Branch.RET.encode ⟨30#5⟩ by decide +kernel] at ret
    have addr : pcAt base 35 + 4#64 = pcAt base 36 := by unfold pcAt; bv_omega
    have resume := im.code.1 36 (by decide +kernel)
    have low := im.low 36 (by decide)
    rw [← addr] at resume low
    refine through im.good im.det bl l.attemptEntry l.attemptLow ret resume low body ?_ ?_
    · intro u r
      refine ⟨⟨r.sp,?_⟩,?_,?_⟩
      · intro j lo hi
        simpa (disch := omega) [linked] using r.regs j lo hi
      · simpa [linked] using r.frame
      · simpa [linked] using r.result
    · exact fun _ r => ⟨⟨r.sp,r.regs⟩,r.frame,r.result⟩
  · intro sig v h
    obtain ⟨imm,bl⟩ := l.verify
    have args := h.link (pcAt base 113)
    have body := bodies.verify sig _ args (p.verify args)
    have ret := l.verifyRet
    rw [show Gen.CtEcdsaVerifyKey.words 100 = Branch.RET.encode ⟨30#5⟩ by decide +kernel] at ret
    have addr : pcAt base 113 + 4#64 = pcAt base 114 := by unfold pcAt; bv_omega
    have resume := im.code.1 114 (by decide +kernel)
    have low := im.low 114 (by decide)
    rw [← addr] at resume low
    refine through im.good im.det bl l.verifyEntry l.verifyLow ret resume low body ?_ ?_
    · intro u r
      refine ⟨⟨r.sp,?_⟩,r.frame,r.result⟩
      intro j lo hi
      simpa (disch := omega) [linked] using r.regs j lo hi
    · exact fun _ r => ⟨⟨r.sp,r.regs⟩,r.frame,r.result⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
end
