/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptTag
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open CertiFFI.Math.Limbs4 Scalar.Math Walk.CalleeFrame

variable {E : Env} {s : State} {v t u : StateSnap} {sp : BitVec 64} {base : BitVec 64}

open V (Reads Written writeResult Octets part source)
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
variable {sc : BitVec 64}

open EC FE CertiFFI.Math.WeierstrassJac
open V (Curve TableView Effect Affine encoded transfer)

variable {d k m : Octets} {i n : Nat} {a : GeVal}

open EC.Secp256k1Table


def Tagged (c : Call) (nonce : Bytes 32) (v u : StateSnap) : Prop :=
  AttemptPost c.es c.a nonce v u ∧
  ∃ res : Bytes 66, SHA.Buffer u.V v.g[0] res ∧ res.val.get! 0 = 1

variable {c : Call} {nonce : Bytes 32} {b fe : BitVec 64}

theorem tagged {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
    {hs : Secp.VerifyKeySound hp cl ha}
    (mach : @Machine E base sc b fe (fpFieldLaw hp))
    (tab : V.GeneratorTable c b) (es : c.es = Secp.spec hp cl ha hs)
    (args : AttemptArgs c nonce v) (access : AttemptAccess E c.s₀ v)
    (ok : GoodNonce hp cl ha c.a.sk nonce c.a.msg) :
    Contract E (start base) (finish base) (atSnap c.s₀ v)
      (holds c.s₀ (BeforeRet v (Tagged c nonce v))) := by
  letI := fpFieldLaw hp
  have run := attemptRun mach (V.secpCurve hp cl ha) access args (generatorView tab args)
  simp only [V.secpCurve] at run
  unfold start finish
  refine Contract.conseq (fun _ h => h) run ?_
  rintro z ⟨u,⟨lr,res⟩,hz⟩
  refine ⟨u,⟨lr,post hp cl ha hs args es res,?_⟩,hz⟩
  obtain ⟨_,a,t,ca,pt,live,mem⟩ := res
  refine ⟨response t (input c.a.sk) (input nonce) (input c.a.msg) a,?_,
    responseOne live (ok a ca pt)⟩
  rw [mem]
  exact written live.frame args.dstSep _ _ _ _

theorem taggedCall (im : Image E base) (l : Links E base)
    (body : Contract E (start base) (finish base) (atSnap c.s₀ (linked (pcAt base 35) v))
      (holds c.s₀ (BeforeRet (linked (pcAt base 35) v)
        (Tagged c nonce (linked (pcAt base 35) v))))) :
    Contract E (pcAt base 35) (pcAt base 36) (atSnap c.s₀ v) (holds c.s₀ (Tagged c nonce v)) := by
  obtain ⟨imm,bl⟩ := l.attempt
  have ret := l.attemptRet
  rw [show Gen.CtEcdsaAttempt.words 119 = Branch.RET.encode ⟨30#5⟩ by decide +kernel] at ret
  have addr : pcAt base 35 + 4#64 = pcAt base 36 := by unfold pcAt; bv_omega
  have resume := im.code.1 36 (by decide +kernel)
  have low := im.low 36 (by decide)
  rw [← addr] at resume low ⊢
  refine through im.good im.det bl l.attemptEntry l.attemptLow ret resume low body ?_ ?_
  · rintro u ⟨r,buf⟩
    refine ⟨⟨⟨r.sp,?_⟩,?_,?_⟩,?_⟩
    · intro j lo hi
      simpa (disch := omega) [linked] using r.regs j lo hi
    · simpa [linked] using r.frame
    · simpa [linked] using r.result
    · simpa [linked] using buf
  · exact fun _ r => ⟨⟨⟨r.1.sp,r.1.regs⟩,r.1.frame,r.1.result⟩,r.2⟩

theorem toSetup {res : Bytes 66} (im : Image E base) (init : Start E c) (h : Stable c t)
    (buf : SHA.Buffer t.V (c.sp + 4#64) res) (tag : res.val.get! 0 = 1) :
    Contract E (pcAt base 36) (pcAt base 108) (atSnap c.s₀ t)
      (holds c.s₀ (fun u => Stable c u ∧ SHA.Buffer u.V (c.sp + 5#64) (payload65Of66 res))) := by
  let d := (res.val.get! 0).toBitVec
  have rd := statusRead base init h buf
  have iff := statusEq base t.g t.sp t.fl t.V (res.val.get! 0)
  have out := ECDSA.payload buf
  rw [BitVec.add_assoc,show 4#64 + 1#64 = 5#64 by decide] at out
  exact establish (block7_taken E im.good im.det c.s₀ base t.g t.sp t.fl t.V d
    im.code rd (branchLow im 108 (by decide) (by decide +kernel)) (iff.mpr tag))
    ⟨statusStable base d h,out⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
