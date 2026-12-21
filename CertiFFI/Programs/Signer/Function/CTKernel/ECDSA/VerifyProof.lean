/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyResult
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Bodies

/-! Composition through the last instruction and the call from sign_inner at word 113. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Math.Limbs4 Scalar.Math EC CertiFFI.Math.WeierstrassJac FE
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 800000


open CertiFFI.Card KernelLayout Walk.OpStep
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export.KitMem
open IsaWitness.Forms.Impl.Forms
open Gen.CtEcdsaSignInnerBlocks

structure GeneratorTable (c : Call) (b : BitVec 64) : Prop where
  data : TableData c.s₀ (tableAddress b)
  sep : ∀ q, InRange (tableAddress b) (15*72) q → c.outside q
  bytes : ∀ q, InRange (tableAddress b) (15*72) q → c.init.V q = el0ReadByte? c.s₀ q

variable {E : Env} {base sc b fe : BitVec 64} {c : Call}

theorem GeneratorTable.view (h : GeneratorTable c b) {sig : Bytes 64} {v : StateSnap}
    (args : VerifyArgs c sig v) : TableView c.s₀ v (tableAddress b) := by
  refine ⟨h.data,?_,fun q hq => (args.frame q (h.sep q hq)).trans (h.bytes q hq)⟩
  intro q hq
  rw [args.sp]
  exact outsideBeyond (h.sep q hq)

def Verified (E : Env) (base : BitVec 64) (c : Call) : Prop :=
  ∀ sig v, VerifyArgs c sig v → VerifyAccess E c.s₀ v →
    Contract E (start base) (finish base) (atSnap c.s₀ v)
      (holds c.s₀ (BeforeRet v (VerifyPost c.es c.a sig v)))

theorem body {α : Type} [FieldLaw Fp] (curve : Curve α)
    (m : Machine E base sc b fe) (tab : GeneratorTable c b)
    (spec : ∀ sig, c.es.verifyKeyOk c.a.sk c.a.msg sig = formula curve (inputs c sig)) :
    Verified E base c := by
  intro sig v args access
  obtain ⟨a,math⟩ := computes (inputs c sig)
  have dec : Decoder E base sc c.s₀ v (inputs c sig) :=
    ⟨m.im,m.imports,m.tests,access,sources args access⟩
  refine Contract.seq (decode dec) (fromHolds ?_)
  intro t h
  refine Contract.seq (middle ⟨m,access,tab.view args,math⟩ curve h) (fromHolds ?_)
  rintro u ⟨x,_,eq,cmp⟩
  apply finishBody m.im m.tests access cmp
  rw [spec]
  exact result math curve x eq

theorem Verified.bodies (h : Verified E base c)
    (attempt : ∀ nonce v, AttemptArgs c nonce v → AttemptAccess E c.s₀ v →
      Contract E (A.start base) (A.finish base) (atSnap c.s₀ v)
        (holds c.s₀ (BeforeRet v (AttemptPost c.es c.a nonce v)))) :
    Bodies E base c := ⟨attempt,h⟩

theorem Verified.verifyCall (h : Verified E base c) (im : Image E base)
    (p : Permissions E c) (l : Links E base) :
    ∀ sig v, VerifyArgs c sig v → VerifyCall E (pcAt base 113) c.s₀ c.es c.a sig v := by
  intro sig v args
  obtain ⟨imm,bl⟩ := l.verify
  have linkedArgs := args.link (pcAt base 113)
  have run := h sig _ linkedArgs (p.verify linkedArgs)
  have ret := l.verifyRet
  rw [show Gen.CtEcdsaVerifyKey.words 100 = Branch.RET.encode ⟨30#5⟩ by decide +kernel] at ret
  have addr : pcAt base 113 + 4#64 = pcAt base 114 := by unfold pcAt; bv_omega
  have resume := im.code.1 114 (by decide +kernel)
  have low := im.low 114 (by decide)
  rw [← addr] at resume low
  refine through im.good im.det bl l.verifyEntry l.verifyLow ret resume low run ?_ ?_
  · intro u r
    refine ⟨⟨r.sp,?_⟩,r.frame,r.result⟩
    intro j lo hi
    simpa (disch := omega) [linked] using r.regs j lo hi
  · exact fun _ r => ⟨⟨r.sp,r.regs⟩,r.frame,r.result⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
