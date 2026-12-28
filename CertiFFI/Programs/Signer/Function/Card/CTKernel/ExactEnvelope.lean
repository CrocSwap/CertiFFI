/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.ExactLoop
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.EnvelopeContract

/-! The envelope around the loop: the call, the scrub of the stack, the epilogue and the return keep x0 and the 65 bytes. -/
open IsaWitness.Release.Export.Walk.OpStep (feat_of_rebuildAgree)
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

variable {E : Env} {base ec scalar : BitVec 64} {tab : Inner.Table} {c : Call}
  {ret : BitVec 64} {out : CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Bytes 65}

/-- As `invoke` and `body`: the call and the 4096-byte scrub keep x0 and the 65 bytes. -/
theorem bodyAt (pr : Program E base ec scalar tab c) (a : Start E c)
    (inner : Contract E (Gen.CtEcdsaSignInnerBlocks.pcAt ec 0) (Gen.CtEcdsaSignInnerBlocks.pcAt ec 122)
      (atSnap c.s₀ (c.inner base).init) (holds c.s₀ (Inner.ExitAt (c.inner base) ret out))) :
    Contract E (pcAt base 7) (pcAt base 14) (atSnap c.s₀ (c.plain base))
      (holds c.s₀ fun u => Clean c u ∧ u.g[0] = ret ∧ SHA.Buffer u.V c.init.g[0] out) := by
  have lr : (c.inner base).init.g[30] = pcAt base 8 := by
    simp [Call.inner,linked,pcAt]; bv_omega
  have resume := pr.image.code.1 8 (by decide +kernel)
  have low := pr.image.low 8 (by decide)
  rw [← lr] at resume low
  have run := Contract.seq inner (Inner.resumeAt (c := c.inner base) (ret := ret) (out := out) pr.inner.image (permissions base a).slots.stack
    pr.inner.ret resume low)
  obtain ⟨imm,bl⟩ := pr.link
  have eq : pcAt base 8 = pcAt base 7 + 4#64 := by unfold pcAt; bv_omega
  rw [lr,eq] at run
  have invoked : Contract E (pcAt base 7) (pcAt base 8) (atSnap c.s₀ (c.plain base))
      (holds c.s₀ (Inner.PostAt (c.inner base) ret out)) := by
    rw [eq]
    exact Walk.OpStep.call pr.image.good pr.image.det bl
      (pr.inner.image.code.1 0 (by decide +kernel)) (pr.inner.image.low 0 (by decide)) run
  refine Contract.seq invoked ?_
  apply fromHolds
  rintro v ⟨h,x0,bytes⟩
  have budget : Walk.CalleeFrame.ByteBudget E c.s₀ (bot v) 4096 := by
    unfold bot
    rw [h.sp,innerSp]
    change Walk.CalleeFrame.ByteBudget E c.s₀ c.bottom 4096
    simpa only [Nat.mul_zero,BitVec.add_zero] using a.stack.slice 0 4096 (by decide)
  refine Contract.conseq (fun _ p => p) (scrub pr.image budget) ?_
  rintro z ⟨w,l,hw⟩
  refine ⟨w,⟨clean a h l,(l.saved 0 (by decide) (by decide)).trans x0,?_⟩,hw⟩
  have sp : bot v = c.bottom := congrArg (· - 4096#64) (h.sp.trans (innerSp base c))
  have dst : (c.inner base).dst = c.init.g[0] := innerArg base c 0 (by decide) (by decide) (by decide)
  rw [dst] at bytes
  intro j
  rw [l.frame _ (by rw [sp]; exact Nat.le_trans (by decide : 4096 ≤ 4128) (a.dstSep j.val j.isLt))]
  exact bytes j

/-- As `run`, without `Post` (stack pointer, saved registers, scrub): `ctSignPageAddress` gives that. -/
theorem runAt (pr : Program E base ec scalar tab c) (a : Start E c)
    (inner : Contract E (Gen.CtEcdsaSignInnerBlocks.pcAt ec 0) (Gen.CtEcdsaSignInnerBlocks.pcAt ec 122)
      (atSnap c.s₀ (c.inner base).init) (holds c.s₀ (Inner.ExitAt (c.inner base) ret out)))
    (low : c.init.g[30].toNat < 2^55)
    (s : State) (atPC : At E (pcAt base 0) s) (init : atSysSnap c.s₀ c.init s) :
    ∃ n t, Run E n s t ∧ t.regs._PC = c.init.g[30] ∧ ∃ v : SysSnap, v.g[0] = ret ∧
      SHA.Buffer v.V c.init.g[0] out ∧ atSysSnap c.s₀ v t := by
  obtain ⟨n,x,rx,ax,hx⟩ := block0 E pr.image.good pr.image.det c.s₀ base c.init.g c.init.sp
    c.init.fl c.init.dit c.init.ssbs c.init.V pr.image.code (frontAccess base a.stack a.features)
    s atPC init
  obtain ⟨m,y,ry,ay,u,⟨cleaned,x0,bytes⟩,snap⟩ := bodyAt pr a inner x ax hx.1
  have st : atSysState c.s₀ u.g u.sp u.fl 1#1 0#1 u.V y :=
    ⟨snap,ry.extra.2.1.trans hx.2.1,ry.extra.2.2.1.trans hx.2.2.1,
      (feat_of_rebuildAgree ry.agree).trans hx.2.2.2⟩
  obtain ⟨k,z,rz,az,hz⟩ := block3 E pr.image.good pr.image.det c.s₀ base u.g u.sp u.fl
    1#1 0#1 u.V (slot c.init.dit) c.init.g[29] c.init.g[30] pr.image.code
    (tailAccess base u.g u.sp u.fl 1#1 0#1 cleaned.saved (upper a.stack) a.features (top cleaned)) y ay st
  let v := result base c u
  have h : Post c v := post base a cleaned
  have lr : v.g[30] = c.init.g[30] := h.regs 30 (by decide)
  have last : E.code (pcAt base 40) Walk.CalleeFrame.retX30Word := by
    rw [← show Gen.CtEcdsaSignEnvelope.words 40 = Walk.CalleeFrame.retX30Word by decide +kernel]
    exact pr.ret
  let plain : StateSnap := ⟨v.g,v.sp,v.fl,v.V⟩
  obtain ⟨t,rt,pc,ft⟩ := liftRetSys (g := v.g) (sp := v.sp) (fl := v.fl) (V := v.V)
    (dit := v.dit) (ssbs := v.ssbs)
    (terminalRet (s₀ := c.s₀) (v := plain) pr.image.good pr.image.det last
      (by change v.g[30].toNat < _; rw [lr]; exact low)) z az hz
  have r := ((rx.append ry.toSysRun).append rz).append rt
  refine ⟨_,t,r.toRun (ft.2.1.trans (h.dit.trans init.2.1.symm))
    (ft.2.2.1.trans (h.ssbs.trans (a.ssbs.symm.trans init.2.2.1.symm))),pc.trans lr,v,?_,?_,ft⟩
  · exact (preserved base u.g u.sp u.fl 1#1 0#1 u.V c.init.dit c.init.g[29] c.init.g[30]
      0 (.inl rfl) (by decide)).trans x0
  · change SHA.Buffer (result base c u).V c.init.g[0] out
    intro j
    rw [resultSame base cleaned (a.dstSep _ j.isLt)]
    exact bytes j

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Envelope
end
