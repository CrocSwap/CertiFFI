/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.EnvelopePost
public import CertiFFI.Card.Walk.TerminalRet

/-! Entry through external RET. -/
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

theorem run (pr : Program E base ec scalar tab c) (a : Start E c)
    (valid : Inner.Key.Valid (c.inner base)) (bodies : Inner.Bodies E ec (c.inner base))
    (low : c.init.g[30].toNat < 2^55)
    (s : State) (atPC : At E (pcAt base 0) s) (init : atSysSnap c.s₀ c.init s) :
    ∃ n t, Run E n s t ∧ t.regs._PC = c.init.g[30] ∧ ∃ v, Post c v ∧ atSysSnap c.s₀ v t := by
  obtain ⟨n,x,rx,ax,hx⟩ := block0 E pr.image.good pr.image.det c.s₀ base c.init.g c.init.sp
    c.init.fl c.init.dit c.init.ssbs c.init.V pr.image.code (frontAccess base a.stack a.features)
    s atPC init
  obtain ⟨m,y,ry,ay,u,cleaned,snap⟩ := body pr a valid bodies x ax hx.1
  have st : atSysState c.s₀ u.g u.sp u.fl 1#1 0#1 u.V y :=
    ⟨snap,ry.extra.2.1.trans hx.2.1,ry.extra.2.2.1.trans hx.2.2.1,
      (feat_of_rebuildAgree ry.agree).trans hx.2.2.2⟩
  obtain ⟨k,z,rz,az,hz⟩ := block3 E pr.image.good pr.image.det c.s₀ base u.g u.sp u.fl
    1#1 0#1 u.V (slot c.init.dit) c.init.g[29] c.init.g[30] pr.image.code
    (tailAccess base u.g u.sp u.fl 1#1 0#1 cleaned.saved (upper a.stack) a.features (top cleaned)) y ay st
  let v := result base c u
  have h : Post c v := post base a cleaned
  have lr : v.g[30] = c.init.g[30] := h.regs 30 (by decide)
  have ret : E.code (pcAt base 40) Walk.CalleeFrame.retX30Word := by
    rw [← show Gen.CtEcdsaSignEnvelope.words 40 = Walk.CalleeFrame.retX30Word by decide +kernel]
    exact pr.ret
  let plain : StateSnap := ⟨v.g,v.sp,v.fl,v.V⟩
  obtain ⟨t,rt,pc,ft⟩ := liftRetSys (g := v.g) (sp := v.sp) (fl := v.fl) (V := v.V)
    (dit := v.dit) (ssbs := v.ssbs)
    (terminalRet (s₀ := c.s₀) (v := plain) pr.image.good pr.image.det ret
      (by change v.g[30].toNat < _; rw [lr]; exact low)) z az hz
  have r := ((rx.append ry.toSysRun).append rz).append rt
  exact ⟨_,t,r.toRun (ft.2.1.trans (h.dit.trans init.2.1.symm))
    (ft.2.2.1.trans (h.ssbs.trans (a.ssbs.symm.trans init.2.2.1.symm))), pc.trans lr, v,h,ft⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Envelope
end
