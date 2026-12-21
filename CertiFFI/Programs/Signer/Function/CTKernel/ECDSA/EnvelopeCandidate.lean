/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.EnvelopeContract
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.FirstCandidate

/-! Stop after RFC6979 returns to the loop. The envelope has changed DIT and SSBS,
so this prefix uses SysRun and makes no claim about exit or restoration. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Envelope
open CertiFFI.Card Walk.OpStep Walk.Region
open Gen.CtEcdsaSignEnvelopeBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {E : Env} {base ec scalar : BitVec 64} {tab : Inner.Table} {c : Call}

theorem firstCandidate (pr : Program E base ec scalar tab c) (a : Start E c)
    (valid : Inner.Key.Valid (c.inner base)) (range : Inner.Key.InRange (c.inner base))
    (s : State) (atPC : At E (pcAt base 0) s) (init : atSysSnap c.s₀ c.init s) :
    ∃ n t, SysRun E n s t ∧ At E (Gen.CtEcdsaSignInnerBlocks.pcAt ec 31) t ∧
      holds c.s₀ (Inner.Generated (c.inner base) 0) t := by
  obtain ⟨n,x,rx,ax,hx⟩ := block0 E pr.image.good pr.image.det c.s₀ base c.init.g c.init.sp
    c.init.fl c.init.dit c.init.ssbs c.init.V pr.image.code (frontAccess base a.stack a.features)
    s atPC init
  obtain ⟨imm,bl⟩ := pr.link
  have enter : Contract E (pcAt base 7) (Gen.CtEcdsaSignInnerBlocks.pcAt ec 0)
      (atSnap c.s₀ (c.plain base)) (atSnap c.s₀ (c.inner base).init) :=
    stepBl pr.image.good pr.image.det imm bl.code (pr.inner.image.code.1 0 (by decide +kernel))
      bl.continues bl.safe bl.form rfl (by rw [bl.dest]; exact pr.inner.image.low 0 (by decide)) bl.dest
  have body := Inner.firstCandidate pr.inner (innerStart base a) (permissions base a) valid range
  obtain ⟨m,y,ry,ay,hy⟩ := Contract.seq enter body x ax hx.1
  exact ⟨_,y,rx.append ry.toSysRun,ay,hy⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Envelope
end
