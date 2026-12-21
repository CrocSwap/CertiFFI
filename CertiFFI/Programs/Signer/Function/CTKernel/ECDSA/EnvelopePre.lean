/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.EnvelopeEntry

/-! Derive the inner entry conditions from the state before the outer
frame was allocated. Input bytes are unchanged by both save operations. -/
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

open Walk.CalleeFrame

structure Start (E : Env) (c : Call) : Prop where
  features : Features c.s₀
  ssbs : c.init.ssbs = 1#1
  stack : ByteBudget E c.s₀ c.bottom 4128
  key : SHA.Buffer c.init.V c.init.g[1] c.a.sk
  msg : SHA.Buffer c.init.V c.init.g[2] c.a.msg
  data : ∀ d, c.a.nd = some d → SHA.Buffer c.init.V c.init.g[3] d
  flag : low c.init.g[4] ≠ 0#32 ↔ c.a.nd.isSome
  keyRead : Inner.Readable c.s₀ c.init.g[1] 32
  msgRead : Inner.Readable c.s₀ c.init.g[2] 32
  dataRead : c.a.nd.isSome → Inner.Readable c.s₀ c.init.g[3] 32
  keySep : ∀ i, i < 32 → c.outside (c.init.g[1] + BitVec.ofNat 64 i)
  msgSep : ∀ i, i < 32 → c.outside (c.init.g[2] + BitVec.ofNat 64 i)
  dataSep : c.a.nd.isSome → ∀ i, i < 32 → c.outside (c.init.g[3] + BitVec.ofNat 64 i)
  dstSep : ∀ i, i < 65 → c.outside (c.init.g[0] + BitVec.ofNat 64 i)
  write : ∀ i, i < 65 → WriteOK E c.s₀ (c.init.g[0] + BitVec.ofNat 64 i) 1

variable {E : Env} {c : Call} {q : BitVec 64}

theorem outsideInner (base : BitVec 64) (a : c.outside q) : (c.inner base).outside q := by
  unfold Inner.Call.outside
  rw [innerSp]
  exact Nat.le_trans (by decide : 4096 ≤ 4128) a

theorem outsideTop (a : c.outside q) : 32 ≤ (q - c.sp).toNat := by
  unfold Call.outside Call.bottom at a
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat] at a ⊢
  omega

theorem innerSame (base : BitVec 64) (a : c.outside q) : (c.inner base).init.V q = c.init.V q := by
  rw [innerFrame]
  exact saveFar _ _ _ _ _ _ (outsideTop a)

theorem permissions (base : BitVec 64) (a : Start E c) : Inner.Permissions E (c.inner base) := by
  constructor
  · unfold Inner.Call.sp
    rw [innerSp,show c.sp - 288#64 - 3808#64 = c.bottom by unfold Call.bottom; bv_omega]
    change ByteBudget E c.s₀ c.bottom 4096
    simpa only [Nat.mul_zero,BitVec.add_zero] using a.stack.slice 0 4096 (by decide)
  · rw [show (c.inner base).init.g[1] = c.init.g[1] from innerArg base c 1 (by decide) (by decide) (by decide)]
    exact a.keyRead
  · rw [show (c.inner base).init.g[2] = c.init.g[2] from innerArg base c 2 (by decide) (by decide) (by decide)]
    exact a.msgRead
  · intro someD
    rw [show (c.inner base).init.g[3] = c.init.g[3] from innerArg base c 3 (by decide) (by decide) (by decide)]
    exact a.dataRead someD

theorem innerStart (base : BitVec 64) (a : Start E c) : Inner.Start E (c.inner base) := by
  have p := permissions base a
  have arg (j : Fin 31) (lo : j.val < 5) := innerArg base c j (by omega) (by omega) (by omega)
  have k : (c.inner base).init.g[1] = c.init.g[1] := arg 1 (by decide)
  have m : (c.inner base).init.g[2] = c.init.g[2] := arg 2 (by decide)
  have d : (c.inner base).init.g[3] = c.init.g[3] := arg 3 (by decide)
  have out : (c.inner base).dst = c.init.g[0] := arg 0 (by decide)
  refine ⟨p.slots,p.aligned,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [k]
    intro j
    rw [innerSame base (a.keySep _ j.isLt)]
    exact a.key j
  · rw [m]
    intro j
    rw [innerSame base (a.msgSep _ j.isLt)]
    exact a.msg j
  · intro b h
    rw [d]
    intro j
    have present : c.a.nd.isSome := by change c.a.nd = some b at h; rw [h]; rfl
    rw [innerSame base (a.dataSep present _ j.isLt)]
    exact a.data b h j
  · rw [show (c.inner base).init.g[4] = c.init.g[4] from arg 4 (by decide)]; exact a.flag
  · intro j hj; rw [k]; exact outsideInner base (a.keySep j hj)
  · intro j hj; rw [m]; exact outsideInner base (a.msgSep j hj)
  · intro h j hj; rw [d]; exact outsideInner base (a.dataSep h j hj)
  · intro j hj; rw [out]; exact outsideInner base (a.dstSep j hj)
  · intro j hj; rw [out]; exact a.write j hj

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Envelope
end
