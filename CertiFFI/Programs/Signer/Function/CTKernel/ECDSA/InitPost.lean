/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.InitPre

public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.NextPost
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitContract

/-! Transfer the initial DRBG state into the first loop invariant. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Key

variable {E : Env} {base : BitVec 64} {c : Call} {tab : Table} {t u : StateSnap}

structure Ready (c : Call) (t : StateSnap) : Prop extends Stable c t where
  valid : c.es.secretValid c.a.sk = true
  state : SHA.Buffer t.V c.drbg (Drbg.pack (c.a.state 0))

theorem initialized (h : Accepted c t) (p : SHA.Init.Post (initCall base c tab t) u) :
    Ready c u := by
  have l := locate base tab h
  have restore : Restored t u := by
    refine ⟨p.sp,?_⟩
    intro j lo hi
    have pr := p.regs j lo
    simp (disch := omega) [initCall,linked] at pr
    exact pr.trans (initRegs base t.g t.sp t.fl t.V j lo)
  refine ⟨h.toStable.after restore ?_,h.valid,?_⟩
  · intro q hb hq
    rw [h.sp] at hb hq
    apply p.frame q (l.far hb)
    rw [l.dst]
    unfold Call.drbg
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at hq ⊢
    omega
  · have state := p.state
    rw [l.dst] at state
    exact state

theorem firstRound (base : BitVec 64) (h : Ready c t) :
    Round c 0 (block4_out base t.g t.sp t.fl t.V) := by
  have r := startRegs base t.g t.sp t.fl t.V
  refine ⟨⟨h.sp,(r 19 (by decide)).trans h.dst,(r 20 (by decide)).trans h.msg,
    (r 21 (by decide)).trans h.key,(r 29 (by decide)).trans h.fp,
    fun j lo hi => (r j (by omega)).trans (h.regs j lo hi),h.saved,h.frame⟩,
    h.valid,?_,h.state⟩
  rw [startCount]
  decide +kernel

theorem seedRound (im : Image E base) (a : Start E c) (s : InitSite E base c tab)
    (scalar : ∀ v, Accepted c v → SHA.Init.ScalarCalls E tab.shaBase (initCall base c tab v)) :
    Contract E (pcAt base 21) (pcAt base 28) (holds c.s₀ (Accepted c))
      (holds c.s₀ (Round c 0)) := by
  apply fromHolds
  intro v h
  obtain ⟨imm,bl⟩ := s.link
  have next : pcAt base 26 + 4#64 = pcAt base 27 := by unfold pcAt; bv_omega
  have resume := im.code.1 27 (by decide +kernel)
  have low := im.low 27 (by decide)
  rw [← next] at resume low
  have call := SHA.Init.invoke (t := setup base v) s.image (requirements a s h (scalar v h))
    s.ret bl resume low rfl
  rw [next] at call
  refine Contract.seq (block3 E im.good im.det c.s₀ base v.g v.sp v.fl v.V im.code ⟨trivial⟩)
    (Contract.seq call ?_)
  apply fromHolds
  intro w p
  exact establish (block4 E im.good im.det c.s₀ base w.g w.sp w.fl w.V im.code ⟨trivial⟩)
    (firstRound base (initialized h p))

end Key
end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
end
