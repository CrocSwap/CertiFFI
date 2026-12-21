/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.NextPre
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyPre

/-! Specialize the next contract to the signing loop and pass its nonce
to the attempt. Only the attempt and verify calls remain parametric in
this loop, at their concrete argument locations. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {E : Env} {base : BitVec 64} {c : Call} {tab : Table} {i : Nat} {t u : StateSnap}

theorem nextPost (h : Round c i t) (p : SHA.Next.Post (nextCall base c tab i t) u) :
    Generated c i u := by
  have loc := locations base tab h
  have pre := nextPre base h
  have restore : Restored (setupNext base t) u := by
    refine ⟨p.sp,?_⟩
    intro j lo hi
    simpa (disch := omega) [nextCall,linked] using p.regs j lo
  refine ⟨pre.toStable.after restore ?_,h.keyOK,?_,?_,?_⟩
  · intro q hb hq
    rw [pre.sp] at hb hq
    refine p.frame q ?_ ?_ ?_
    · unfold SHA.Next.Call.beyond
      rw [loc.stack]
      unfold beyond at hb
      simp only [BitVec.toNat_sub,BitVec.toNat_ofNat] at hq hb ⊢
      omega
    · rw [loc.src]
      unfold Call.drbg
      simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat] at hq ⊢
      omega
    · rw [loc.dst]
      unfold Call.nonce
      simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat] at hq ⊢
      omega
  · rw [show u.g[22] = (setupNext base t).g[22] from restore.regs 22 (by decide) (by decide)]
    exact pre.count
  · have st := p.state
    rw [loc.src] at st
    exact st
  · have data := p.data
    rw [loc.dst] at data
    exact data

theorem generate (im : Image E base) (a : Start E c) (s : NextSite E base c tab) :
    Contract E (pcAt base 28) (pcAt base 31) (holds c.s₀ (Round c i))
      (holds c.s₀ (Generated c i)) := by
  apply fromHolds
  intro v h
  obtain ⟨imm,bl⟩ := s.link
  have next : pcAt base 30 + 4#64 = pcAt base 31 := by unfold pcAt; bv_omega
  have resume := im.code.1 31 (by decide +kernel)
  have low := im.low 31 (by decide)
  rw [← next] at resume low
  have call := SHA.Next.invoke (t := setupNext base v) s.image (nextRequirements a s h)
    s.ret bl resume low rfl
  rw [next] at call
  refine Contract.seq (block5 E im.good im.det c.s₀ base v.g v.sp v.fl v.V im.code ⟨trivial⟩)
    (Contract.conseq (fun _ p => p) call ?_)
  rintro z ⟨w,post,hw⟩
  exact ⟨w,nextPost h post,hw⟩

structure Sites (E : Env) (base : BitVec 64) (c : Call) : Prop where
  attempt : ∀ nonce v, AttemptArgs c nonce v → AttemptCall E (pcAt base 35) c.s₀ c.es c.a nonce v
  verify : ∀ sig v, VerifyArgs c sig v → VerifyCall E (pcAt base 113) c.s₀ c.es c.a sig v

theorem loop (im : Image E base) (a : Start E c) (s : NextSite E base c tab)
    (sites : Sites E base c) :
    Contract E (pcAt base 28) (pcAt base 122)
      (holds c.s₀ (Round c 0)) (holds c.s₀ (Exit c)) := by
  apply rounds im a
  · intro j _
    exact Contract.seq (generate im a s) (attempt im a sites.attempt)
  · intro j hj v h key b buf valid
    exact accepted im a hj sites.verify h key buf valid

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
end
