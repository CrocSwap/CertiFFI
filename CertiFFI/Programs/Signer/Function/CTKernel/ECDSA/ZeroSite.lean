/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Prefix

public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Permissions
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.ScalarRead

public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.ZeroSnap

/-! Connect the scalar zero test to the exact decoded limbs in the local frame. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.Key
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

open CertiFFI.Math.Limbs4

open SHA.Init.ScalarView

structure ZeroSite (E : Env) (base scalarBase : BitVec 64) : Prop where
  code : Gen.CtScIsZeroBlocks.CodeAt E scalarBase
  target : (Gen.CtScIsZeroBlocks.pcAt scalarBase 0).toNat < 2^55
  link : ∃ imm, Link E (pcAt base 17) (Gen.CtScIsZeroBlocks.pcAt scalarBase 0) imm

variable {E : Env} {base scalarBase : BitVec 64} {c : Call} {t u : StateSnap}
  {x : Limbs4} {ov : Bool}

theorem tested (base : BitVec 64) (h : CheckArgs c x ov t)
    (p : Scalar.ZeroSnap.Post (linked (pcAt base 17) t) x u) : Tested c u := by
  have regs (j : Fin 31) (lo : 19 ≤ j.val) (hi : j.val < 30) : u.g[j.val] = t.g[j.val] := by
    simpa (disch := omega) [linked] using p.regs j lo
  have k : Kept c u := by
    refine ⟨⟨p.sp.trans h.sp,(regs 19 (by decide) (by decide)).trans h.dst,
      (regs 20 (by decide) (by decide)).trans h.msg,(regs 21 (by decide) (by decide)).trans h.key,
      (regs 29 (by decide) (by decide)).trans h.fp,?_,?_,?_⟩,?_,
      (regs 23 (by decide) (by decide)).trans h.data⟩
    · exact fun j lo hi => (regs j (by omega) (by omega)).trans (h.regs j lo hi)
    · rw [p.mem]; exact h.saved
    · rw [p.mem]; exact h.frame
    · exact (congrArg low (regs 22 (by decide) (by decide))).trans h.flag
  refine ⟨k,ov,decide (x.val = 0),?_,(regs 24 (by decide) (by decide)).trans h.one,
    (regs 25 (by decide) (by decide)).trans h.ok,?_,?_⟩
  · simp [p.value,bit]
  · simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not]
    exact fun a => h.valid a.1 a.2
  · simp only [Bool.or_eq_false_iff,decide_eq_false_iff_not]
    exact h.accepts

theorem zeroCall (im : Image E base) (p : Permissions E c) (site : ZeroSite E base scalarBase)
    (h : CheckArgs c x ov t) :
    Contract E (pcAt base 17) (pcAt base 18) (atSnap c.s₀ t) (holds c.s₀ (Tested c)) := by
  let v := linked (pcAt base 17) t
  have ptr : v.g[0] = c.sp + 104#64 := by simp [v,linked,h.ptr]
  have rd := p.localRead 104 32 (by decide)
  have reads : Reads c.s₀ (c.sp + 104#64) := ⟨rd.normal,rd.low⟩
  obtain ⟨lo,hi⟩ := reads.limbs (a := x) h.bytes
  rw [← ptr] at lo hi
  have lr : v.g[30] = pcAt base 18 := by simp [v,linked,pcAt]; bv_omega
  have resume := im.code.1 18 (by decide +kernel)
  have low := im.low 18 (by decide)
  rw [← lr] at resume low
  have run := Scalar.ZeroSnap.returns scalarBase x v im.good im.det site.code
    (site.code 7 (by decide)) resume low lo hi
  obtain ⟨imm,bl⟩ := site.link
  have eq : pcAt base 18 = pcAt base 17 + 4#64 := by unfold pcAt; bv_omega
  rw [lr,eq] at run
  rw [eq]
  apply Walk.OpStep.call im.good im.det bl (site.code 0 (by decide)) site.target
  refine Contract.conseq (fun _ a => a) run ?_
  rintro z ⟨w,post,hw⟩
  exact ⟨w,tested base h post,hw⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.Key
end
