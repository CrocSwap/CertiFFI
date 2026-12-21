/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyExit
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyXor
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyHigh
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.ZeroSnap

/-! The four zero tests and the low-S test. Each site consumes its own BL
link and resumes at the next instruction with the original byte view. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaVerifyKeyBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open CertiFFI.Math.Limbs4

structure Tests (E : Env) (base sc : BitVec 64) : Prop where
  zero : Gen.CtScIsZeroBlocks.CodeAt E sc
  high : Scalar.CodeAt E sc Gen.CtScIsHigh.listing
  zlink : ∀ i : Nat, i = 14 ∨ i = 22 ∨ i = 31 ∨ i = 90 →
    ∃ imm, Link E (pcAt base i) (Gen.CtScIsZeroBlocks.pcAt sc 0) imm
  hlink : ∃ imm, Link E (pcAt base 35) (Gen.CtScIsHighWalk.pcAt sc 0) imm

structure TestedWord (t : StateSnap) (b : BitVec 64) (u : StateSnap) : Prop extends Restored t u where
  mem : u.V = t.V
  value : u.g[0] = b

variable {E : Env} {s : State} {base sc : BitVec 64} {t : StateSnap} {x : Limbs4}

theorem nextPC (base : BitVec 64) (i : Nat) : pcAt base (i+1) = pcAt base i + 4#64 := by
  unfold pcAt
  bv_omega

theorem zeroCall (im : Code E base) (sites : Tests E base sc)
    (i : Nat) (site : i = 14 ∨ i = 22 ∨ i = 31 ∨ i = 90)
    (rd : Reads s t.V t.g[0] x) :
    Contract E (pcAt base i) (pcAt base (i+1)) (atSnap s t)
      (holds s (TestedWord t (if x.val = 0 then 1#64 else 0#64))) := by
  have fit : i+1 < Gen.CtEcdsaVerifyKey.count := by unfold Gen.CtEcdsaVerifyKey.count; omega
  obtain ⟨w,resume⟩ := im.code.2 _ fit
  have low := im.low _ fit
  let v := linked (pcAt base i) t
  have lr : v.g[30] = pcAt base (i+1) := by simp [v,linked,nextPC]
  have ptr : v.g[0] = t.g[0] := by simp [v,linked]
  have r : Reads s v.V v.g[0] x := by rw [ptr]; exact rd
  rw [← lr] at resume low
  obtain ⟨imm,bl⟩ := sites.zlink i site
  have entry := sites.zero 0 (by decide)
  have run := Scalar.ZeroSnap.returns sc x v im.good im.det sites.zero
    (sites.zero 7 (by decide)) resume low r.lo r.hi
  rw [lr,nextPC] at run
  rw [nextPC]
  apply Walk.OpStep.call im.good im.det bl entry (by have := im.good.low _ _ entry; omega)
  refine Contract.conseq (fun _ a => a) run ?_
  rintro z ⟨u,h,hu⟩
  refine ⟨u,⟨⟨h.sp,?_⟩,h.mem,h.value⟩,hu⟩
  intro j lo hi
  simpa (disch := omega) [v,linked] using h.regs j lo

theorem highCall (im : Code E base) (sites : Tests E base sc)
    (rd : Reads s t.V t.g[0] x) :
    Contract E (pcAt base 35) (pcAt base 36) (atSnap s t)
      (holds s (TestedWord t (if x.val > Scalar.Math.scH then 1#64 else 0#64))) := by
  let v := linked (pcAt base 35) t
  have ptr : v.g[0] = t.g[0] := by simp [v,linked]
  have r : Reads s v.V v.g[0] x := by rw [ptr]; exact rd
  have run := High.body sc v x im.good im.det sites.high r.lo r.hi
  obtain ⟨imm,bl⟩ := sites.hlink
  have entry : E.code (Gen.CtScIsHighWalk.pcAt sc 0) (Gen.CtScIsHigh.words 0) :=
    sites.high 0 (by decide)
  have ret : E.code (Gen.CtScIsHighWalk.pcAt sc 27) (Gen.CtScIsHigh.words 27) :=
    sites.high 27 (by decide)
  rw [show Gen.CtScIsHigh.words 27 = Branch.RET.encode ⟨30#5⟩ by decide +kernel] at ret
  obtain ⟨w,resume⟩ := im.code.2 36 (by decide)
  have low := im.low 36 (by decide)
  rw [nextPC base 35] at resume low ⊢
  refine through (P := High.Post v x) im.good im.det bl entry
    (by have := im.good.low _ _ entry; omega) ret resume low
    (Contract.conseq (fun _ a => a) run ?_) ?_ ?_
  · rintro z ⟨u,h,hu⟩
    exact ⟨u,⟨h.regs 30 (by decide),h⟩,hu⟩
  · intro u h
    refine ⟨⟨h.sp,?_⟩,h.mem,h.value⟩
    intro j lo hi
    simpa (disch := omega) [v,linked] using h.regs j lo
  · exact fun _ h => ⟨h.value,h.regs,h.sp,h.mem⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
