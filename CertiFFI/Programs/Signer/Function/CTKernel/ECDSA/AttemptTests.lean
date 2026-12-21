/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptPoints
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyTests

/-! Test d, k, r, s for zero and s against half the group order. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaAttemptBlocks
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
  zlink : ∀ i : Nat, i = 24 ∨ i = 28 ∨ i = 46 ∨ i = 64 →
    ∃ imm, Link E (pcAt base i) (Gen.CtScIsZeroBlocks.pcAt sc 0) imm
  hlink : ∃ imm, Link E (pcAt base 67) (Gen.CtScIsHighWalk.pcAt sc 0) imm

open V (TestedWord Reads)
open EC FE Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export.KitMem
open IsaWitness.Std.Translate IsaWitness.Std.UserView

variable {E : Env} {s : State} {base sc : BitVec 64} {t : StateSnap} {x : Limbs4}

theorem zeroCall (im : Code E base) (sites : Tests E base sc)
    (i : Nat) (site : i = 24 ∨ i = 28 ∨ i = 46 ∨ i = 64)
    (rd : Reads s t.V t.g[0] x) :
    Contract E (pcAt base i) (pcAt base (i+1)) (atSnap s t)
      (holds s (TestedWord t (if x.val = 0 then 1#64 else 0#64))) := by
  have fit : i+1 < Gen.CtEcdsaAttempt.count := by unfold Gen.CtEcdsaAttempt.count; omega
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
    Contract E (pcAt base 67) (pcAt base 68) (atSnap s t)
      (holds s (TestedWord t (if x.val > Scalar.Math.scH then 1#64 else 0#64))) := by
  let v := linked (pcAt base 67) t
  have ptr : v.g[0] = t.g[0] := by simp [v,linked]
  have r : Reads s v.V v.g[0] x := by rw [ptr]; exact rd
  have run := V.High.body sc v x im.good im.det sites.high r.lo r.hi
  obtain ⟨imm,bl⟩ := sites.hlink
  have entry : E.code (Gen.CtScIsHighWalk.pcAt sc 0) (Gen.CtScIsHigh.words 0) :=
    sites.high 0 (by decide)
  have ret : E.code (Gen.CtScIsHighWalk.pcAt sc 27) (Gen.CtScIsHigh.words 27) :=
    sites.high 27 (by decide)
  rw [show Gen.CtScIsHigh.words 27 = Branch.RET.encode ⟨30#5⟩ by decide +kernel] at ret
  obtain ⟨w,resume⟩ := im.code.2 68 (by decide)
  have low := im.low 68 (by decide)
  rw [nextPC base 67] at resume low ⊢
  refine through (P := V.High.Post v x) im.good im.det bl entry
    (by have := im.good.low _ _ entry; omega) ret resume low
    (Contract.conseq (fun _ a => a) run ?_) ?_ ?_
  · rintro z ⟨u,h,hu⟩
    exact ⟨u,⟨h.regs 30 (by decide),h⟩,hu⟩
  · intro u h
    refine ⟨⟨h.sp,?_⟩,h.mem,h.value⟩
    intro j lo hi
    simpa (disch := omega) [v,linked] using h.regs j lo
  · exact fun _ h => ⟨h.value,h.regs,h.sp,h.mem⟩

theorem testArgs24 (base : BitVec 64) (fp : t.g[29] = t.sp + 400#64) :
    let u := block3_out base t.g t.sp t.fl t.V
    u.g[0] = u.sp + 360#64 := by
  dsimp only [block3_out]
  unfold b3_g_24 b3_g_23 b3_g_22
  rw [getElem_setIfInBounds_ne _ (by decide) (by decide),
      getElem_setIfInBounds_eq _ (by decide),
      subImm_gpr_val (pcAt base 22) _ _ 0 29 40 (by decide),
      getElem_setIfInBounds_ne _ (by decide) (by decide)]
  change t.g[29] - 40#64 = _
  rw [fp]; bv_omega

theorem testArgs28 (base : BitVec 64) (fp : t.g[29] = t.sp + 400#64) :
    let u := block4_out base t.g t.sp t.fl t.V
    u.g[0] = u.sp + 296#64 := by
  dsimp only [block4_out]
  unfold b4_g_28 b4_g_27 b4_g_26
  rw [getElem_setIfInBounds_ne _ (by decide) (by decide),
      getElem_setIfInBounds_eq _ (by decide),
      subImm_gpr_val (pcAt base 26) _ _ 0 29 104 (by decide),
      getElem_setIfInBounds_ne _ (by decide) (by decide)]
  change t.g[29] - 104#64 = _
  rw [fp]; bv_omega

theorem testArgs46 (base : BitVec 64) (d : BitVec 64) (fp : t.g[29] = t.sp + 400#64) :
    let u := block9_out base t.g t.sp t.fl t.V d
    u.g[0] = u.sp + 264#64 := by
  dsimp only [block9_out]
  unfold b9_g_46 b9_g_45 b9_g_44 b9_g_43
  rw [getElem_setIfInBounds_ne _ (by decide) (by decide),
      getElem_setIfInBounds_eq _ (by decide),
      subImm_gpr_val (pcAt base 44) _ _ 0 29 136 (by decide),
      getElem_setIfInBounds_ne _ (by decide) (by decide),
      getElem_setIfInBounds_ne _ (by decide) (by decide)]
  change t.g[29] - 136#64 = _
  rw [fp]; bv_omega

theorem testArgs64 (base : BitVec 64) (fp : t.g[29] = t.sp + 400#64) :
    let u := block14_out base t.g t.sp t.fl t.V
    u.g[0] = u.sp + 232#64 := by
  dsimp only [block14_out]
  unfold b14_g_64
  rw [getElem_setIfInBounds_eq _ (by decide),
      subImm_gpr_val (pcAt base 63) _ _ 0 29 168 (by decide)]
  change t.g[29] - 168#64 = _
  rw [fp]; bv_omega

theorem testArgs67 (base : BitVec 64) (fp : t.g[29] = t.sp + 400#64) :
    let u := block15_out base t.g t.sp t.fl t.V
    u.g[0] = u.sp + 232#64 := by
  dsimp only [block15_out]
  unfold b15_g_67 b15_g_66
  rw [getElem_setIfInBounds_eq _ (by decide),
      subImm_gpr_val (pcAt base 66) _ _ 0 29 168 (by decide),
      getElem_setIfInBounds_ne _ (by decide) (by decide)]
  change t.g[29] - 168#64 = _
  rw [fp]; bv_omega

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
