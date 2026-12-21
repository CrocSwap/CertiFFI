/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.InvSpill

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScInv
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScInvBlocks
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SnapEval
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScMul (Disjoint64 patchLimbs4 patchStack48 ct_sc_mul_ret_contract)
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScSqrN
open CertiFFI.Math.Limbs4
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open SvebM1b
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- Output of the function, with scratch memory existentially hidden and the
caller-visible registers x19 through x30 restored. -/
def Result (s : State) (sp : W) (orig : Regs) (start : Bytes) (a : ScLimbs) (t : State) :=
  ∃ (g : Regs) (T : Bytes),
    (∀ (i : Nat) (hi : i < 31), 19 ≤ i → g[i]'hi = orig[i]'hi) ∧
    (∀ q, Disjoint64 (sp + (-512#64)) 512 q 1 → T q = start q) ∧
    atState s g sp none (patchLimbs4 T orig[0] a) t

private theorem undo {sp p : W} (h : sp + (-400#64) = p) : p + BitVec.setWidth 64 400#12 = sp := by bv_omega

private theorem baseEq {sp p : W} (h : sp + (-400#64) = p) : sp + (-512#64) = p + (-112#64) := by bv_omega

private theorem excluded {p b : W} (h : Disjoint64 (p + (-112#64)) 512 b 32)
    {i : Nat} (hi : 112 + i + 16 ≤ 512) (j : Nat) (hj : j + 16 ≤ 32) :
    Disjoint64 (b + BitVec.ofNat 64 j) 16 (p + BitVec.ofNat 64 i) 16 :=
  revDisj (slice h hi hj)

private theorem restore (base : W) (g orig : Regs) (p : W) (V : Bytes) (a : ScLimbs)
    (hr : ∀ (i : Nat) (hi : i < 31), 21 ≤ i → i ≤ 27 → g[i]'hi = orig[i]'hi) :
 ∀ (i : Nat) (hi : i < 31), 19 ≤ i →
      (b78_g_330 base g p none V a.d0 a.d1 orig[28] orig[29] orig[30] a.d2 a.d3 orig[20] orig[19])[i]'hi = orig[i]'hi := by
    intro i hi lo
    unfold b78_g_330 b78_g_328 b78_g_326 b78_g_325 b78_g_324
    by_cases e19 : i = 19
    · subst i
      rw [gpr_set_eq (by decide)]
    by_cases e20 : i = 20
    · subst i
      rw [gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)]
    by_cases e30 : i = 30
    · subst i
      rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)]
    by_cases e29 : i = 29
    · subst i
      rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)]
    by_cases e28 : i = 28
    · subst i
      rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)]
      rfl
    rw [gpr_set_ne hi e19, gpr_set_ne hi e20, gpr_set_ne hi (by omega),
        gpr_set_ne hi (by omega), gpr_set_ne hi e30, gpr_set_ne hi e29,
        gpr_set_ne hi e28, gpr_set_ne hi (by omega), gpr_set_ne hi (by omega),
        hr i hi (by omega) (by omega)]

theorem epilogue {E : Env} {s : State} {base mul sq p sp : W} (c : Code E base mul sq)
    (orig g : Regs) (start V : Bytes) (a : ScLimbs) (hp : sp + (-400#64) = p)
    (h : Budget E s p) (d : Disjoint64 (p + (-112#64)) 512 orig[0] 32)
    (out : Output E s orig[0]) (r : Reads s V (slot p 2) a)
    (sv : Spill s p V orig) (frame : Beyond p start V) (h19 : g[19] = orig[0])
    (hr : ∀ (i : Nat) (hi : i < 31), 21 ≤ i → i ≤ 27 → g[i]'hi = orig[i]'hi) :
    Contract E (pcAt base 323) (pcAt base 331) (atState s g p none V)
      (Result s sp orig start a) := by
  have b := own h
  have al := b.alignBits 0 (by decide)
  rw [BitVec.add_zero] at al
  have high : slot p 2 + 16#64 = p + 80#64 := by unfold slot; bv_omega
  have rh := r.hi
  rw [high] at rh
  have e0 := excluded d (i := 80) (by decide) 0 (by decide)
  have e1 := excluded d (i := 384) (by decide) 0 (by decide)
  have e2 := excluded d (i := 384) (by decide) 16 (by decide)
  rw [BitVec.add_zero] at e0 e1
  have addr326 : baseOf (b78_g_326 base g p none V a.d0 a.d1 orig[28] orig[29] orig[30] a.d2 a.d3 orig[20] orig[19]) p 19#5 +
      LoadStore.StpOffset.offset ⟨1, 0, 9, 19, 8⟩ = orig[0] := by
    rw [baseOf_gpr _ _ 19#5 (by decide), show LoadStore.StpOffset.offset ⟨1, 0, 9, 19, 8⟩ = 0#64 by decide]
    simp only [BitVec.toNat_ofNat, BitVec.add_zero]
    unfold b78_g_326 b78_g_325 b78_g_324
    rw [gpr_set_ne (by decide) (by decide),
        gpr_set_ne (by decide) (by decide),
        gpr_set_ne (by decide) (by decide),
        gpr_set_ne (by decide) (by decide),
        gpr_set_ne (by decide) (by decide), h19]
  have addr328 : baseOf (b78_g_328 base g p none V a.d0 a.d1 orig[28] orig[29] orig[30] a.d2 a.d3 orig[20] orig[19]) p 19#5 +
      LoadStore.StpOffset.offset ⟨1, 2, 10, 19, 8⟩ = orig[0] + 16#64 := by
    rw [baseOf_gpr _ _ 19#5 (by decide), show LoadStore.StpOffset.offset ⟨1, 2, 10, 19, 8⟩ = 16#64 by decide]
    simp only [BitVec.toNat_ofNat]
    unfold b78_g_328 b78_g_326 b78_g_325 b78_g_324
    rw [gpr_set_ne (by decide) (by decide),
        gpr_set_ne (by decide) (by decide),
        gpr_set_ne (by decide) (by decide),
        gpr_set_ne (by decide) (by decide),
        gpr_set_ne (by decide) (by decide),
        gpr_set_ne (by decide) (by decide),
        gpr_set_ne (by decide) (by decide), h19]
  have low : b78_V_327 base g p none V a.d0 a.d1 orig[28] orig[29] orig[30] a.d2 a.d3 orig[20] orig[19] = putPair V orig[0] a.d0 a.d1 := by
    unfold b78_V_327
    rw [addr326, storeData64_onGpr _ 8#5 (by decide), storeData64_onGpr _ 9#5 (by decide)]
    simp only [BitVec.toNat_ofNat]
    unfold b78_g_326 b78_g_325 b78_g_324 putPair
    rw [gpr_set_ne (by decide) (by decide),
        gpr_set_ne (by decide) (by decide),
        gpr_set_ne (by decide) (by decide),
        gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide),
        gpr_set_ne (by decide) (by decide),
        gpr_set_ne (by decide) (by decide),
        gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)]
  have mem : b78_V_329 base g p none V a.d0 a.d1 orig[28] orig[29] orig[30] a.d2 a.d3 orig[20] orig[19] = patchLimbs4 V orig[0] a := by
    unfold b78_V_329
    rw [addr328, low, storeData64_onGpr _ 8#5 (by decide), storeData64_onGpr _ 10#5 (by decide)]
    simp only [BitVec.toNat_ofNat]
    unfold b78_g_328 patchLimbs4 putPair
    rw [gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide), gpr_set_eq (by decide)]
  have ok : Block78Ok E s base g p none V a.d0 a.d1 orig[28] orig[29] orig[30] a.d2 a.d3 orig[20] orig[19] := {
    hRead_323 := by
      simp only [baseOf, show (31#5 : BitVec 5).toNat = 31 by decide, ↓reduceIte]
      rw [show LoadStore.LdpOffset.offset ⟨1,8,9,31,8⟩ = 64#64 by decide]
      exact r.lo
    hSp_323 := fun _ => al
    hRead_324 := by
      simp only [baseOf, show (31#5 : BitVec 5).toNat = 31 by decide, ↓reduceIte]
      rw [show LoadStore.LdrImmU.offset ⟨1,46,31,28⟩ = 368#64 by decide]
      exact sv.x28
    hSp_324 := fun _ => al
    hRead_325 := by
      simp only [baseOf, show (31#5 : BitVec 5).toNat = 31 by decide, ↓reduceIte]
      rw [show LoadStore.LdpOffset.offset ⟨1,44,30,31,29⟩ = 352#64 by decide]
      exact sv.fp
    hSp_325 := fun _ => al
    hRead_327 := by
      simp only [baseOf, show (31#5 : BitVec 5).toNat = 31 by decide, ↓reduceIte]
      rw [show LoadStore.LdpOffset.offset ⟨1,10,10,31,8⟩ = 80#64 by decide]
      rw [low]; exact readOK_patch_disjoint rh e0
    hSp_327 := fun _ => al
    hRead_329 := by
      simp only [baseOf, show (31#5 : BitVec 5).toNat = 31 by decide, ↓reduceIte]
      rw [show LoadStore.LdpOffset.offset ⟨1,48,19,31,20⟩ = 384#64 by decide]
      rw [mem]; exact readOK_patch_disjoint (readOK_patch_disjoint sv.x20 e1) e2
    hSp_329 := fun _ => al
    hAl_324 := by
      simp only [baseOf, show (31#5 : BitVec 5).toNat = 31 by decide, ↓reduceIte]
      exact b.align8_at 46
    hWr_326 := by rw [addr326]; exact out.lo
    hAl_326 := by rw [addr326]; exact out.al
    hWr_328 := by rw [addr328]; exact out.hi
    hAl_328 := by rw [addr328]; exact out.ah
  }
  have stack : b78_sp_331 base g p none V a.d0 a.d1 orig[28] orig[29] orig[30] a.d2 a.d3 orig[20] orig[19] = sp := by
    unfold b78_sp_331
    rw [addSP]; exact undo hp
  have cal := restore base g orig p V a hr
  have body := block78 E c.good c.det s base g p none V a.d0 a.d1 orig[28] orig[29] orig[30] a.d2 a.d3 orig[20] orig[19] c.inv ok
  unfold block78_out atSnap at body
  rw [stack, mem] at body
  intro u hu st
  obtain ⟨n,t,run,atT,post⟩ := body u hu st
  refine ⟨n,t,run,atT,b78_g_330 base g p none V a.d0 a.d1 orig[28] orig[29] orig[30] a.d2 a.d3 orig[20] orig[19],V,cal,?_,post⟩
  rw [baseEq hp]
  exact frame

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScInv
end
