/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScIsZeroWalk
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Common

/-! Phase 2 joined proof for `ct_sc_is_zero` (8 instructions, straight-line):
connects the D2907-generated `CtScIsZeroWalk.walk_run` directly to the pure
math specification (`a.val = 0 ↔ x0 = 1#64`, else `0#64`) with full AAPCS64
callee-saved register and stack preservation. -/

open IsaWitness.Release.Export.KitL1 (selectU)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScIsZero
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.Forms.LogicalShift
open IsaWitness.Forms.Impl.Forms.AddSubImm
open IsaWitness.Forms.Impl.Forms.Conditional
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Math.Limbs4
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScIsZero
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScIsZeroWalk
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar
open KitMem KitL1 S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

private theorem or4_zero_iff (a : Limbs4) :
    ((a.d1 ||| a.d0) ||| (a.d2 ||| a.d3)) = 0#64 ↔ a.val = 0 := by
  have hcomm : ((a.d1 ||| a.d0) ||| (a.d2 ||| a.d3)) =
      (((a.d0 ||| a.d1) ||| a.d2) ||| a.d3) := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [BitVec.getLsbD_or]; cases a.d0.getLsbD k <;> cases a.d1.getLsbD k <;>
      cases a.d2.getLsbD k <;> cases a.d3.getLsbD k <;> rfl
  rw [hcomm, or4_eq_zero_iff]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    unfold Limbs4.val; simp [h0, h1, h2, h3]
  · intro hv
    unfold Limbs4.val at hv
    have h0 : a.d0.toNat = 0 := by omega
    have h1 : a.d1.toNat = 0 := by omega
    have h2 : a.d2.toNat = 0 := by omega
    have h3 : a.d3.toNat = 0 := by omega
    exact ⟨BitVec.eq_of_toNat_eq h0, BitVec.eq_of_toNat_eq h1,
           BitVec.eq_of_toNat_eq h2, BitVec.eq_of_toNat_eq h3⟩

/-- Concrete instruction fields for `ct_sc_is_zero` (indices `0..6`). -/
private def f0 : LdpOffset.Fields := ⟨1#1, 0#7, 9#5, 0#5, 8#5⟩
private def f1 : LdpOffset.Fields := ⟨1#1, 2#7, 11#5, 0#5, 10#5⟩
private def f2 : Orr.Fields := ⟨1#1, 0#2, 8#5, 0#6, 9#5, 8#5⟩
private def f3 : Orr.Fields := ⟨1#1, 0#2, 11#5, 0#6, 10#5, 9#5⟩
private def f4 : Orr.Fields := ⟨1#1, 0#2, 9#5, 0#6, 8#5, 8#5⟩
private def f5 : AddSubImm.Fields := ⟨1#1, 31#5, 8#5, 0#12, 0#1⟩
private def f6 : Csinc.Fields := ⟨0#1, 31#5, 1#4, 31#5, 0#5⟩

/-! Closed per-word `Continues` certificates (zero context vars for fast kernel reduction). -/
private theorem cont0 : Continues (words 0) :=
  continues_mem_of_decide (words 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cont1 : Continues (words 1) :=
  continues_mem_of_decide (words 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cont2 : Continues (words 2) :=
  continues_of_decide (words 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cont3 : Continues (words 3) :=
  continues_of_decide (words 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cont4 : Continues (words 4) :=
  continues_of_decide (words 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cont5 : Continues (words 5) :=
  continues_of_decide (words 5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem cont6 : Continues (words 6) :=
  continues_of_decide (words 6) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- State-indexed invariant for `ct_sc_is_zero` (`0..7`). -/
def Inv (ptr : BitVec 64) (a : Limbs4) (g₀ : Vector (BitVec 64) 31) (sp₀ : BitVec 64) :
    Nat → State → Prop
  | 0, s => HasLimbs4 s ptr a ∧ s.regs.gpr[0] = ptr ∧ FramePreserved g₀ sp₀ s
  | 1, s => HasLimbs4 s ptr a ∧ s.regs.gpr[0] = ptr ∧
            s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = a.d1 ∧ FramePreserved g₀ sp₀ s
  | 2, s => HasLimbs4 s ptr a ∧
            s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = a.d1 ∧
            s.regs.gpr[10] = a.d2 ∧ s.regs.gpr[11] = a.d3 ∧ FramePreserved g₀ sp₀ s
  | 3, s => HasLimbs4 s ptr a ∧
            s.regs.gpr[8] = (a.d1 ||| a.d0) ∧
            s.regs.gpr[10] = a.d2 ∧ s.regs.gpr[11] = a.d3 ∧ FramePreserved g₀ sp₀ s
  | 4, s => HasLimbs4 s ptr a ∧
            s.regs.gpr[8] = (a.d1 ||| a.d0) ∧
            s.regs.gpr[9] = (a.d2 ||| a.d3) ∧ FramePreserved g₀ sp₀ s
  | 5, s => HasLimbs4 s ptr a ∧
            s.regs.gpr[8] = ((a.d1 ||| a.d0) ||| (a.d2 ||| a.d3)) ∧ FramePreserved g₀ sp₀ s
  | 6, s => HasLimbs4 s ptr a ∧
            s.regs.PSTATE.Z = (if ((a.d1 ||| a.d0) ||| (a.d2 ||| a.d3)) = 0#64 then 1#1 else 0#1) ∧
            FramePreserved g₀ sp₀ s
  | _, s => HasLimbs4 s ptr a ∧
            s.regs.gpr[0] = (if a.val = 0 then 1#64 else 0#64) ∧
            FramePreserved g₀ sp₀ s

/-- Joined Phase 2 contract for `ct_sc_is_zero`: from entry (`pcAt base 0`) to `ret` (`pcAt base 7`),
computes `x0 = (if a.val = 0 then 1#64 else 0#64)` while preserving memory, `SP_EL0`, `x30`,
and callee-saved `x19..x29`. Uses the D2907-generated `CtScIsZeroWalk.walk_run`. -/
theorem ct_sc_is_zero_contract (E : Env) (good : E.Safe)
    (hdet : ∀ p w₁ w₂, E.code p w₁ → E.code p w₂ → w₁ = w₂)
    (base : BitVec 64) (hcode : CodeAt E base listing)
    (ptr : BitVec 64) (a : Limbs4) (g₀ : Vector (BitVec 64) 31) (sp₀ : BitVec 64) :
    Contract E (pcAt base 0) (pcAt base (count - 1))
      (Inv ptr a g₀ sp₀ 0) (Inv ptr a g₀ sp₀ (count - 1)) := by
  refine walk_run E base (Inv ptr a g₀ sp₀) ?_
  intro i hi
  have hmem : E.code (pcAt base i) (words i) := hcode i (Nat.lt_of_succ_lt hi)
  have hnext : E.code (pcAt base (i + 1)) (words (i + 1)) := hcode (i + 1) hi
  match i with
  | 0 =>
    intro s hAt hInv
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨hL, hx0, hFr⟩ := hInv
    have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal f0.Rn s.regs + LdpOffset.offset f0 = ptr := by
      rw [baseVal_gpr (by decide), show LdpOffset.offset f0 = 0#64 by decide]; simp [f0, hx0]
    have hg : PairGuard s (words 0) f0 a.d0 a.d1 :=
      ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel,
       by decide, by decide, by decide +kernel, avoids_of_continues cont0,
       cur.bt, by intro h; simp [f0] at h, hbase ▸ hL.1⟩
    obtain ⟨t, _, _, res⟩ := pairOff cur.ready hg
    obtain ⟨run, hAt'⟩ := stepPairLoad good hmem hnext hpc cur cont0 res (by rw [res.pc, hpc]; exact pcAt_step base entry 0)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hgpr : t.regs.gpr = (s.regs.gpr.setIfInBounds 8 a.d0).setIfInBounds 9 a.d1 := res.gpr
    refine ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' res.frame, ?_, ?_, ?_, ?_⟩
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx0
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)]
    · rw [hgpr, gpr_set_eq (by decide)]
    · exact framePreserved_set2 hFr res.sp hgpr (Or.inl (by decide)) (Or.inl (by decide))
  | 1 =>
    intro s hAt hInv
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨hL, hx0, hx8, hx9, hFr⟩ := hInv
    have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal f1.Rn s.regs + LdpOffset.offset f1 = ptr + 16#64 := by
      rw [baseVal_gpr (by decide), show LdpOffset.offset f1 = 16#64 by decide]; simp [f1, hx0]
    have hg : PairGuard s (words 1) f1 a.d2 a.d3 :=
      ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel,
       by decide, by decide, by decide +kernel, avoids_of_continues cont1,
       cur.bt, by intro h; simp [f1] at h, hbase ▸ hL.2⟩
    obtain ⟨t, _, _, res⟩ := pairOff cur.ready hg
    obtain ⟨run, hAt'⟩ := stepPairLoad good hmem hnext hpc cur cont1 res (by rw [res.pc, hpc]; exact pcAt_step base entry 1)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hgpr : t.regs.gpr = (s.regs.gpr.setIfInBounds 10 a.d2).setIfInBounds 11 a.d3 := res.gpr
    refine ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' res.frame, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx8
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact hx9
    · rw [hgpr, gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)]
    · rw [hgpr, gpr_set_eq (by decide)]
    · exact framePreserved_set2 hFr res.sp hgpr (Or.inl (by decide)) (Or.inl (by decide))
  | 2 =>
    intro s hAt hInv
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨hL, hx8, hx9, hx10, hx11, hFr⟩ := hInv
    have hg := regGuardOfCursor cur (by decide +kernel) cont2
    obtain ⟨t, _, _, res⟩ := orr cur.ready hg f2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont2 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 2)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hval : orrValue s f2 = a.d1 ||| a.d0 := by
      rw [f2, orrX_val s 8#5 9#5 8#5 (by decide) (by decide)]; change s.regs.gpr[9] ||| s.regs.gpr[8] = _; rw [hx9, hx8]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 (a.d1 ||| a.d0) := by
      have h := res.out.2.1; rw [hval] at h; exact h
    refine ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q), ?_, ?_, ?_, ?_⟩
    · rw [hgpr, gpr_set_eq (by decide)]
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx10
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx11
    · exact framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))
  | 3 =>
    intro s hAt hInv
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨hL, hx8, hx10, hx11, hFr⟩ := hInv
    have hg := regGuardOfCursor cur (by decide +kernel) cont3
    obtain ⟨t, _, _, res⟩ := orr cur.ready hg f3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont3 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 3)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hval : orrValue s f3 = a.d2 ||| a.d3 := by
      rw [f3, orrX_val s 11#5 10#5 9#5 (by decide) (by decide)]; change s.regs.gpr[10] ||| s.regs.gpr[11] = _; rw [hx10, hx11]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 9 (a.d2 ||| a.d3) := by
      have h := res.out.2.1; rw [hval] at h; exact h
    refine ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q), ?_, ?_, ?_⟩
    · rw [hgpr, gpr_set_ne (by decide) (by decide)]; exact hx8
    · rw [hgpr, gpr_set_eq (by decide)]
    · exact framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))
  | 4 =>
    intro s hAt hInv
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨hL, hx8, hx9, hFr⟩ := hInv
    have hg := regGuardOfCursor cur (by decide +kernel) cont4
    obtain ⟨t, _, _, res⟩ := orr cur.ready hg f4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont4 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 4)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hval : orrValue s f4 = (a.d1 ||| a.d0) ||| (a.d2 ||| a.d3) := by
      rw [f4, orrX_val s 9#5 8#5 8#5 (by decide) (by decide)]; change s.regs.gpr[8] ||| s.regs.gpr[9] = _; rw [hx8, hx9]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 8 ((a.d1 ||| a.d0) ||| (a.d2 ||| a.d3)) := by
      have h := res.out.2.1; rw [hval] at h; exact h
    refine ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q), ?_, ?_⟩
    · rw [hgpr, gpr_set_eq (by decide)]
    · exact framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))
  | 5 =>
    intro s hAt hInv
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨hL, hx8, hFr⟩ := hInv
    have hg := regGuardOfCursor cur (by decide +kernel) cont5
    obtain ⟨t, _, _, res⟩ := subsImm cur.ready hg f5 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont5 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 5)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    refine ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q), ?_, ?_⟩
    · rw [res.out.2.2.1.2.1, f5, subsImm0_z s 8#5 31#5 (by decide)]; change (if s.regs.gpr[8] = 0#64 then 1#1 else 0#1) = _; rw [hx8]
    · exact framePreserved_set hFr res.out.2.2.2.1 res.out.2.1 (Or.inr rfl)
  | 6 =>
    intro s hAt hInv
    obtain ⟨hpc, cur⟩ := at_cursor hAt hmem hdet
    obtain ⟨hL, hZ, hFr⟩ := hInv
    have hg := regGuardOfCursor cur (by decide +kernel) cont6
    obtain ⟨t, _, _, res⟩ := csinc cur.ready hg f6 (by decide +kernel) (by decide +kernel)
    obtain ⟨run, hAt'⟩ := stepReg good hmem hnext hpc cur cont6 res (by rw [res.out.1, hpc]; exact pcAt_step base entry 6)
    obtain ⟨_, cur'⟩ := at_cursor hAt' hnext hdet
    have hval : selectU true false (Csinc.operands f6) (projRegs s) =
        if a.val = 0 then 1#64 else 0#64 := by
      rw [f6, csinc_cset_eq s cur.ready.el 0#5, hZ]
      by_cases h0 : a.val = 0
      · have hor : ((a.d1 ||| a.d0) ||| (a.d2 ||| a.d3)) = 0#64 := (or4_zero_iff a).mpr h0
        simp [h0, hor]
      · have hor : ((a.d1 ||| a.d0) ||| (a.d2 ||| a.d3)) ≠ 0#64 := fun h => h0 ((or4_zero_iff a).mp h)
        simp [h0, hor]
    have hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds 0 (if a.val = 0 then 1#64 else 0#64) := by
      have h := res.out.2.1; rw [hval] at h; exact h
    refine ⟨1, t, run, hAt', hasLimbs4_of_noWrite hL run cur' (fun q _ => res.frame q), ?_, ?_⟩
    · rw [hgpr, gpr_set_eq (by decide)]
    · exact framePreserved_set hFr res.out.2.2.2.1 hgpr (Or.inl (by decide))
  | i + 7 => exact absurd hi (by change ¬ (i + 7 + 1 < 8); omega)

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScIsZero
end
