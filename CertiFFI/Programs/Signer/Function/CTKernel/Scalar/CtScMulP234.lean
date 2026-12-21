/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScMulBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SnapEval
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CondSubN
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.MulMath
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScMulP1
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math

/-! Phase 2 joined proof for `ct_sc_mul` (240 words, 268 straight-line instructions,
aliasing-safe): joins D2936-generated `CtScMulBlocks.block0` to `Scalar.Math.scMul`
via `Scalar.MulMath.mulModel_eq_scMul`, with full AAPCS64 callee-saved register (`x19..x30`),
`SP_EL0`, and 48-byte stack-frame + output memory accounting. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScMulP234

open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.KitL1
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Math.Limbs4
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScMul
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScMulBlocks
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CondSubN
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SnapEval
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.MulMath
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScMulP1
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open Sail ArmFull

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

private def p2_c107 (p : MulP1Out) : BitVec 1 := addCarry64 ((p.p4 * scC0)) (p.p0)
private def p2_v107 (p : MulP1Out) : BitVec 64 := ((p.p4 * scC0)) + (p.p0)
private def p2_v108 (p : MulP1Out) : BitVec 64 := hi64 (p.p4) (scC1)
private def p2_v110 (p : MulP1Out) : BitVec 64 := adcSum64 (p.p1) ((hi64 p.p4 scC0)) ((p2_c107 p))
private def p2_v111 (p : MulP1Out) : BitVec 64 := hi64 (p.p5) (scC0)
private def p2_c112 (p : MulP1Out) : BitVec 1 := addCarry64 ((p2_v110 p)) ((p.p4 * scC1))
private def p2_v112 (p : MulP1Out) : BitVec 64 := ((p2_v110 p)) + ((p.p4 * scC1))
private def p2_v113 (p : MulP1Out) : BitVec 64 := (p.p5) * (scC0)
private def p2_v114 (p : MulP1Out) : BitVec 64 := cset64 ((p2_c112 p))
private def p2_c115 (p : MulP1Out) : BitVec 1 := ltBit ((p2_v110 p)) (p.p1)
private def p2_v116 (p : MulP1Out) : BitVec 64 := (p.p2) + ((p2_v108 p))
private def p2_v117 (p : MulP1Out) : BitVec 64 := hi64 (p.p5) (scC1)
private def p2_v118 (p : MulP1Out) : BitVec 64 := cinc64CC ((p2_v116 p)) ((p2_c115 p))
private def p2_v119 (p : MulP1Out) : BitVec 64 := ((p2_v118 p)) + ((p2_v111 p))
private def p2_v120 (p : MulP1Out) : BitVec 64 := hi64 (p.p6) (scC0)
private def p2_c121 (p : MulP1Out) : BitVec 1 := addCarry64 ((p2_v112 p)) ((p2_v113 p))
private def p2_v121 (p : MulP1Out) : BitVec 64 := ((p2_v112 p)) + ((p2_v113 p))
private def p2_v122 (p : MulP1Out) : BitVec 64 := (p.p5) * (scC1)
private def p2_v123 (p : MulP1Out) : BitVec 64 := adcSum64 ((p2_v119 p)) ((p2_v114 p)) ((p2_c121 p))
private def p2_c124 (p : MulP1Out) : BitVec 1 := ltBit ((p2_v123 p)) (p.p2)
private def p2_v125 (p : MulP1Out) : BitVec 64 := (p.p3) + ((p2_v117 p))
private def p2_v126 (p : MulP1Out) : BitVec 64 := (p.p6) * (scC0)
private def p2_v127 (p : MulP1Out) : BitVec 64 := cset64CC ((p2_c124 p))
private def p2_c128 (p : MulP1Out) : BitVec 1 := addCarry64 ((p2_v123 p)) (p.p4)
private def p2_v128 (p : MulP1Out) : BitVec 64 := ((p2_v123 p)) + (p.p4)
private def p2_v129 (p : MulP1Out) : BitVec 64 := ((p2_v125 p)) + ((p2_v120 p))
private def p2_v131 (p : MulP1Out) : BitVec 64 := hi64 (p.p6) (scC1)
private def p2_v132 (p : MulP1Out) : BitVec 64 := adcSum64 ((p2_v129 p)) ((p2_v127 p)) ((p2_c128 p))
private def p2_c133 (p : MulP1Out) : BitVec 1 := addCarry64 ((p2_v128 p)) ((p2_v122 p))
private def p2_v133 (p : MulP1Out) : BitVec 64 := ((p2_v128 p)) + ((p2_v122 p))
private def p2_v134 (p : MulP1Out) : BitVec 64 := hi64 (p.p7) (scC0)
private def p2_v135 (p : MulP1Out) : BitVec 64 := cset64 ((p2_c133 p))
private def p2_c136 (p : MulP1Out) : BitVec 1 := addCarry64 ((p2_v133 p)) ((p2_v126 p))
private def p2_v136 (p : MulP1Out) : BitVec 64 := ((p2_v133 p)) + ((p2_v126 p))
private def p2_v137 (p : MulP1Out) : BitVec 64 := (p.p6) * (scC1)
private def p2_v138 (p : MulP1Out) : BitVec 64 := adcSum64 ((p2_v132 p)) ((p2_v135 p)) ((p2_c136 p))
private def p2_c139 (p : MulP1Out) : BitVec 1 := ltBit ((p2_v138 p)) (p.p3)
private def p2_v140 (p : MulP1Out) : BitVec 64 := (p.p6) + ((p2_v131 p))
private def p2_v141 (p : MulP1Out) : BitVec 64 := (p.p7) * (scC0)
private def p2_v142 (p : MulP1Out) : BitVec 64 := cset64CC ((p2_c139 p))
private def p2_c143 (p : MulP1Out) : BitVec 1 := addCarry64 ((p2_v138 p)) (p.p5)
private def p2_v143 (p : MulP1Out) : BitVec 64 := ((p2_v138 p)) + (p.p5)
private def p2_v144 (p : MulP1Out) : BitVec 64 := ((p2_v140 p)) + ((p2_v134 p))
private def p2_v145 (p : MulP1Out) : BitVec 64 := (p.p7) * (scC1)
private def p2_v146 (p : MulP1Out) : BitVec 64 := adcSum64 ((p2_v144 p)) ((p2_v142 p)) ((p2_c143 p))
private def p2_c147 (p : MulP1Out) : BitVec 1 := addCarry64 ((p2_v143 p)) ((p2_v137 p))
private def p2_v147 (p : MulP1Out) : BitVec 64 := ((p2_v143 p)) + ((p2_v137 p))
private def p2_v148 (p : MulP1Out) : BitVec 64 := cset64 ((p2_c147 p))
private def p2_c149 (p : MulP1Out) : BitVec 1 := addCarry64 ((p2_v147 p)) ((p2_v141 p))
private def p2_v149 (p : MulP1Out) : BitVec 64 := ((p2_v147 p)) + ((p2_v141 p))
private def p2_v150 (p : MulP1Out) : BitVec 64 := adcSum64 ((p2_v146 p)) ((p2_v148 p)) ((p2_c149 p))
private def p2_v151 (p : MulP1Out) : BitVec 64 := hi64 (p.p7) (scC1)
private def p2_c152 (p : MulP1Out) : BitVec 1 := ltBit ((p2_v150 p)) (p.p6)
private def p2_v153 (p : MulP1Out) : BitVec 64 := cset64CC ((p2_c152 p))
private def p2_c154 (p : MulP1Out) : BitVec 1 := addCarry64 ((p2_v150 p)) ((p2_v145 p))
private def p2_v154 (p : MulP1Out) : BitVec 64 := ((p2_v150 p)) + ((p2_v145 p))
private def p2_v155 (p : MulP1Out) : BitVec 64 := ((p2_v154 p)) * (scC0)
private def p2_v156 (p : MulP1Out) : BitVec 64 := hi64 ((p2_v154 p)) (scC0)
private def p2_v157 (p : MulP1Out) : BitVec 64 := (p.p7) + ((p2_v151 p))
private def p2_v158 (p : MulP1Out) : BitVec 64 := adcSum64 ((p2_v157 p)) ((p2_v153 p)) ((p2_c154 p))

private theorem p2_chunk_0 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4)
    (lo109 hi109 lo130 hi130 lo267 hi267 : BitVec 64) :
    let p := mulP1 a b
    (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[1]'(by decide) = (p2_v122 p) ∧ (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[3]'(by decide) = (p2_v123 p) ∧ (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[7]'(by decide) = (p2_v120 p) ∧ (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0 ∧ (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = scC1 ∧ (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = (p2_v121 p) ∧ (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[11]'(by decide) = (p2_v107 p) ∧ (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = p.p7 ∧ (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = p.p3 ∧ (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = p.p4 ∧ (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = p.p5 ∧ (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = p.p6 ∧ (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = (p2_v117 p) ∧ Sail.BitVec.extractLsb (b0_fl_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = (p2_c124 p) := by
  let p := mulP1 a b
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hc0, hc1, hm40, hh40, hm41⟩ := eval_p1 base g sp fl V a b lo109 hi109 lo130 hi130 lo267 hi267
  have h_108_11 : (b0_g_108 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[11]'(by decide) = p2_v107 p := by
    unfold b0_g_108; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 19#5 11#5 11#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hm40, hp0]; rfl
  have hf_108 : Sail.BitVec.extractLsb (b0_fl_108 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p2_c107 p := by
    unfold b0_fl_108; refine (addsShiftG_val_c _ 19#5 11#5 11#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hm40, hp0]; rfl
  have hg_108_15 : (b0_g_108 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = p.p4 := by
    unfold b0_g_108; rw [gpr_set_ne (by decide) (by decide)]; exact hp4
  have hg_108_9 : (b0_g_108 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = scC1 := by
    unfold b0_g_108; rw [gpr_set_ne (by decide) (by decide)]; exact hc1
  have h_109_2 : (b0_g_109 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[2]'(by decide) = p2_v108 p := by
    unfold b0_g_109; refine (gpr_set_eq (by decide)).trans ((umulhG_val _ 15#5 9#5 2#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_108_15, hg_108_9]; rfl
  have h_110_22 : (b0_g_110 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[22]'(by decide) = lo109 := by unfold b0_g_110; rw [gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)]
  have h_110_21 : (b0_g_110 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[21]'(by decide) = hi109 := by unfold b0_g_110; rw [gpr_set_eq (by decide)]
  have hg_110_10 : (b0_g_110 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = p.p1 := by
    unfold b0_g_110; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; unfold b0_g_109; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_108; rw [gpr_set_ne (by decide) (by decide)]; exact hp1
  have hg_110_7 : (b0_g_110 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[7]'(by decide) = (hi64 p.p4 scC0) := by
    unfold b0_g_110; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; unfold b0_g_109; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_108; rw [gpr_set_ne (by decide) (by decide)]; exact hh40
  have h_111_3 : (b0_g_111 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[3]'(by decide) = p2_v110 p := by
    unfold b0_g_111; refine (gpr_set_eq (by decide)).trans ((adcG_val _ _ 10#5 7#5 3#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_110_10, hg_110_7, hf_108]; rfl
  have hg_111_16 : (b0_g_111 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = p.p5 := by
    unfold b0_g_111; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_110; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; unfold b0_g_109; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_108; rw [gpr_set_ne (by decide) (by decide)]; exact hp5
  have hg_111_8 : (b0_g_111 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0 := by
    unfold b0_g_111; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_110; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; unfold b0_g_109; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_108; rw [gpr_set_ne (by decide) (by decide)]; exact hc0
  have h_112_4 : (b0_g_112 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[4]'(by decide) = p2_v111 p := by
    unfold b0_g_112; refine (gpr_set_eq (by decide)).trans ((umulhG_val _ 16#5 8#5 4#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_111_16, hg_111_8]; rfl
  have hg_112_3 : (b0_g_112 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[3]'(by decide) = (p2_v110 p) := by
    unfold b0_g_112; rw [gpr_set_ne (by decide) (by decide)]; exact h_111_3
  have hg_112_20 : (b0_g_112 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[20]'(by decide) = (p.p4 * scC1) := by
    unfold b0_g_112; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_111; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_110; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; unfold b0_g_109; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_108; rw [gpr_set_ne (by decide) (by decide)]; exact hm41
  have h_113_5 : (b0_g_113 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[5]'(by decide) = p2_v112 p := by
    unfold b0_g_113; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 3#5 20#5 5#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_112_3, hg_112_20]; rfl
  have hf_113 : Sail.BitVec.extractLsb (b0_fl_113 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p2_c112 p := by
    unfold b0_fl_113; refine (addsShiftG_val_c _ 3#5 20#5 5#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_112_3, hg_112_20]; rfl
  have hg_113_16 : (b0_g_113 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = p.p5 := by
    unfold b0_g_113; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_112; rw [gpr_set_ne (by decide) (by decide)]; exact hg_111_16
  have hg_113_8 : (b0_g_113 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0 := by
    unfold b0_g_113; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_112; rw [gpr_set_ne (by decide) (by decide)]; exact hg_111_8
  have h_114_6 : (b0_g_114 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[6]'(by decide) = p2_v113 p := by
    unfold b0_g_114; refine (gpr_set_eq (by decide)).trans ((mulG_val _ 16#5 8#5 6#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_113_16, hg_113_8]; rfl
  have h_115_19 : (b0_g_115 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[19]'(by decide) = p2_v114 p := by
    unfold b0_g_115; refine (gpr_set_eq (by decide)).trans ((csinc32G_hs_xzr_val _ _ _ _ 19#5).trans ?_); rw [hf_113]; rfl
  have hg_115_3 : (b0_g_115 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[3]'(by decide) = (p2_v110 p) := by
    unfold b0_g_115; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_114; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_113; rw [gpr_set_ne (by decide) (by decide)]; exact hg_112_3
  have hg_115_10 : (b0_g_115 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = p.p1 := by
    unfold b0_g_115; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_114; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_113; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_112; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_111; rw [gpr_set_ne (by decide) (by decide)]; exact hg_110_10
  have hf_116 : Sail.BitVec.extractLsb (b0_fl_116 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p2_c115 p := by
    unfold b0_fl_116; refine (subsShiftG_c _ 3#5 10#5 31#5 (by decide) (by decide)).trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_115_3, hg_115_10]; rfl
  have hg_116_12 : (b0_g_116 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = p.p2 := by
    unfold b0_g_116; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_115; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_114; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_113; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_112; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_111; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_110; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; unfold b0_g_109; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_108; rw [gpr_set_ne (by decide) (by decide)]; exact hp2
  have hg_116_2 : (b0_g_116 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[2]'(by decide) = (p2_v108 p) := by
    unfold b0_g_116; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_115; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_114; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_113; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_112; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_111; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_110; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact h_109_2
  have h_117_10 : (b0_g_117 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = p2_v116 p := by
    unfold b0_g_117; refine (gpr_set_eq (by decide)).trans ((addShiftG_val _ 12#5 2#5 10#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_116_12, hg_116_2]; rfl
  have hg_117_16 : (b0_g_117 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = p.p5 := by
    unfold b0_g_117; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_116; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_115; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_114; rw [gpr_set_ne (by decide) (by decide)]; exact hg_113_16
  have hg_117_9 : (b0_g_117 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = scC1 := by
    unfold b0_g_117; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_116; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_115; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_114; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_113; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_112; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_111; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_110; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; unfold b0_g_109; rw [gpr_set_ne (by decide) (by decide)]; exact hg_108_9
  have h_118_18 : (b0_g_118 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = p2_v117 p := by
    unfold b0_g_118; refine (gpr_set_eq (by decide)).trans ((umulhG_val _ 16#5 9#5 18#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_117_16, hg_117_9]; rfl
  have hg_118_10 : (b0_g_118 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = (p2_v116 p) := by
    unfold b0_g_118; rw [gpr_set_ne (by decide) (by decide)]; exact h_117_10
  have h_119_3 : (b0_g_119 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[3]'(by decide) = p2_v118 p := by
    unfold b0_g_119; refine (gpr_set_eq (by decide)).trans ((csincG_cc_val _ _ _ _ 10#5 3#5 (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_118_10, hf_116]; rfl
  have hg_119_4 : (b0_g_119 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[4]'(by decide) = (p2_v111 p) := by
    unfold b0_g_119; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_118; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_117; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_116; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_115; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_114; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_113; rw [gpr_set_ne (by decide) (by decide)]; exact h_112_4
  have h_120_3 : (b0_g_120 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[3]'(by decide) = p2_v119 p := by
    unfold b0_g_120; refine (gpr_set_eq (by decide)).trans ((addShiftG_val _ 3#5 4#5 3#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [h_119_3, hg_119_4]; rfl
  have hg_120_17 : (b0_g_120 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = p.p6 := by
    unfold b0_g_120; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_119; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_118; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_117; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_116; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_115; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_114; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_113; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_112; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_111; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_110; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; unfold b0_g_109; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_108; rw [gpr_set_ne (by decide) (by decide)]; exact hp6
  have hg_120_8 : (b0_g_120 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0 := by
    unfold b0_g_120; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_119; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_118; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_117; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_116; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_115; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_114; rw [gpr_set_ne (by decide) (by decide)]; exact hg_113_8
  have h_121_7 : (b0_g_121 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[7]'(by decide) = p2_v120 p := by
    unfold b0_g_121; refine (gpr_set_eq (by decide)).trans ((umulhG_val _ 17#5 8#5 7#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_120_17, hg_120_8]; rfl
  have hg_121_5 : (b0_g_121 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[5]'(by decide) = (p2_v112 p) := by
    unfold b0_g_121; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_120; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_119; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_118; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_117; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_116; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_115; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_114; rw [gpr_set_ne (by decide) (by decide)]; exact h_113_5
  have hg_121_6 : (b0_g_121 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[6]'(by decide) = (p2_v113 p) := by
    unfold b0_g_121; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_120; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_119; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_118; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_117; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_116; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_115; rw [gpr_set_ne (by decide) (by decide)]; exact h_114_6
  have h_122_10 : (b0_g_122 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = p2_v121 p := by
    unfold b0_g_122; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 5#5 6#5 10#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_121_5, hg_121_6]; rfl
  have hf_122 : Sail.BitVec.extractLsb (b0_fl_122 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p2_c121 p := by
    unfold b0_fl_122; refine (addsShiftG_val_c _ 5#5 6#5 10#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_121_5, hg_121_6]; rfl
  have hg_122_16 : (b0_g_122 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = p.p5 := by
    unfold b0_g_122; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_121; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_120; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_119; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_118; rw [gpr_set_ne (by decide) (by decide)]; exact hg_117_16
  have hg_122_9 : (b0_g_122 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = scC1 := by
    unfold b0_g_122; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_121; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_120; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_119; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_118; rw [gpr_set_ne (by decide) (by decide)]; exact hg_117_9
  have h_123_1 : (b0_g_123 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[1]'(by decide) = p2_v122 p := by
    unfold b0_g_123; refine (gpr_set_eq (by decide)).trans ((mulG_val _ 16#5 9#5 1#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_122_16, hg_122_9]; rfl
  have hg_123_3 : (b0_g_123 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[3]'(by decide) = (p2_v119 p) := by
    unfold b0_g_123; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_122; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_121; rw [gpr_set_ne (by decide) (by decide)]; exact h_120_3
  have hg_123_19 : (b0_g_123 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[19]'(by decide) = (p2_v114 p) := by
    unfold b0_g_123; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_122; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_121; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_120; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_119; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_118; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_117; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_116; rw [gpr_set_ne (by decide) (by decide)]; exact h_115_19
  have h_124_3 : (b0_g_124 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[3]'(by decide) = p2_v123 p := by
    unfold b0_g_124; refine (gpr_set_eq (by decide)).trans ((adcG_val _ _ 3#5 19#5 3#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_123_3, hg_123_19, hf_122]; rfl
  have hg_124_12 : (b0_g_124 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = p.p2 := by
    unfold b0_g_124; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_123; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_122; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_121; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_120; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_119; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_118; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_117; rw [gpr_set_ne (by decide) (by decide)]; exact hg_116_12
  have hf_125 : Sail.BitVec.extractLsb (b0_fl_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p2_c124 p := by
    unfold b0_fl_125; refine (subsShiftG_c _ 3#5 12#5 31#5 (by decide) (by decide)).trans ?_; simp only [BitVec.toNat_ofNat]; rw [h_124_3, hg_124_12]; rfl
  have hg_125_1 : (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[1]'(by decide) = (p2_v122 p) := by
    unfold b0_g_125; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_124; rw [gpr_set_ne (by decide) (by decide)]; exact h_123_1
  have hg_125_3 : (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[3]'(by decide) = (p2_v123 p) := by
    unfold b0_g_125; rw [gpr_set_ne (by decide) (by decide)]; exact h_124_3
  have hg_125_7 : (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[7]'(by decide) = (p2_v120 p) := by
    unfold b0_g_125; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_124; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_123; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_122; rw [gpr_set_ne (by decide) (by decide)]; exact h_121_7
  have hg_125_8 : (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0 := by
    unfold b0_g_125; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_124; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_123; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_122; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_121; rw [gpr_set_ne (by decide) (by decide)]; exact hg_120_8
  have hg_125_9 : (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = scC1 := by
    unfold b0_g_125; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_124; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_123; rw [gpr_set_ne (by decide) (by decide)]; exact hg_122_9
  have hg_125_10 : (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = (p2_v121 p) := by
    unfold b0_g_125; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_124; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_123; rw [gpr_set_ne (by decide) (by decide)]; exact h_122_10
  have hg_125_11 : (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[11]'(by decide) = (p2_v107 p) := by
    unfold b0_g_125; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_124; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_123; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_122; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_121; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_120; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_119; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_118; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_117; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_116; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_115; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_114; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_113; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_112; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_111; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_110; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; unfold b0_g_109; rw [gpr_set_ne (by decide) (by decide)]; exact h_108_11
  have hg_125_13 : (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = p.p7 := by
    unfold b0_g_125; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_124; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_123; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_122; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_121; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_120; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_119; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_118; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_117; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_116; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_115; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_114; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_113; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_112; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_111; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_110; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; unfold b0_g_109; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_108; rw [gpr_set_ne (by decide) (by decide)]; exact hp7
  have hg_125_14 : (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = p.p3 := by
    unfold b0_g_125; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_124; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_123; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_122; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_121; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_120; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_119; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_118; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_117; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_116; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_115; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_114; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_113; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_112; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_111; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_110; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; unfold b0_g_109; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_108; rw [gpr_set_ne (by decide) (by decide)]; exact hp3
  have hg_125_15 : (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = p.p4 := by
    unfold b0_g_125; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_124; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_123; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_122; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_121; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_120; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_119; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_118; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_117; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_116; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_115; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_114; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_113; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_112; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_111; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_110; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; unfold b0_g_109; rw [gpr_set_ne (by decide) (by decide)]; exact hg_108_15
  have hg_125_16 : (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = p.p5 := by
    unfold b0_g_125; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_124; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_123; rw [gpr_set_ne (by decide) (by decide)]; exact hg_122_16
  have hg_125_17 : (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = p.p6 := by
    unfold b0_g_125; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_124; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_123; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_122; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_121; rw [gpr_set_ne (by decide) (by decide)]; exact hg_120_17
  have hg_125_18 : (b0_g_125 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = (p2_v117 p) := by
    unfold b0_g_125; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_124; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_123; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_122; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_121; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_120; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_119; rw [gpr_set_ne (by decide) (by decide)]; exact h_118_18
  exact ⟨hg_125_1, hg_125_3, hg_125_7, hg_125_8, hg_125_9, hg_125_10, hg_125_11, hg_125_13, hg_125_14, hg_125_15, hg_125_16, hg_125_17, hg_125_18, hf_125⟩

private theorem p2_chunk_1 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4)
    (lo109 hi109 lo130 hi130 lo267 hi267 : BitVec 64) :
    let p := mulP1 a b
    (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[1]'(by decide) = (p2_v138 p) ∧ (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[2]'(by decide) = (p2_v141 p) ∧ (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[4]'(by decide) = (p2_v137 p) ∧ (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0 ∧ (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = scC1 ∧ (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = (p2_v121 p) ∧ (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[11]'(by decide) = (p2_v107 p) ∧ (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = (p2_v136 p) ∧ (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = p.p7 ∧ (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = (p2_v134 p) ∧ (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = p.p5 ∧ (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = p.p6 ∧ (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = (p2_v140 p) ∧ Sail.BitVec.extractLsb (b0_fl_140 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = (p2_c139 p) := by
  let p := mulP1 a b
  obtain ⟨in_r_1, in_r_3, in_r_7, in_r_8, in_r_9, in_r_10, in_r_11, in_r_13, in_r_14, in_r_15, in_r_16, in_r_17, in_r_18, in_f_125⟩ := p2_chunk_0 base g sp fl V a b lo109 hi109 lo130 hi130 lo267 hi267
  have h_126_12 : (b0_g_126 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = p2_v125 p := by
    unfold b0_g_126; refine (gpr_set_eq (by decide)).trans ((addShiftG_val _ 14#5 18#5 12#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [in_r_14, in_r_18]; rfl
  have hg_126_17 : (b0_g_126 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = p.p6 := by
    unfold b0_g_126; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_17
  have hg_126_8 : (b0_g_126 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0 := by
    unfold b0_g_126; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_8
  have h_127_2 : (b0_g_127 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[2]'(by decide) = p2_v126 p := by
    unfold b0_g_127; refine (gpr_set_eq (by decide)).trans ((mulG_val _ 17#5 8#5 2#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_126_17, hg_126_8]; rfl
  have h_128_5 : (b0_g_128 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[5]'(by decide) = p2_v127 p := by
    unfold b0_g_128; refine (gpr_set_eq (by decide)).trans ((csinc32G_cc_xzr_val _ _ _ _ 5#5).trans ?_); rw [in_f_125]; rfl
  have hg_128_3 : (b0_g_128 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[3]'(by decide) = (p2_v123 p) := by
    unfold b0_g_128; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_127; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_126; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_3
  have hg_128_15 : (b0_g_128 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = p.p4 := by
    unfold b0_g_128; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_127; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_126; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_15
  have h_129_15 : (b0_g_129 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = p2_v128 p := by
    unfold b0_g_129; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 3#5 15#5 15#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_128_3, hg_128_15]; rfl
  have hf_129 : Sail.BitVec.extractLsb (b0_fl_129 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p2_c128 p := by
    unfold b0_fl_129; refine (addsShiftG_val_c _ 3#5 15#5 15#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_128_3, hg_128_15]; rfl
  have hg_129_12 : (b0_g_129 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = (p2_v125 p) := by
    unfold b0_g_129; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_128; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_127; rw [gpr_set_ne (by decide) (by decide)]; exact h_126_12
  have hg_129_7 : (b0_g_129 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[7]'(by decide) = (p2_v120 p) := by
    unfold b0_g_129; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_128; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_127; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_126; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_7
  have h_130_12 : (b0_g_130 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = p2_v129 p := by
    unfold b0_g_130; refine (gpr_set_eq (by decide)).trans ((addShiftG_val _ 12#5 7#5 12#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_129_12, hg_129_7]; rfl
  have h_131_20 : (b0_g_131 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[20]'(by decide) = lo130 := by unfold b0_g_131; rw [gpr_set_ne (by decide) (by decide), gpr_set_eq (by decide)]
  have h_131_19 : (b0_g_131 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[19]'(by decide) = hi130 := by unfold b0_g_131; rw [gpr_set_eq (by decide)]
  have hg_131_17 : (b0_g_131 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = p.p6 := by
    unfold b0_g_131; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; unfold b0_g_130; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_129; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_128; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_127; rw [gpr_set_ne (by decide) (by decide)]; exact hg_126_17
  have hg_131_9 : (b0_g_131 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = scC1 := by
    unfold b0_g_131; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; unfold b0_g_130; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_129; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_128; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_127; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_126; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_9
  have h_132_18 : (b0_g_132 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = p2_v131 p := by
    unfold b0_g_132; refine (gpr_set_eq (by decide)).trans ((umulhG_val _ 17#5 9#5 18#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_131_17, hg_131_9]; rfl
  have hg_132_12 : (b0_g_132 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = (p2_v129 p) := by
    unfold b0_g_132; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_131; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; exact h_130_12
  have hg_132_5 : (b0_g_132 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[5]'(by decide) = (p2_v127 p) := by
    unfold b0_g_132; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_131; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; unfold b0_g_130; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_129; rw [gpr_set_ne (by decide) (by decide)]; exact h_128_5
  have h_133_3 : (b0_g_133 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[3]'(by decide) = p2_v132 p := by
    unfold b0_g_133; refine (gpr_set_eq (by decide)).trans ((adcG_val _ _ 12#5 5#5 3#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_132_12, hg_132_5, hf_129]; rfl
  have hg_133_15 : (b0_g_133 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = (p2_v128 p) := by
    unfold b0_g_133; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_132; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_131; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; unfold b0_g_130; rw [gpr_set_ne (by decide) (by decide)]; exact h_129_15
  have hg_133_1 : (b0_g_133 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[1]'(by decide) = (p2_v122 p) := by
    unfold b0_g_133; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_132; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_131; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; unfold b0_g_130; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_129; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_128; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_127; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_126; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_1
  have h_134_12 : (b0_g_134 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = p2_v133 p := by
    unfold b0_g_134; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 15#5 1#5 12#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_133_15, hg_133_1]; rfl
  have hf_134 : Sail.BitVec.extractLsb (b0_fl_134 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p2_c133 p := by
    unfold b0_fl_134; refine (addsShiftG_val_c _ 15#5 1#5 12#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_133_15, hg_133_1]; rfl
  have hg_134_13 : (b0_g_134 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = p.p7 := by
    unfold b0_g_134; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_133; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_132; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_131; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; unfold b0_g_130; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_129; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_128; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_127; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_126; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_13
  have hg_134_8 : (b0_g_134 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0 := by
    unfold b0_g_134; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_133; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_132; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_131; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; unfold b0_g_130; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_129; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_128; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_127; rw [gpr_set_ne (by decide) (by decide)]; exact hg_126_8
  have h_135_15 : (b0_g_135 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = p2_v134 p := by
    unfold b0_g_135; refine (gpr_set_eq (by decide)).trans ((umulhG_val _ 13#5 8#5 15#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_134_13, hg_134_8]; rfl
  have h_136_1 : (b0_g_136 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[1]'(by decide) = p2_v135 p := by
    unfold b0_g_136; refine (gpr_set_eq (by decide)).trans ((csinc32G_hs_xzr_val _ _ _ _ 1#5).trans ?_); rw [hf_134]; rfl
  have hg_136_12 : (b0_g_136 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = (p2_v133 p) := by
    unfold b0_g_136; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_135; rw [gpr_set_ne (by decide) (by decide)]; exact h_134_12
  have hg_136_2 : (b0_g_136 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[2]'(by decide) = (p2_v126 p) := by
    unfold b0_g_136; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_135; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_134; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_133; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_132; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_131; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; unfold b0_g_130; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_129; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_128; rw [gpr_set_ne (by decide) (by decide)]; exact h_127_2
  have h_137_12 : (b0_g_137 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = p2_v136 p := by
    unfold b0_g_137; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 12#5 2#5 12#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_136_12, hg_136_2]; rfl
  have hf_137 : Sail.BitVec.extractLsb (b0_fl_137 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p2_c136 p := by
    unfold b0_fl_137; refine (addsShiftG_val_c _ 12#5 2#5 12#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_136_12, hg_136_2]; rfl
  have hg_137_17 : (b0_g_137 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = p.p6 := by
    unfold b0_g_137; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_136; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_135; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_134; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_133; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_132; rw [gpr_set_ne (by decide) (by decide)]; exact hg_131_17
  have hg_137_9 : (b0_g_137 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = scC1 := by
    unfold b0_g_137; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_136; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_135; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_134; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_133; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_132; rw [gpr_set_ne (by decide) (by decide)]; exact hg_131_9
  have h_138_4 : (b0_g_138 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[4]'(by decide) = p2_v137 p := by
    unfold b0_g_138; refine (gpr_set_eq (by decide)).trans ((mulG_val _ 17#5 9#5 4#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_137_17, hg_137_9]; rfl
  have hg_138_3 : (b0_g_138 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[3]'(by decide) = (p2_v132 p) := by
    unfold b0_g_138; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_137; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_136; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_135; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_134; rw [gpr_set_ne (by decide) (by decide)]; exact h_133_3
  have hg_138_1 : (b0_g_138 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[1]'(by decide) = (p2_v135 p) := by
    unfold b0_g_138; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_137; rw [gpr_set_ne (by decide) (by decide)]; exact h_136_1
  have h_139_1 : (b0_g_139 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[1]'(by decide) = p2_v138 p := by
    unfold b0_g_139; refine (gpr_set_eq (by decide)).trans ((adcG_val _ _ 3#5 1#5 1#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_138_3, hg_138_1, hf_137]; rfl
  have hg_139_14 : (b0_g_139 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = p.p3 := by
    unfold b0_g_139; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_138; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_137; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_136; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_135; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_134; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_133; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_132; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_131; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; unfold b0_g_130; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_129; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_128; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_127; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_126; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_14
  have hf_140 : Sail.BitVec.extractLsb (b0_fl_140 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p2_c139 p := by
    unfold b0_fl_140; refine (subsShiftG_c _ 1#5 14#5 31#5 (by decide) (by decide)).trans ?_; simp only [BitVec.toNat_ofNat]; rw [h_139_1, hg_139_14]; rfl
  have hg_140_17 : (b0_g_140 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = p.p6 := by
    unfold b0_g_140; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_139; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_138; rw [gpr_set_ne (by decide) (by decide)]; exact hg_137_17
  have hg_140_18 : (b0_g_140 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = (p2_v131 p) := by
    unfold b0_g_140; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_139; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_138; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_137; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_136; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_135; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_134; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_133; rw [gpr_set_ne (by decide) (by decide)]; exact h_132_18
  have h_141_18 : (b0_g_141 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = p2_v140 p := by
    unfold b0_g_141; refine (gpr_set_eq (by decide)).trans ((addShiftG_val _ 17#5 18#5 18#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_140_17, hg_140_18]; rfl
  have hg_141_13 : (b0_g_141 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = p.p7 := by
    unfold b0_g_141; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_140; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_139; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_138; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_137; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_136; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_135; rw [gpr_set_ne (by decide) (by decide)]; exact hg_134_13
  have hg_141_8 : (b0_g_141 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0 := by
    unfold b0_g_141; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_140; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_139; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_138; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_137; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_136; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_135; rw [gpr_set_ne (by decide) (by decide)]; exact hg_134_8
  have h_142_2 : (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[2]'(by decide) = p2_v141 p := by
    unfold b0_g_142; refine (gpr_set_eq (by decide)).trans ((mulG_val _ 13#5 8#5 2#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_141_13, hg_141_8]; rfl
  have hg_142_1 : (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[1]'(by decide) = (p2_v138 p) := by
    unfold b0_g_142; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_141; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_140; rw [gpr_set_ne (by decide) (by decide)]; exact h_139_1
  have hg_142_4 : (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[4]'(by decide) = (p2_v137 p) := by
    unfold b0_g_142; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_141; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_140; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_139; rw [gpr_set_ne (by decide) (by decide)]; exact h_138_4
  have hg_142_8 : (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0 := by
    unfold b0_g_142; rw [gpr_set_ne (by decide) (by decide)]; exact hg_141_8
  have hg_142_9 : (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = scC1 := by
    unfold b0_g_142; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_141; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_140; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_139; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_138; rw [gpr_set_ne (by decide) (by decide)]; exact hg_137_9
  have hg_142_10 : (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = (p2_v121 p) := by
    unfold b0_g_142; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_141; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_140; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_139; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_138; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_137; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_136; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_135; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_134; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_133; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_132; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_131; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; unfold b0_g_130; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_129; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_128; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_127; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_126; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_10
  have hg_142_11 : (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[11]'(by decide) = (p2_v107 p) := by
    unfold b0_g_142; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_141; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_140; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_139; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_138; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_137; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_136; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_135; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_134; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_133; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_132; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_131; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; unfold b0_g_130; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_129; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_128; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_127; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_126; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_11
  have hg_142_12 : (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = (p2_v136 p) := by
    unfold b0_g_142; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_141; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_140; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_139; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_138; rw [gpr_set_ne (by decide) (by decide)]; exact h_137_12
  have hg_142_13 : (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = p.p7 := by
    unfold b0_g_142; rw [gpr_set_ne (by decide) (by decide)]; exact hg_141_13
  have hg_142_15 : (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = (p2_v134 p) := by
    unfold b0_g_142; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_141; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_140; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_139; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_138; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_137; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_136; rw [gpr_set_ne (by decide) (by decide)]; exact h_135_15
  have hg_142_16 : (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = p.p5 := by
    unfold b0_g_142; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_141; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_140; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_139; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_138; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_137; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_136; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_135; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_134; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_133; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_132; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_131; rw [gpr_set_ne (by decide) (by decide), gpr_set_ne (by decide) (by decide)]; unfold b0_g_130; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_129; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_128; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_127; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_126; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_16
  have hg_142_17 : (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = p.p6 := by
    unfold b0_g_142; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_141; rw [gpr_set_ne (by decide) (by decide)]; exact hg_140_17
  have hg_142_18 : (b0_g_142 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = (p2_v140 p) := by
    unfold b0_g_142; rw [gpr_set_ne (by decide) (by decide)]; exact h_141_18
  exact ⟨hg_142_1, h_142_2, hg_142_4, hg_142_8, hg_142_9, hg_142_10, hg_142_11, hg_142_12, hg_142_13, hg_142_15, hg_142_16, hg_142_17, hg_142_18, hf_140⟩

private theorem p2_eq_mulP2 (p : MulP1Out) :
    let q := mulP2 p
    p2_v107 p = q.q0 ∧ p2_v121 p = q.q1 ∧ p2_v136 p = q.q2 ∧ p2_v149 p = q.q3 ∧
    p2_v154 p = q.q4 ∧ p2_v158 p = q.q5 ∧
    p2_v155 p = q.q4 * scC0 ∧ p2_v156 p = hi64 q.q4 scC0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_p2 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4)
    (lo109 hi109 lo130 hi130 lo267 hi267 : BitVec 64) :
    let g159 := (b0_g_159 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)
    let q := mulP2 (mulP1 a b)
    g159[11]'(by decide) = q.q0 ∧ g159[10]'(by decide) = q.q1 ∧ g159[12]'(by decide) = q.q2 ∧ g159[15]'(by decide) = q.q3 ∧
    g159[14]'(by decide) = q.q4 ∧ g159[16]'(by decide) = q.q5 ∧ g159[13]'(by decide) = q.p7 ∧
    g159[8]'(by decide) = scC0 ∧ g159[9]'(by decide) = scC1 ∧
    g159[1]'(by decide) = q.q4 * scC0 ∧ g159[18]'(by decide) = hi64 q.q4 scC0 := by
  let p := mulP1 a b
  obtain ⟨in_r_1, in_r_2, in_r_4, in_r_8, in_r_9, in_r_10, in_r_11, in_r_12, in_r_13, in_r_15, in_r_16, in_r_17, in_r_18, in_f_140⟩ := p2_chunk_1 base g sp fl V a b lo109 hi109 lo130 hi130 lo267 hi267
  have h_143_14 : (b0_g_143 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = p2_v142 p := by
    unfold b0_g_143; refine (gpr_set_eq (by decide)).trans ((csinc32G_cc_xzr_val _ _ _ _ 14#5).trans ?_); rw [in_f_140]; rfl
  have hg_143_1 : (b0_g_143 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[1]'(by decide) = (p2_v138 p) := by
    unfold b0_g_143; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_1
  have hg_143_16 : (b0_g_143 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = p.p5 := by
    unfold b0_g_143; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_16
  have h_144_16 : (b0_g_144 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = p2_v143 p := by
    unfold b0_g_144; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 1#5 16#5 16#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_143_1, hg_143_16]; rfl
  have hf_144 : Sail.BitVec.extractLsb (b0_fl_144 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p2_c143 p := by
    unfold b0_fl_144; refine (addsShiftG_val_c _ 1#5 16#5 16#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_143_1, hg_143_16]; rfl
  have hg_144_18 : (b0_g_144 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = (p2_v140 p) := by
    unfold b0_g_144; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_143; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_18
  have hg_144_15 : (b0_g_144 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = (p2_v134 p) := by
    unfold b0_g_144; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_143; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_15
  have h_145_15 : (b0_g_145 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = p2_v144 p := by
    unfold b0_g_145; refine (gpr_set_eq (by decide)).trans ((addShiftG_val _ 18#5 15#5 15#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_144_18, hg_144_15]; rfl
  have hg_145_13 : (b0_g_145 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = p.p7 := by
    unfold b0_g_145; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_144; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_143; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_13
  have hg_145_9 : (b0_g_145 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = scC1 := by
    unfold b0_g_145; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_144; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_143; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_9
  have h_146_18 : (b0_g_146 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = p2_v145 p := by
    unfold b0_g_146; refine (gpr_set_eq (by decide)).trans ((mulG_val _ 13#5 9#5 18#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_145_13, hg_145_9]; rfl
  have hg_146_15 : (b0_g_146 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = (p2_v144 p) := by
    unfold b0_g_146; rw [gpr_set_ne (by decide) (by decide)]; exact h_145_15
  have hg_146_14 : (b0_g_146 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = (p2_v142 p) := by
    unfold b0_g_146; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_145; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_144; rw [gpr_set_ne (by decide) (by decide)]; exact h_143_14
  have h_147_14 : (b0_g_147 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = p2_v146 p := by
    unfold b0_g_147; refine (gpr_set_eq (by decide)).trans ((adcG_val _ _ 15#5 14#5 14#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_146_15, hg_146_14, hf_144]; rfl
  have hg_147_16 : (b0_g_147 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = (p2_v143 p) := by
    unfold b0_g_147; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_146; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_145; rw [gpr_set_ne (by decide) (by decide)]; exact h_144_16
  have hg_147_4 : (b0_g_147 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[4]'(by decide) = (p2_v137 p) := by
    unfold b0_g_147; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_146; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_145; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_144; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_143; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_4
  have h_148_15 : (b0_g_148 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = p2_v147 p := by
    unfold b0_g_148; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 16#5 4#5 15#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_147_16, hg_147_4]; rfl
  have hf_148 : Sail.BitVec.extractLsb (b0_fl_148 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p2_c147 p := by
    unfold b0_fl_148; refine (addsShiftG_val_c _ 16#5 4#5 15#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_147_16, hg_147_4]; rfl
  have h_149_16 : (b0_g_149 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = p2_v148 p := by
    unfold b0_g_149; refine (gpr_set_eq (by decide)).trans ((csinc32G_hs_xzr_val _ _ _ _ 16#5).trans ?_); rw [hf_148]; rfl
  have hg_149_15 : (b0_g_149 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = (p2_v147 p) := by
    unfold b0_g_149; rw [gpr_set_ne (by decide) (by decide)]; exact h_148_15
  have hg_149_2 : (b0_g_149 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[2]'(by decide) = (p2_v141 p) := by
    unfold b0_g_149; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_148; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_147; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_146; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_145; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_144; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_143; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_2
  have h_150_15 : (b0_g_150 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = p2_v149 p := by
    unfold b0_g_150; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 15#5 2#5 15#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_149_15, hg_149_2]; rfl
  have hf_150 : Sail.BitVec.extractLsb (b0_fl_150 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p2_c149 p := by
    unfold b0_fl_150; refine (addsShiftG_val_c _ 15#5 2#5 15#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_149_15, hg_149_2]; rfl
  have hg_150_14 : (b0_g_150 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = (p2_v146 p) := by
    unfold b0_g_150; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_149; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_148; rw [gpr_set_ne (by decide) (by decide)]; exact h_147_14
  have hg_150_16 : (b0_g_150 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = (p2_v148 p) := by
    unfold b0_g_150; rw [gpr_set_ne (by decide) (by decide)]; exact h_149_16
  have h_151_14 : (b0_g_151 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = p2_v150 p := by
    unfold b0_g_151; refine (gpr_set_eq (by decide)).trans ((adcG_val _ _ 14#5 16#5 14#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_150_14, hg_150_16, hf_150]; rfl
  have hg_151_13 : (b0_g_151 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = p.p7 := by
    unfold b0_g_151; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_150; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_149; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_148; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_147; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_146; rw [gpr_set_ne (by decide) (by decide)]; exact hg_145_13
  have hg_151_9 : (b0_g_151 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = scC1 := by
    unfold b0_g_151; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_150; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_149; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_148; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_147; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_146; rw [gpr_set_ne (by decide) (by decide)]; exact hg_145_9
  have h_152_16 : (b0_g_152 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = p2_v151 p := by
    unfold b0_g_152; refine (gpr_set_eq (by decide)).trans ((umulhG_val _ 13#5 9#5 16#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_151_13, hg_151_9]; rfl
  have hg_152_14 : (b0_g_152 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = (p2_v150 p) := by
    unfold b0_g_152; rw [gpr_set_ne (by decide) (by decide)]; exact h_151_14
  have hg_152_17 : (b0_g_152 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = p.p6 := by
    unfold b0_g_152; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_151; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_150; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_149; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_148; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_147; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_146; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_145; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_144; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_143; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_17
  have hf_153 : Sail.BitVec.extractLsb (b0_fl_153 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p2_c152 p := by
    unfold b0_fl_153; refine (subsShiftG_c _ 14#5 17#5 31#5 (by decide) (by decide)).trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_152_14, hg_152_17]; rfl
  have h_154_17 : (b0_g_154 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = p2_v153 p := by
    unfold b0_g_154; refine (gpr_set_eq (by decide)).trans ((csinc32G_cc_xzr_val _ _ _ _ 17#5).trans ?_); rw [hf_153]; rfl
  have hg_154_14 : (b0_g_154 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = (p2_v150 p) := by
    unfold b0_g_154; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_153; rw [gpr_set_ne (by decide) (by decide)]; exact hg_152_14
  have hg_154_18 : (b0_g_154 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = (p2_v145 p) := by
    unfold b0_g_154; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_153; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_152; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_151; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_150; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_149; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_148; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_147; rw [gpr_set_ne (by decide) (by decide)]; exact h_146_18
  have h_155_14 : (b0_g_155 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = p2_v154 p := by
    unfold b0_g_155; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 14#5 18#5 14#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_154_14, hg_154_18]; rfl
  have hf_155 : Sail.BitVec.extractLsb (b0_fl_155 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p2_c154 p := by
    unfold b0_fl_155; refine (addsShiftG_val_c _ 14#5 18#5 14#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_154_14, hg_154_18]; rfl
  have hg_155_8 : (b0_g_155 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0 := by
    unfold b0_g_155; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_154; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_153; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_152; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_151; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_150; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_149; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_148; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_147; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_146; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_145; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_144; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_143; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_8
  have h_156_1 : (b0_g_156 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[1]'(by decide) = p2_v155 p := by
    unfold b0_g_156; refine (gpr_set_eq (by decide)).trans ((mulG_val _ 14#5 8#5 1#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [h_155_14, hg_155_8]; rfl
  have hg_156_14 : (b0_g_156 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = (p2_v154 p) := by
    unfold b0_g_156; rw [gpr_set_ne (by decide) (by decide)]; exact h_155_14
  have hg_156_8 : (b0_g_156 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0 := by
    unfold b0_g_156; rw [gpr_set_ne (by decide) (by decide)]; exact hg_155_8
  have h_157_18 : (b0_g_157 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = p2_v156 p := by
    unfold b0_g_157; refine (gpr_set_eq (by decide)).trans ((umulhG_val _ 14#5 8#5 18#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_156_14, hg_156_8]; rfl
  have hg_157_13 : (b0_g_157 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = p.p7 := by
    unfold b0_g_157; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_156; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_155; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_154; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_153; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_152; rw [gpr_set_ne (by decide) (by decide)]; exact hg_151_13
  have hg_157_16 : (b0_g_157 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = (p2_v151 p) := by
    unfold b0_g_157; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_156; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_155; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_154; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_153; rw [gpr_set_ne (by decide) (by decide)]; exact h_152_16
  have h_158_16 : (b0_g_158 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = p2_v157 p := by
    unfold b0_g_158; refine (gpr_set_eq (by decide)).trans ((addShiftG_val _ 13#5 16#5 16#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_157_13, hg_157_16]; rfl
  have hg_158_17 : (b0_g_158 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = (p2_v153 p) := by
    unfold b0_g_158; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_157; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_156; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_155; rw [gpr_set_ne (by decide) (by decide)]; exact h_154_17
  have h_159_16 : (b0_g_159 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = p2_v158 p := by
    unfold b0_g_159; refine (gpr_set_eq (by decide)).trans ((adcG_val _ _ 16#5 17#5 16#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [h_158_16, hg_158_17, hf_155]; rfl
  have hg_159_11 : (b0_g_159 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[11]'(by decide) = (p2_v107 p) := by
    unfold b0_g_159; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_158; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_157; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_156; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_155; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_154; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_153; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_152; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_151; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_150; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_149; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_148; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_147; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_146; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_145; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_144; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_143; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_11
  have hg_159_10 : (b0_g_159 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = (p2_v121 p) := by
    unfold b0_g_159; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_158; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_157; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_156; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_155; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_154; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_153; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_152; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_151; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_150; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_149; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_148; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_147; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_146; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_145; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_144; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_143; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_10
  have hg_159_12 : (b0_g_159 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = (p2_v136 p) := by
    unfold b0_g_159; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_158; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_157; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_156; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_155; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_154; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_153; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_152; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_151; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_150; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_149; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_148; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_147; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_146; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_145; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_144; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_143; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_12
  have hg_159_15 : (b0_g_159 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = (p2_v149 p) := by
    unfold b0_g_159; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_158; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_157; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_156; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_155; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_154; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_153; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_152; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_151; rw [gpr_set_ne (by decide) (by decide)]; exact h_150_15
  have hg_159_14 : (b0_g_159 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = (p2_v154 p) := by
    unfold b0_g_159; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_158; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_157; rw [gpr_set_ne (by decide) (by decide)]; exact hg_156_14
  have hg_159_13 : (b0_g_159 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = p.p7 := by
    unfold b0_g_159; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_158; rw [gpr_set_ne (by decide) (by decide)]; exact hg_157_13
  have hg_159_8 : (b0_g_159 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0 := by
    unfold b0_g_159; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_158; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_157; rw [gpr_set_ne (by decide) (by decide)]; exact hg_156_8
  have hg_159_9 : (b0_g_159 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = scC1 := by
    unfold b0_g_159; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_158; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_157; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_156; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_155; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_154; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_153; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_152; rw [gpr_set_ne (by decide) (by decide)]; exact hg_151_9
  have hg_159_1 : (b0_g_159 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[1]'(by decide) = (p2_v155 p) := by
    unfold b0_g_159; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_158; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_157; rw [gpr_set_ne (by decide) (by decide)]; exact h_156_1
  have hg_159_18 : (b0_g_159 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = (p2_v156 p) := by
    unfold b0_g_159; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_158; rw [gpr_set_ne (by decide) (by decide)]; exact h_157_18
  obtain ⟨e0, e1, e2, e3, e4, e5, em40, eh40⟩ := p2_eq_mulP2 p
  exact ⟨hg_159_11.trans e0, hg_159_10.trans e1, hg_159_12.trans e2, hg_159_15.trans e3, hg_159_14.trans e4, h_159_16.trans e5, hg_159_13, hg_159_8, hg_159_9, hg_159_1.trans em40, hg_159_18.trans eh40⟩

private def p3_v159 (q : MulP2Out) : BitVec 64 := (q.q4) * (scC1)
private def p3_c160 (q : MulP2Out) : BitVec 1 := addCarry64 (q.q0) ((q.q4 * scC0))
private def p3_v160 (q : MulP2Out) : BitVec 64 := (q.q0) + ((q.q4 * scC0))
private def p3_v161 (q : MulP2Out) : BitVec 64 := hi64 (q.q4) (scC1)
private def p3_v162 (q : MulP2Out) : BitVec 64 := adcSum64 (q.q1) ((hi64 q.q4 scC0)) ((p3_c160 q))
private def p3_v163 (q : MulP2Out) : BitVec 64 := hi64 (q.q5) (scC0)
private def p3_c164 (q : MulP2Out) : BitVec 1 := addCarry64 ((p3_v162 q)) ((p3_v159 q))
private def p3_v164 (q : MulP2Out) : BitVec 64 := ((p3_v162 q)) + ((p3_v159 q))
private def p3_v165 (q : MulP2Out) : BitVec 64 := (q.q5) * (scC0)
private def p3_v166 (q : MulP2Out) : BitVec 64 := cset64 ((p3_c164 q))
private def p3_c167 (q : MulP2Out) : BitVec 1 := ltBit ((p3_v162 q)) (q.q1)
private def p3_v168 (q : MulP2Out) : BitVec 64 := (q.q2) + ((p3_v161 q))
private def p3_v169 (q : MulP2Out) : BitVec 64 := hi64 (q.q5) (scC1)
private def p3_v170 (q : MulP2Out) : BitVec 64 := ((p3_v168 q)) + ((p3_v163 q))
private def p3_v171 (q : MulP2Out) : BitVec 64 := (q.q5) * (scC1)
private def p3_v172 (q : MulP2Out) : BitVec 64 := cinc64CC ((p3_v170 q)) ((p3_c167 q))
private def p3_c173 (q : MulP2Out) : BitVec 1 := addCarry64 ((p3_v164 q)) ((p3_v165 q))
private def p3_v173 (q : MulP2Out) : BitVec 64 := ((p3_v164 q)) + ((p3_v165 q))
private def p3_v174 (q : MulP2Out) : BitVec 64 := adcSum64 ((p3_v172 q)) ((p3_v166 q)) ((p3_c173 q))
private def p3_c175 (q : MulP2Out) : BitVec 1 := ltBit ((p3_v174 q)) (q.q2)
private def p3_v176 (q : MulP2Out) : BitVec 64 := cset64CC ((p3_c175 q))
private def p3_c177 (q : MulP2Out) : BitVec 1 := addCarry64 ((p3_v174 q)) (q.q4)
private def p3_v177 (q : MulP2Out) : BitVec 64 := ((p3_v174 q)) + (q.q4)
private def p3_v178 (q : MulP2Out) : BitVec 64 := (q.q3) + ((p3_v169 q))
private def p3_v179 (q : MulP2Out) : BitVec 64 := adcSum64 ((p3_v178 q)) ((p3_v176 q)) ((p3_c177 q))
private def p3_c180 (q : MulP2Out) : BitVec 1 := addCarry64 ((p3_v177 q)) ((p3_v171 q))
private def p3_v180 (q : MulP2Out) : BitVec 64 := ((p3_v177 q)) + ((p3_v171 q))
private def p3_v181 (q : MulP2Out) : BitVec 64 := cset64 ((p3_c180 q))
private def p3_c182 (q : MulP2Out) : BitVec 1 := ltBit (q.q5) (q.p7)
private def p3_v183 (q : MulP2Out) : BitVec 64 := cselCC (scC0) ((p3_c182 q))
private def p3_c184 (q : MulP2Out) : BitVec 1 := addCarry64 ((p3_v180 q)) ((p3_v183 q))
private def p3_v184 (q : MulP2Out) : BitVec 64 := ((p3_v180 q)) + ((p3_v183 q))
private def p3_v185 (q : MulP2Out) : BitVec 64 := adcSum64 ((p3_v179 q)) ((p3_v181 q)) ((p3_c184 q))
private def p3_c186 (q : MulP2Out) : BitVec 1 := ltBit ((p3_v185 q)) (q.q3)
private def p3_v187 (q : MulP2Out) : BitVec 64 := cset64CC ((p3_c186 q))
private def p3_c188 (q : MulP2Out) : BitVec 1 := ltBit (q.q5) (q.p7)
private def p3_v189 (q : MulP2Out) : BitVec 64 := cselCC (scC1) ((p3_c188 q))
private def p3_v190 (q : MulP2Out) : BitVec 64 := cinc64CC ((p3_v187 q)) ((p3_c188 q))
private def p3_c191 (q : MulP2Out) : BitVec 1 := addCarry64 ((p3_v185 q)) (q.q5)
private def p3_v191 (q : MulP2Out) : BitVec 64 := ((p3_v185 q)) + (q.q5)
private def p3_v192 (q : MulP2Out) : BitVec 64 := cset64 ((p3_c191 q))
private def p3_c193 (q : MulP2Out) : BitVec 1 := addCarry64 ((p3_v191 q)) ((p3_v189 q))
private def p3_v193 (q : MulP2Out) : BitVec 64 := ((p3_v191 q)) + ((p3_v189 q))
private def p3_v194 (q : MulP2Out) : BitVec 64 := adcSum64 ((p3_v190 q)) ((p3_v192 q)) ((p3_c193 q))

private theorem p3_chunk_0 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4)
    (lo109 hi109 lo130 hi130 lo267 hi267 : BitVec 64) :
    let q := mulP2 (mulP1 a b)
    (b0_g_177 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[4]'(by decide) = (p3_v169 q) ∧ (b0_g_177 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0 ∧ (b0_g_177 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = scC1 ∧ (b0_g_177 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = (p3_v174 q) ∧ (b0_g_177 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[11]'(by decide) = (p3_v160 q) ∧ (b0_g_177 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = (p3_v176 q) ∧ (b0_g_177 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = q.p7 ∧ (b0_g_177 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = q.q4 ∧ (b0_g_177 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = q.q3 ∧ (b0_g_177 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = q.q5 ∧ (b0_g_177 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = (p3_v171 q) ∧ (b0_g_177 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = (p3_v173 q) := by
  let q := mulP2 (mulP1 a b)
  obtain ⟨hq0, hq1, hq2, hq3, hq4, hq5, hp7, hc0, hc1, hm40, hh40⟩ := eval_p2 base g sp fl V a b lo109 hi109 lo130 hi130 lo267 hi267
  have h_160_2 : (b0_g_160 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[2]'(by decide) = p3_v159 q := by
    unfold b0_g_160; refine (gpr_set_eq (by decide)).trans ((mulG_val _ 14#5 9#5 2#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hq4, hc1]; rfl
  have hg_160_11 : (b0_g_160 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[11]'(by decide) = q.q0 := by
    unfold b0_g_160; rw [gpr_set_ne (by decide) (by decide)]; exact hq0
  have hg_160_1 : (b0_g_160 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[1]'(by decide) = (q.q4 * scC0) := by
    unfold b0_g_160; rw [gpr_set_ne (by decide) (by decide)]; exact hm40
  have h_161_11 : (b0_g_161 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[11]'(by decide) = p3_v160 q := by
    unfold b0_g_161; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 11#5 1#5 11#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_160_11, hg_160_1]; rfl
  have hf_161 : Sail.BitVec.extractLsb (b0_fl_161 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p3_c160 q := by
    unfold b0_fl_161; refine (addsShiftG_val_c _ 11#5 1#5 11#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_160_11, hg_160_1]; rfl
  have hg_161_14 : (b0_g_161 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = q.q4 := by
    unfold b0_g_161; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_160; rw [gpr_set_ne (by decide) (by decide)]; exact hq4
  have hg_161_9 : (b0_g_161 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = scC1 := by
    unfold b0_g_161; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_160; rw [gpr_set_ne (by decide) (by decide)]; exact hc1
  have h_162_3 : (b0_g_162 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[3]'(by decide) = p3_v161 q := by
    unfold b0_g_162; refine (gpr_set_eq (by decide)).trans ((umulhG_val _ 14#5 9#5 3#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_161_14, hg_161_9]; rfl
  have hg_162_10 : (b0_g_162 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = q.q1 := by
    unfold b0_g_162; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_161; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_160; rw [gpr_set_ne (by decide) (by decide)]; exact hq1
  have hg_162_18 : (b0_g_162 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = (hi64 q.q4 scC0) := by
    unfold b0_g_162; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_161; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_160; rw [gpr_set_ne (by decide) (by decide)]; exact hh40
  have h_163_18 : (b0_g_163 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = p3_v162 q := by
    unfold b0_g_163; refine (gpr_set_eq (by decide)).trans ((adcG_val _ _ 10#5 18#5 18#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_162_10, hg_162_18, hf_161]; rfl
  have hg_163_16 : (b0_g_163 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = q.q5 := by
    unfold b0_g_163; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_162; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_161; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_160; rw [gpr_set_ne (by decide) (by decide)]; exact hq5
  have hg_163_8 : (b0_g_163 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0 := by
    unfold b0_g_163; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_162; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_161; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_160; rw [gpr_set_ne (by decide) (by decide)]; exact hc0
  have h_164_17 : (b0_g_164 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = p3_v163 q := by
    unfold b0_g_164; refine (gpr_set_eq (by decide)).trans ((umulhG_val _ 16#5 8#5 17#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_163_16, hg_163_8]; rfl
  have hg_164_18 : (b0_g_164 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = (p3_v162 q) := by
    unfold b0_g_164; rw [gpr_set_ne (by decide) (by decide)]; exact h_163_18
  have hg_164_2 : (b0_g_164 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[2]'(by decide) = (p3_v159 q) := by
    unfold b0_g_164; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_163; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_162; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_161; rw [gpr_set_ne (by decide) (by decide)]; exact h_160_2
  have h_165_2 : (b0_g_165 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[2]'(by decide) = p3_v164 q := by
    unfold b0_g_165; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 18#5 2#5 2#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_164_18, hg_164_2]; rfl
  have hf_165 : Sail.BitVec.extractLsb (b0_fl_165 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p3_c164 q := by
    unfold b0_fl_165; refine (addsShiftG_val_c _ 18#5 2#5 2#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_164_18, hg_164_2]; rfl
  have hg_165_16 : (b0_g_165 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = q.q5 := by
    unfold b0_g_165; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_164; rw [gpr_set_ne (by decide) (by decide)]; exact hg_163_16
  have hg_165_8 : (b0_g_165 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0 := by
    unfold b0_g_165; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_164; rw [gpr_set_ne (by decide) (by decide)]; exact hg_163_8
  have h_166_1 : (b0_g_166 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[1]'(by decide) = p3_v165 q := by
    unfold b0_g_166; refine (gpr_set_eq (by decide)).trans ((mulG_val _ 16#5 8#5 1#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_165_16, hg_165_8]; rfl
  have h_167_5 : (b0_g_167 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[5]'(by decide) = p3_v166 q := by
    unfold b0_g_167; refine (gpr_set_eq (by decide)).trans ((csinc32G_hs_xzr_val _ _ _ _ 5#5).trans ?_); rw [hf_165]; rfl
  have hg_167_18 : (b0_g_167 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = (p3_v162 q) := by
    unfold b0_g_167; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_166; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_165; rw [gpr_set_ne (by decide) (by decide)]; exact hg_164_18
  have hg_167_10 : (b0_g_167 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = q.q1 := by
    unfold b0_g_167; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_166; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_165; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_164; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_163; rw [gpr_set_ne (by decide) (by decide)]; exact hg_162_10
  have hf_168 : Sail.BitVec.extractLsb (b0_fl_168 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p3_c167 q := by
    unfold b0_fl_168; refine (subsShiftG_c _ 18#5 10#5 31#5 (by decide) (by decide)).trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_167_18, hg_167_10]; rfl
  have hg_168_12 : (b0_g_168 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = q.q2 := by
    unfold b0_g_168; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_167; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_166; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_165; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_164; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_163; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_162; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_161; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_160; rw [gpr_set_ne (by decide) (by decide)]; exact hq2
  have hg_168_3 : (b0_g_168 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[3]'(by decide) = (p3_v161 q) := by
    unfold b0_g_168; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_167; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_166; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_165; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_164; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_163; rw [gpr_set_ne (by decide) (by decide)]; exact h_162_3
  have h_169_3 : (b0_g_169 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[3]'(by decide) = p3_v168 q := by
    unfold b0_g_169; refine (gpr_set_eq (by decide)).trans ((addShiftG_val _ 12#5 3#5 3#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_168_12, hg_168_3]; rfl
  have hg_169_16 : (b0_g_169 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = q.q5 := by
    unfold b0_g_169; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_168; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_167; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_166; rw [gpr_set_ne (by decide) (by decide)]; exact hg_165_16
  have hg_169_9 : (b0_g_169 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = scC1 := by
    unfold b0_g_169; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_168; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_167; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_166; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_165; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_164; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_163; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_162; rw [gpr_set_ne (by decide) (by decide)]; exact hg_161_9
  have h_170_4 : (b0_g_170 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[4]'(by decide) = p3_v169 q := by
    unfold b0_g_170; refine (gpr_set_eq (by decide)).trans ((umulhG_val _ 16#5 9#5 4#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_169_16, hg_169_9]; rfl
  have hg_170_3 : (b0_g_170 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[3]'(by decide) = (p3_v168 q) := by
    unfold b0_g_170; rw [gpr_set_ne (by decide) (by decide)]; exact h_169_3
  have hg_170_17 : (b0_g_170 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = (p3_v163 q) := by
    unfold b0_g_170; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_169; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_168; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_167; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_166; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_165; rw [gpr_set_ne (by decide) (by decide)]; exact h_164_17
  have h_171_10 : (b0_g_171 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = p3_v170 q := by
    unfold b0_g_171; refine (gpr_set_eq (by decide)).trans ((addShiftG_val _ 3#5 17#5 10#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_170_3, hg_170_17]; rfl
  have hg_171_16 : (b0_g_171 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = q.q5 := by
    unfold b0_g_171; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_170; rw [gpr_set_ne (by decide) (by decide)]; exact hg_169_16
  have hg_171_9 : (b0_g_171 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = scC1 := by
    unfold b0_g_171; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_170; rw [gpr_set_ne (by decide) (by decide)]; exact hg_169_9
  have h_172_17 : (b0_g_172 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = p3_v171 q := by
    unfold b0_g_172; refine (gpr_set_eq (by decide)).trans ((mulG_val _ 16#5 9#5 17#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_171_16, hg_171_9]; rfl
  have hg_172_10 : (b0_g_172 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = (p3_v170 q) := by
    unfold b0_g_172; rw [gpr_set_ne (by decide) (by decide)]; exact h_171_10
  have h_173_10 : (b0_g_173 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = p3_v172 q := by
    unfold b0_g_173; refine (gpr_set_eq (by decide)).trans ((csincG_cc_val _ _ _ _ 10#5 10#5 (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_172_10, hf_168]; rfl
  have hg_173_2 : (b0_g_173 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[2]'(by decide) = (p3_v164 q) := by
    unfold b0_g_173; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_172; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_171; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_170; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_169; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_168; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_167; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_166; rw [gpr_set_ne (by decide) (by decide)]; exact h_165_2
  have hg_173_1 : (b0_g_173 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[1]'(by decide) = (p3_v165 q) := by
    unfold b0_g_173; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_172; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_171; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_170; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_169; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_168; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_167; rw [gpr_set_ne (by decide) (by decide)]; exact h_166_1
  have h_174_18 : (b0_g_174 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = p3_v173 q := by
    unfold b0_g_174; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 2#5 1#5 18#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_173_2, hg_173_1]; rfl
  have hf_174 : Sail.BitVec.extractLsb (b0_fl_174 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p3_c173 q := by
    unfold b0_fl_174; refine (addsShiftG_val_c _ 2#5 1#5 18#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_173_2, hg_173_1]; rfl
  have hg_174_10 : (b0_g_174 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = (p3_v172 q) := by
    unfold b0_g_174; rw [gpr_set_ne (by decide) (by decide)]; exact h_173_10
  have hg_174_5 : (b0_g_174 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[5]'(by decide) = (p3_v166 q) := by
    unfold b0_g_174; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_173; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_172; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_171; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_170; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_169; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_168; rw [gpr_set_ne (by decide) (by decide)]; exact h_167_5
  have h_175_10 : (b0_g_175 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = p3_v174 q := by
    unfold b0_g_175; refine (gpr_set_eq (by decide)).trans ((adcG_val _ _ 10#5 5#5 10#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_174_10, hg_174_5, hf_174]; rfl
  have hg_175_12 : (b0_g_175 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = q.q2 := by
    unfold b0_g_175; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_174; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_173; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_172; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_171; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_170; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_169; rw [gpr_set_ne (by decide) (by decide)]; exact hg_168_12
  have hf_176 : Sail.BitVec.extractLsb (b0_fl_176 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p3_c175 q := by
    unfold b0_fl_176; refine (subsShiftG_c _ 10#5 12#5 31#5 (by decide) (by decide)).trans ?_; simp only [BitVec.toNat_ofNat]; rw [h_175_10, hg_175_12]; rfl
  have h_177_12 : (b0_g_177 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = p3_v176 q := by
    unfold b0_g_177; refine (gpr_set_eq (by decide)).trans ((csinc32G_cc_xzr_val _ _ _ _ 12#5).trans ?_); rw [hf_176]; rfl
  have hg_177_4 : (b0_g_177 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[4]'(by decide) = (p3_v169 q) := by
    unfold b0_g_177; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_176; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_175; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_174; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_173; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_172; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_171; rw [gpr_set_ne (by decide) (by decide)]; exact h_170_4
  have hg_177_8 : (b0_g_177 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0 := by
    unfold b0_g_177; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_176; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_175; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_174; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_173; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_172; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_171; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_170; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_169; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_168; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_167; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_166; rw [gpr_set_ne (by decide) (by decide)]; exact hg_165_8
  have hg_177_9 : (b0_g_177 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = scC1 := by
    unfold b0_g_177; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_176; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_175; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_174; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_173; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_172; rw [gpr_set_ne (by decide) (by decide)]; exact hg_171_9
  have hg_177_10 : (b0_g_177 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = (p3_v174 q) := by
    unfold b0_g_177; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_176; rw [gpr_set_ne (by decide) (by decide)]; exact h_175_10
  have hg_177_11 : (b0_g_177 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[11]'(by decide) = (p3_v160 q) := by
    unfold b0_g_177; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_176; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_175; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_174; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_173; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_172; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_171; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_170; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_169; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_168; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_167; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_166; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_165; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_164; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_163; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_162; rw [gpr_set_ne (by decide) (by decide)]; exact h_161_11
  have hg_177_13 : (b0_g_177 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = q.p7 := by
    unfold b0_g_177; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_176; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_175; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_174; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_173; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_172; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_171; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_170; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_169; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_168; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_167; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_166; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_165; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_164; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_163; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_162; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_161; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_160; rw [gpr_set_ne (by decide) (by decide)]; exact hp7
  have hg_177_14 : (b0_g_177 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = q.q4 := by
    unfold b0_g_177; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_176; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_175; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_174; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_173; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_172; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_171; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_170; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_169; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_168; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_167; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_166; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_165; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_164; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_163; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_162; rw [gpr_set_ne (by decide) (by decide)]; exact hg_161_14
  have hg_177_15 : (b0_g_177 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = q.q3 := by
    unfold b0_g_177; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_176; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_175; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_174; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_173; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_172; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_171; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_170; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_169; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_168; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_167; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_166; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_165; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_164; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_163; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_162; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_161; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_160; rw [gpr_set_ne (by decide) (by decide)]; exact hq3
  have hg_177_16 : (b0_g_177 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = q.q5 := by
    unfold b0_g_177; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_176; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_175; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_174; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_173; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_172; rw [gpr_set_ne (by decide) (by decide)]; exact hg_171_16
  have hg_177_17 : (b0_g_177 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = (p3_v171 q) := by
    unfold b0_g_177; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_176; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_175; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_174; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_173; rw [gpr_set_ne (by decide) (by decide)]; exact h_172_17
  have hg_177_18 : (b0_g_177 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = (p3_v173 q) := by
    unfold b0_g_177; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_176; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_175; rw [gpr_set_ne (by decide) (by decide)]; exact h_174_18
  exact ⟨hg_177_4, hg_177_8, hg_177_9, hg_177_10, hg_177_11, h_177_12, hg_177_13, hg_177_14, hg_177_15, hg_177_16, hg_177_17, hg_177_18⟩

private theorem p3_eq_mulP3 (q : MulP2Out) :
    let r := mulP3 q
    p3_v160 q = r.r0 ∧ p3_v173 q = r.r1 ∧ p3_v184 q = r.r2 ∧ p3_v193 q = r.r3 ∧ p3_v194 q = r.r4 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem eval_p3 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4)
    (lo109 hi109 lo130 hi130 lo267 hi267 : BitVec 64) :
    let g195 := (b0_g_195 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)
    let r := mulP3 (mulP2 (mulP1 a b))
    g195[11]'(by decide) = r.r0 ∧ g195[18]'(by decide) = r.r1 ∧ g195[10]'(by decide) = r.r2 ∧ g195[12]'(by decide) = r.r3 ∧
    g195[13]'(by decide) = r.r4 ∧ g195[8]'(by decide) = scC0 ∧ g195[9]'(by decide) = scC1 := by
  let q := mulP2 (mulP1 a b)
  obtain ⟨in_r_4, in_r_8, in_r_9, in_r_10, in_r_11, in_r_12, in_r_13, in_r_14, in_r_15, in_r_16, in_r_17, in_r_18⟩ := p3_chunk_0 base g sp fl V a b lo109 hi109 lo130 hi130 lo267 hi267
  have h_178_10 : (b0_g_178 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = p3_v177 q := by
    unfold b0_g_178; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 10#5 14#5 10#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [in_r_10, in_r_14]; rfl
  have hf_178 : Sail.BitVec.extractLsb (b0_fl_178 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p3_c177 q := by
    unfold b0_fl_178; refine (addsShiftG_val_c _ 10#5 14#5 10#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [in_r_10, in_r_14]; rfl
  have hg_178_15 : (b0_g_178 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = q.q3 := by
    unfold b0_g_178; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_15
  have hg_178_4 : (b0_g_178 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[4]'(by decide) = (p3_v169 q) := by
    unfold b0_g_178; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_4
  have h_179_14 : (b0_g_179 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = p3_v178 q := by
    unfold b0_g_179; refine (gpr_set_eq (by decide)).trans ((addShiftG_val _ 15#5 4#5 14#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_178_15, hg_178_4]; rfl
  have hg_179_12 : (b0_g_179 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = (p3_v176 q) := by
    unfold b0_g_179; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_178; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_12
  have h_180_12 : (b0_g_180 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = p3_v179 q := by
    unfold b0_g_180; refine (gpr_set_eq (by decide)).trans ((adcG_val _ _ 14#5 12#5 12#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [h_179_14, hg_179_12, hf_178]; rfl
  have hg_180_10 : (b0_g_180 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = (p3_v177 q) := by
    unfold b0_g_180; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_179; rw [gpr_set_ne (by decide) (by decide)]; exact h_178_10
  have hg_180_17 : (b0_g_180 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = (p3_v171 q) := by
    unfold b0_g_180; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_179; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_178; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_17
  have h_181_10 : (b0_g_181 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = p3_v180 q := by
    unfold b0_g_181; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 10#5 17#5 10#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_180_10, hg_180_17]; rfl
  have hf_181 : Sail.BitVec.extractLsb (b0_fl_181 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p3_c180 q := by
    unfold b0_fl_181; refine (addsShiftG_val_c _ 10#5 17#5 10#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_180_10, hg_180_17]; rfl
  have h_182_14 : (b0_g_182 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = p3_v181 q := by
    unfold b0_g_182; refine (gpr_set_eq (by decide)).trans ((csinc32G_hs_xzr_val _ _ _ _ 14#5).trans ?_); rw [hf_181]; rfl
  have hg_182_16 : (b0_g_182 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = q.q5 := by
    unfold b0_g_182; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_181; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_180; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_179; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_178; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_16
  have hg_182_13 : (b0_g_182 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = q.p7 := by
    unfold b0_g_182; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_181; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_180; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_179; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_178; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_13
  have hf_183 : Sail.BitVec.extractLsb (b0_fl_183 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p3_c182 q := by
    unfold b0_fl_183; refine (subsShiftG_c _ 16#5 13#5 31#5 (by decide) (by decide)).trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_182_16, hg_182_13]; rfl
  have hg_183_8 : (b0_g_183 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0 := by
    unfold b0_g_183; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_182; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_181; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_180; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_179; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_178; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_8
  have h_184_17 : (b0_g_184 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = p3_v183 q := by
    unfold b0_g_184; refine (gpr_set_eq (by decide)).trans ((cselG_cc_xzr_val _ _ _ _ 8#5 17#5 (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_183_8, hf_183]; rfl
  have hg_184_10 : (b0_g_184 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = (p3_v180 q) := by
    unfold b0_g_184; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_183; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_182; rw [gpr_set_ne (by decide) (by decide)]; exact h_181_10
  have h_185_10 : (b0_g_185 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = p3_v184 q := by
    unfold b0_g_185; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 10#5 17#5 10#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_184_10, h_184_17]; rfl
  have hf_185 : Sail.BitVec.extractLsb (b0_fl_185 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p3_c184 q := by
    unfold b0_fl_185; refine (addsShiftG_val_c _ 10#5 17#5 10#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_184_10, h_184_17]; rfl
  have hg_185_12 : (b0_g_185 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = (p3_v179 q) := by
    unfold b0_g_185; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_184; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_183; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_182; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_181; rw [gpr_set_ne (by decide) (by decide)]; exact h_180_12
  have hg_185_14 : (b0_g_185 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = (p3_v181 q) := by
    unfold b0_g_185; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_184; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_183; rw [gpr_set_ne (by decide) (by decide)]; exact h_182_14
  have h_186_12 : (b0_g_186 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = p3_v185 q := by
    unfold b0_g_186; refine (gpr_set_eq (by decide)).trans ((adcG_val _ _ 12#5 14#5 12#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_185_12, hg_185_14, hf_185]; rfl
  have hg_186_15 : (b0_g_186 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = q.q3 := by
    unfold b0_g_186; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_185; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_184; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_183; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_182; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_181; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_180; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_179; rw [gpr_set_ne (by decide) (by decide)]; exact hg_178_15
  have hf_187 : Sail.BitVec.extractLsb (b0_fl_187 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p3_c186 q := by
    unfold b0_fl_187; refine (subsShiftG_c _ 12#5 15#5 31#5 (by decide) (by decide)).trans ?_; simp only [BitVec.toNat_ofNat]; rw [h_186_12, hg_186_15]; rfl
  have h_188_14 : (b0_g_188 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = p3_v187 q := by
    unfold b0_g_188; refine (gpr_set_eq (by decide)).trans ((csinc32G_cc_xzr_val _ _ _ _ 14#5).trans ?_); rw [hf_187]; rfl
  have hg_188_16 : (b0_g_188 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = q.q5 := by
    unfold b0_g_188; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_187; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_186; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_185; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_184; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_183; rw [gpr_set_ne (by decide) (by decide)]; exact hg_182_16
  have hg_188_13 : (b0_g_188 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = q.p7 := by
    unfold b0_g_188; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_187; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_186; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_185; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_184; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_183; rw [gpr_set_ne (by decide) (by decide)]; exact hg_182_13
  have hf_189 : Sail.BitVec.extractLsb (b0_fl_189 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p3_c188 q := by
    unfold b0_fl_189; refine (subsShiftG_c _ 16#5 13#5 31#5 (by decide) (by decide)).trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_188_16, hg_188_13]; rfl
  have hg_189_9 : (b0_g_189 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = scC1 := by
    unfold b0_g_189; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_188; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_187; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_186; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_185; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_184; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_183; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_182; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_181; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_180; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_179; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_178; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_9
  have h_190_13 : (b0_g_190 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = p3_v189 q := by
    unfold b0_g_190; refine (gpr_set_eq (by decide)).trans ((cselG_cc_xzr_val _ _ _ _ 9#5 13#5 (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_189_9, hf_189]; rfl
  have hg_190_14 : (b0_g_190 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = (p3_v187 q) := by
    unfold b0_g_190; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_189; rw [gpr_set_ne (by decide) (by decide)]; exact h_188_14
  have h_191_14 : (b0_g_191 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = p3_v190 q := by
    unfold b0_g_191; refine (gpr_set_eq (by decide)).trans ((csincG_cc_val _ _ _ _ 14#5 14#5 (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_190_14, hf_189]; rfl
  have hg_191_12 : (b0_g_191 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = (p3_v185 q) := by
    unfold b0_g_191; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_190; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_189; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_188; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_187; rw [gpr_set_ne (by decide) (by decide)]; exact h_186_12
  have hg_191_16 : (b0_g_191 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = q.q5 := by
    unfold b0_g_191; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_190; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_189; rw [gpr_set_ne (by decide) (by decide)]; exact hg_188_16
  have h_192_12 : (b0_g_192 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = p3_v191 q := by
    unfold b0_g_192; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 12#5 16#5 12#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_191_12, hg_191_16]; rfl
  have hf_192 : Sail.BitVec.extractLsb (b0_fl_192 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p3_c191 q := by
    unfold b0_fl_192; refine (addsShiftG_val_c _ 12#5 16#5 12#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_191_12, hg_191_16]; rfl
  have h_193_15 : (b0_g_193 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = p3_v192 q := by
    unfold b0_g_193; refine (gpr_set_eq (by decide)).trans ((csinc32G_hs_xzr_val _ _ _ _ 15#5).trans ?_); rw [hf_192]; rfl
  have hg_193_12 : (b0_g_193 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = (p3_v191 q) := by
    unfold b0_g_193; rw [gpr_set_ne (by decide) (by decide)]; exact h_192_12
  have hg_193_13 : (b0_g_193 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = (p3_v189 q) := by
    unfold b0_g_193; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_192; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_191; rw [gpr_set_ne (by decide) (by decide)]; exact h_190_13
  have h_194_12 : (b0_g_194 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = p3_v193 q := by
    unfold b0_g_194; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 12#5 13#5 12#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_193_12, hg_193_13]; rfl
  have hf_194 : Sail.BitVec.extractLsb (b0_fl_194 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p3_c193 q := by
    unfold b0_fl_194; refine (addsShiftG_val_c _ 12#5 13#5 12#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_193_12, hg_193_13]; rfl
  have hg_194_14 : (b0_g_194 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = (p3_v190 q) := by
    unfold b0_g_194; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_193; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_192; rw [gpr_set_ne (by decide) (by decide)]; exact h_191_14
  have hg_194_15 : (b0_g_194 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = (p3_v192 q) := by
    unfold b0_g_194; rw [gpr_set_ne (by decide) (by decide)]; exact h_193_15
  have h_195_13 : (b0_g_195 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = p3_v194 q := by
    unfold b0_g_195; refine (gpr_set_eq (by decide)).trans ((adcG_val _ _ 14#5 15#5 13#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_194_14, hg_194_15, hf_194]; rfl
  have hg_195_11 : (b0_g_195 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[11]'(by decide) = (p3_v160 q) := by
    unfold b0_g_195; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_194; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_193; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_192; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_191; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_190; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_189; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_188; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_187; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_186; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_185; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_184; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_183; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_182; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_181; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_180; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_179; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_178; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_11
  have hg_195_18 : (b0_g_195 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = (p3_v173 q) := by
    unfold b0_g_195; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_194; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_193; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_192; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_191; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_190; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_189; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_188; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_187; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_186; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_185; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_184; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_183; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_182; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_181; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_180; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_179; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_178; rw [gpr_set_ne (by decide) (by decide)]; exact in_r_18
  have hg_195_10 : (b0_g_195 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = (p3_v184 q) := by
    unfold b0_g_195; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_194; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_193; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_192; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_191; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_190; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_189; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_188; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_187; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_186; rw [gpr_set_ne (by decide) (by decide)]; exact h_185_10
  have hg_195_12 : (b0_g_195 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = (p3_v193 q) := by
    unfold b0_g_195; rw [gpr_set_ne (by decide) (by decide)]; exact h_194_12
  have hg_195_8 : (b0_g_195 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0 := by
    unfold b0_g_195; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_194; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_193; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_192; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_191; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_190; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_189; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_188; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_187; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_186; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_185; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_184; rw [gpr_set_ne (by decide) (by decide)]; exact hg_183_8
  have hg_195_9 : (b0_g_195 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = scC1 := by
    unfold b0_g_195; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_194; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_193; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_192; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_191; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_190; rw [gpr_set_ne (by decide) (by decide)]; exact hg_189_9
  obtain ⟨e0, e1, e2, e3, e4⟩ := p3_eq_mulP3 q
  exact ⟨hg_195_11.trans e0, hg_195_18.trans e1, hg_195_10.trans e2, hg_195_12.trans e3, h_195_13.trans e4, hg_195_8, hg_195_9⟩

private def p4_v195 (r : MulP3Out) : BitVec 64 := (r.r4) * (scC1)
private def p4_v196 (r : MulP3Out) : BitVec 64 := hi64 (r.r4) (scC1)
private def p4_v197 (r : MulP3Out) : BitVec 64 := (r.r4) * (scC0)
private def p4_c198 (r : MulP3Out) : BitVec 1 := addCarry64 ((p4_v195 r)) (r.r1)
private def p4_v198 (r : MulP3Out) : BitVec 64 := ((p4_v195 r)) + (r.r1)
private def p4_v199 (r : MulP3Out) : BitVec 64 := hi64 (r.r4) (scC0)
private def p4_v200 (r : MulP3Out) : BitVec 64 := cinc64 ((p4_v196 r)) ((p4_c198 r))
private def p4_c201 (r : MulP3Out) : BitVec 1 := addCarry64 (r.r4) (r.r2)
private def p4_v201 (r : MulP3Out) : BitVec 64 := (r.r4) + (r.r2)
private def p4_v202 (r : MulP3Out) : BitVec 64 := cset64 ((p4_c201 r))
private def p4_c203 (r : MulP3Out) : BitVec 1 := addCarry64 ((p4_v197 r)) (r.r0)
private def p4_v203 (r : MulP3Out) : BitVec 64 := ((p4_v197 r)) + (r.r0)
private def p4_c204 (r : MulP3Out) : BitVec 1 := adcCarry64 ((p4_v198 r)) ((p4_v199 r)) ((p4_c203 r))
private def p4_v204 (r : MulP3Out) : BitVec 64 := adcSum64 ((p4_v198 r)) ((p4_v199 r)) ((p4_c203 r))
private def p4_v205 (r : MulP3Out) : BitVec 64 := cinc64 ((p4_v200 r)) ((p4_c204 r))
private def p4_c206 (r : MulP3Out) : BitVec 1 := adcCarry64 ((p4_v201 r)) ((p4_v200 r)) ((p4_c204 r))
private def p4_v206 (r : MulP3Out) : BitVec 64 := adcSum64 ((p4_v201 r)) ((p4_v200 r)) ((p4_c204 r))
private def p4_c207 (r : MulP3Out) : BitVec 1 := adcCarry64 (r.r3) ((p4_v202 r)) ((p4_c206 r))
private def p4_v207 (r : MulP3Out) : BitVec 64 := adcSum64 (r.r3) ((p4_v202 r)) ((p4_c206 r))
private def p4_v208 (r : MulP3Out) : BitVec 64 := cset64 ((p4_c207 r))
private def p4_v209 (r : MulP3Out) : BitVec 64 := adcSum64 ((p4_v201 r)) ((p4_v205 r)) ((p4_c207 r))
private def p4_v210 (r : MulP3Out) : BitVec 64 := 0#64 - ((p4_v208 r))
private def p4_v211 (r : MulP3Out) : BitVec 64 := ((p4_v210 r)) &&& (scC0)
private def p4_v212 (r : MulP3Out) : BitVec 64 := ((p4_v210 r)) &&& (scC1)
private def p4_v213 (r : MulP3Out) : BitVec 64 := ((p4_v210 r)) &&& 1#64
private def p4_c214 (r : MulP3Out) : BitVec 1 := addCarry64 ((p4_v211 r)) ((p4_v203 r))
private def p4_v214 (r : MulP3Out) : BitVec 64 := ((p4_v211 r)) + ((p4_v203 r))
private def p4_c215 (r : MulP3Out) : BitVec 1 := adcCarry64 ((p4_v204 r)) ((p4_v212 r)) ((p4_c214 r))
private def p4_v215 (r : MulP3Out) : BitVec 64 := adcSum64 ((p4_v204 r)) ((p4_v212 r)) ((p4_c214 r))
private def p4_v216 (r : MulP3Out) : BitVec 64 := cinc64 ((p4_v209 r)) ((p4_c215 r))
private def p4_c217 (r : MulP3Out) : BitVec 1 := adcCarry64 ((p4_v206 r)) ((p4_v213 r)) ((p4_c215 r))
private def p4_v219 (r : MulP3Out) : BitVec 64 := cinc64 ((p4_v207 r)) ((p4_c217 r))

private theorem p4_eq_mulP4 (r : MulP3Out) :
    let t := mulP4 r
    p4_v214 r = t.d0 ∧ p4_v215 r = t.d1 ∧ p4_v216 r = t.d2 ∧ p4_v219 r = t.d3 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem eval_p4 (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (a b : Limbs4)
    (lo109 hi109 lo130 hi130 lo267 hi267 : BitVec 64) :
    let g220 := (b0_g_220 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)
    let t := mulP4 (mulP3 (mulP2 (mulP1 a b)))
    g220[11]'(by decide) = t.d0 ∧ g220[9]'(by decide) = t.d1 ∧ g220[10]'(by decide) = t.d2 ∧ g220[12]'(by decide) = t.d3 ∧
    g220[8]'(by decide) = scC0 ∧ g220[16]'(by decide) = 0x0000000000005FC5#64 := by
  let r := mulP3 (mulP2 (mulP1 a b))
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hc0, hc1⟩ := eval_p3 base g sp fl V a b lo109 hi109 lo130 hi130 lo267 hi267
  have h_196_15 : (b0_g_196 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = p4_v195 r := by
    unfold b0_g_196; refine (gpr_set_eq (by decide)).trans ((mulG_val _ 13#5 9#5 15#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hr4, hc1]; rfl
  have hg_196_13 : (b0_g_196 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = r.r4 := by
    unfold b0_g_196; rw [gpr_set_ne (by decide) (by decide)]; exact hr4
  have hg_196_9 : (b0_g_196 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = scC1 := by
    unfold b0_g_196; rw [gpr_set_ne (by decide) (by decide)]; exact hc1
  have h_197_16 : (b0_g_197 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = p4_v196 r := by
    unfold b0_g_197; refine (gpr_set_eq (by decide)).trans ((umulhG_val _ 13#5 9#5 16#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_196_13, hg_196_9]; rfl
  have hg_197_13 : (b0_g_197 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = r.r4 := by
    unfold b0_g_197; rw [gpr_set_ne (by decide) (by decide)]; exact hg_196_13
  have hg_197_8 : (b0_g_197 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0 := by
    unfold b0_g_197; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_196; rw [gpr_set_ne (by decide) (by decide)]; exact hc0
  have h_198_14 : (b0_g_198 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = p4_v197 r := by
    unfold b0_g_198; refine (gpr_set_eq (by decide)).trans ((mulG_val _ 13#5 8#5 14#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_197_13, hg_197_8]; rfl
  have hg_198_15 : (b0_g_198 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = (p4_v195 r) := by
    unfold b0_g_198; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_197; rw [gpr_set_ne (by decide) (by decide)]; exact h_196_15
  have hg_198_18 : (b0_g_198 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[18]'(by decide) = r.r1 := by
    unfold b0_g_198; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_197; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_196; rw [gpr_set_ne (by decide) (by decide)]; exact hr1
  have h_199_15 : (b0_g_199 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = p4_v198 r := by
    unfold b0_g_199; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 15#5 18#5 15#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_198_15, hg_198_18]; rfl
  have hf_199 : Sail.BitVec.extractLsb (b0_fl_199 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p4_c198 r := by
    unfold b0_fl_199; refine (addsShiftG_val_c _ 15#5 18#5 15#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_198_15, hg_198_18]; rfl
  have hg_199_13 : (b0_g_199 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = r.r4 := by
    unfold b0_g_199; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_198; rw [gpr_set_ne (by decide) (by decide)]; exact hg_197_13
  have hg_199_8 : (b0_g_199 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0 := by
    unfold b0_g_199; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_198; rw [gpr_set_ne (by decide) (by decide)]; exact hg_197_8
  have h_200_17 : (b0_g_200 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = p4_v199 r := by
    unfold b0_g_200; refine (gpr_set_eq (by decide)).trans ((umulhG_val _ 13#5 8#5 17#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_199_13, hg_199_8]; rfl
  have hg_200_16 : (b0_g_200 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = (p4_v196 r) := by
    unfold b0_g_200; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_199; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_198; rw [gpr_set_ne (by decide) (by decide)]; exact h_197_16
  have h_201_16 : (b0_g_201 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = p4_v200 r := by
    unfold b0_g_201; refine (gpr_set_eq (by decide)).trans ((csincG_hs_val _ _ _ _ 16#5 16#5 (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_200_16, hf_199]; rfl
  have hg_201_13 : (b0_g_201 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = r.r4 := by
    unfold b0_g_201; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_200; rw [gpr_set_ne (by decide) (by decide)]; exact hg_199_13
  have hg_201_10 : (b0_g_201 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = r.r2 := by
    unfold b0_g_201; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_200; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_199; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_198; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_197; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_196; rw [gpr_set_ne (by decide) (by decide)]; exact hr2
  have h_202_10 : (b0_g_202 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = p4_v201 r := by
    unfold b0_g_202; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 13#5 10#5 10#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_201_13, hg_201_10]; rfl
  have hf_202 : Sail.BitVec.extractLsb (b0_fl_202 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p4_c201 r := by
    unfold b0_fl_202; refine (addsShiftG_val_c _ 13#5 10#5 10#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_201_13, hg_201_10]; rfl
  have h_203_13 : (b0_g_203 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = p4_v202 r := by
    unfold b0_g_203; refine (gpr_set_eq (by decide)).trans ((csinc32G_hs_xzr_val _ _ _ _ 13#5).trans ?_); rw [hf_202]; rfl
  have hg_203_14 : (b0_g_203 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = (p4_v197 r) := by
    unfold b0_g_203; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_202; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_201; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_200; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_199; rw [gpr_set_ne (by decide) (by decide)]; exact h_198_14
  have hg_203_11 : (b0_g_203 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[11]'(by decide) = r.r0 := by
    unfold b0_g_203; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_202; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_201; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_200; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_199; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_198; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_197; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_196; rw [gpr_set_ne (by decide) (by decide)]; exact hr0
  have h_204_11 : (b0_g_204 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[11]'(by decide) = p4_v203 r := by
    unfold b0_g_204; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 14#5 11#5 11#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_203_14, hg_203_11]; rfl
  have hf_204 : Sail.BitVec.extractLsb (b0_fl_204 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p4_c203 r := by
    unfold b0_fl_204; refine (addsShiftG_val_c _ 14#5 11#5 11#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_203_14, hg_203_11]; rfl
  have hg_204_15 : (b0_g_204 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = (p4_v198 r) := by
    unfold b0_g_204; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_203; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_202; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_201; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_200; rw [gpr_set_ne (by decide) (by decide)]; exact h_199_15
  have hg_204_17 : (b0_g_204 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = (p4_v199 r) := by
    unfold b0_g_204; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_203; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_202; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_201; rw [gpr_set_ne (by decide) (by decide)]; exact h_200_17
  have h_205_14 : (b0_g_205 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = p4_v204 r := by
    unfold b0_g_205; refine (gpr_set_eq (by decide)).trans ((adcsG_val_c _ _ 15#5 17#5 14#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_204_15, hg_204_17, hf_204]; rfl
  have hf_205 : Sail.BitVec.extractLsb (b0_fl_205 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p4_c204 r := by
    unfold b0_fl_205; refine (adcsG_val_c _ _ 15#5 17#5 14#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_204_15, hg_204_17, hf_204]; rfl
  have hg_205_16 : (b0_g_205 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = (p4_v200 r) := by
    unfold b0_g_205; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_204; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_203; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_202; rw [gpr_set_ne (by decide) (by decide)]; exact h_201_16
  have h_206_15 : (b0_g_206 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = p4_v205 r := by
    unfold b0_g_206; refine (gpr_set_eq (by decide)).trans ((csincG_hs_val _ _ _ _ 16#5 15#5 (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_205_16, hf_205]; rfl
  have hg_206_10 : (b0_g_206 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = (p4_v201 r) := by
    unfold b0_g_206; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_205; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_204; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_203; rw [gpr_set_ne (by decide) (by decide)]; exact h_202_10
  have hg_206_16 : (b0_g_206 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = (p4_v200 r) := by
    unfold b0_g_206; rw [gpr_set_ne (by decide) (by decide)]; exact hg_205_16
  have h_207_16 : (b0_g_207 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = p4_v206 r := by
    unfold b0_g_207; refine (gpr_set_eq (by decide)).trans ((adcsG_val_c _ _ 10#5 16#5 16#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_206_10, hg_206_16, hf_205]; rfl
  have hf_207 : Sail.BitVec.extractLsb (b0_fl_207 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p4_c206 r := by
    unfold b0_fl_207; refine (adcsG_val_c _ _ 10#5 16#5 16#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_206_10, hg_206_16, hf_205]; rfl
  have hg_207_12 : (b0_g_207 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = r.r3 := by
    unfold b0_g_207; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_206; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_205; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_204; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_203; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_202; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_201; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_200; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_199; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_198; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_197; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_196; rw [gpr_set_ne (by decide) (by decide)]; exact hr3
  have hg_207_13 : (b0_g_207 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = (p4_v202 r) := by
    unfold b0_g_207; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_206; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_205; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_204; rw [gpr_set_ne (by decide) (by decide)]; exact h_203_13
  have h_208_12 : (b0_g_208 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = p4_v207 r := by
    unfold b0_g_208; refine (gpr_set_eq (by decide)).trans ((adcsG_val_c _ _ 12#5 13#5 12#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_207_12, hg_207_13, hf_207]; rfl
  have hf_208 : Sail.BitVec.extractLsb (b0_fl_208 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p4_c207 r := by
    unfold b0_fl_208; refine (adcsG_val_c _ _ 12#5 13#5 12#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_207_12, hg_207_13, hf_207]; rfl
  have h_209_13 : (b0_g_209 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = p4_v208 r := by
    unfold b0_g_209; refine (gpr_set_eq (by decide)).trans ((csinc32G_hs_xzr_val _ _ _ _ 13#5).trans ?_); rw [hf_208]; rfl
  have hg_209_10 : (b0_g_209 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = (p4_v201 r) := by
    unfold b0_g_209; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_208; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_207; rw [gpr_set_ne (by decide) (by decide)]; exact hg_206_10
  have hg_209_15 : (b0_g_209 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[15]'(by decide) = (p4_v205 r) := by
    unfold b0_g_209; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_208; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_207; rw [gpr_set_ne (by decide) (by decide)]; exact h_206_15
  have h_210_10 : (b0_g_210 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = p4_v209 r := by
    unfold b0_g_210; refine (gpr_set_eq (by decide)).trans ((adcG_val _ _ 10#5 15#5 10#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_209_10, hg_209_15, hf_208]; rfl
  have hg_210_13 : (b0_g_210 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = (p4_v208 r) := by
    unfold b0_g_210; rw [gpr_set_ne (by decide) (by decide)]; exact h_209_13
  have h_211_13 : (b0_g_211 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = p4_v210 r := by
    unfold b0_g_211; refine (gpr_set_eq (by decide)).trans ((subShiftG_xzr_val _ 13#5 13#5 (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_210_13]; rfl
  have hg_211_8 : (b0_g_211 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0 := by
    unfold b0_g_211; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_210; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_209; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_208; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_207; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_206; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_205; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_204; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_203; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_202; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_201; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_200; rw [gpr_set_ne (by decide) (by decide)]; exact hg_199_8
  have h_212_17 : (b0_g_212 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = p4_v211 r := by
    unfold b0_g_212; refine (gpr_set_eq (by decide)).trans ((andShiftG_val _ 13#5 8#5 17#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [h_211_13, hg_211_8]; rfl
  have hg_212_13 : (b0_g_212 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = (p4_v210 r) := by
    unfold b0_g_212; rw [gpr_set_ne (by decide) (by decide)]; exact h_211_13
  have hg_212_9 : (b0_g_212 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = scC1 := by
    unfold b0_g_212; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_211; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_210; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_209; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_208; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_207; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_206; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_205; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_204; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_203; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_202; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_201; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_200; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_199; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_198; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_197; rw [gpr_set_ne (by decide) (by decide)]; exact hg_196_9
  have h_213_9 : (b0_g_213 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = p4_v212 r := by
    unfold b0_g_213; refine (gpr_set_eq (by decide)).trans ((andShiftG_val _ 13#5 9#5 9#5 (by decide) (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_212_13, hg_212_9]; rfl
  have hg_213_13 : (b0_g_213 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = (p4_v210 r) := by
    unfold b0_g_213; rw [gpr_set_ne (by decide) (by decide)]; exact hg_212_13
  have h_214_13 : (b0_g_214 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = p4_v213 r := by
    unfold b0_g_214; refine (gpr_set_eq (by decide)).trans ((andImm1G_val _ 13#5 13#5 (by decide) (by decide +kernel)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_213_13]; rfl
  have hg_214_17 : (b0_g_214 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[17]'(by decide) = (p4_v211 r) := by
    unfold b0_g_214; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_213; rw [gpr_set_ne (by decide) (by decide)]; exact h_212_17
  have hg_214_11 : (b0_g_214 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[11]'(by decide) = (p4_v203 r) := by
    unfold b0_g_214; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_213; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_212; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_211; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_210; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_209; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_208; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_207; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_206; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_205; rw [gpr_set_ne (by decide) (by decide)]; exact h_204_11
  have h_215_11 : (b0_g_215 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[11]'(by decide) = p4_v214 r := by
    unfold b0_g_215; refine (gpr_set_eq (by decide)).trans ((addsShiftG_val_c _ 17#5 11#5 11#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_214_17, hg_214_11]; rfl
  have hf_215 : Sail.BitVec.extractLsb (b0_fl_215 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p4_c214 r := by
    unfold b0_fl_215; refine (addsShiftG_val_c _ 17#5 11#5 11#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_214_17, hg_214_11]; rfl
  have hg_215_14 : (b0_g_215 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[14]'(by decide) = (p4_v204 r) := by
    unfold b0_g_215; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_214; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_213; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_212; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_211; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_210; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_209; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_208; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_207; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_206; rw [gpr_set_ne (by decide) (by decide)]; exact h_205_14
  have hg_215_9 : (b0_g_215 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = (p4_v212 r) := by
    unfold b0_g_215; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_214; rw [gpr_set_ne (by decide) (by decide)]; exact h_213_9
  have h_216_9 : (b0_g_216 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = p4_v215 r := by
    unfold b0_g_216; refine (gpr_set_eq (by decide)).trans ((adcsG_val_c _ _ 14#5 9#5 9#5 (by decide) (by decide)).1.trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_215_14, hg_215_9, hf_215]; rfl
  have hf_216 : Sail.BitVec.extractLsb (b0_fl_216 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p4_c215 r := by
    unfold b0_fl_216; refine (adcsG_val_c _ _ 14#5 9#5 9#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_215_14, hg_215_9, hf_215]; rfl
  have hg_216_10 : (b0_g_216 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = (p4_v209 r) := by
    unfold b0_g_216; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_215; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_214; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_213; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_212; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_211; rw [gpr_set_ne (by decide) (by decide)]; exact h_210_10
  have h_217_10 : (b0_g_217 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = p4_v216 r := by
    unfold b0_g_217; refine (gpr_set_eq (by decide)).trans ((csincG_hs_val _ _ _ _ 10#5 10#5 (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_216_10, hf_216]; rfl
  have hg_217_16 : (b0_g_217 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = (p4_v206 r) := by
    unfold b0_g_217; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_216; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_215; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_214; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_213; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_212; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_211; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_210; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_209; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_208; rw [gpr_set_ne (by decide) (by decide)]; exact h_207_16
  have hg_217_13 : (b0_g_217 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[13]'(by decide) = (p4_v213 r) := by
    unfold b0_g_217; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_216; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_215; rw [gpr_set_ne (by decide) (by decide)]; exact h_214_13
  have hf_218 : Sail.BitVec.extractLsb (b0_fl_218 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267) 1 1 = p4_c217 r := by
    unfold b0_fl_218; refine (adcsG_val_c _ _ 16#5 13#5 31#5 (by decide) (by decide)).2.trans ?_; simp only [BitVec.toNat_ofNat]; rw [hg_217_16, hg_217_13, hf_216]; rfl
  have h_219_16 : (b0_g_219 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = 0x0000000000005FC5#64 := by
    unfold b0_g_219; exact (gpr_set_eq (by decide)).trans ((movzG_eq _ 0#2 24517#16 16#5).trans (by decide +kernel))
  have hg_219_12 : (b0_g_219 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = (p4_v207 r) := by
    unfold b0_g_219; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_218; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_217; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_216; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_215; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_214; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_213; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_212; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_211; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_210; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_209; rw [gpr_set_ne (by decide) (by decide)]; exact h_208_12
  have h_220_12 : (b0_g_220 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[12]'(by decide) = p4_v219 r := by
    unfold b0_g_220; refine (gpr_set_eq (by decide)).trans ((csincG_hs_val _ _ _ _ 12#5 12#5 (by decide)).trans ?_); simp only [BitVec.toNat_ofNat]; rw [hg_219_12, hf_218]; rfl
  have hg_220_11 : (b0_g_220 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[11]'(by decide) = (p4_v214 r) := by
    unfold b0_g_220; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_219; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_218; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_217; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_216; rw [gpr_set_ne (by decide) (by decide)]; exact h_215_11
  have hg_220_9 : (b0_g_220 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[9]'(by decide) = (p4_v215 r) := by
    unfold b0_g_220; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_219; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_218; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_217; rw [gpr_set_ne (by decide) (by decide)]; exact h_216_9
  have hg_220_10 : (b0_g_220 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[10]'(by decide) = (p4_v216 r) := by
    unfold b0_g_220; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_219; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_218; rw [gpr_set_ne (by decide) (by decide)]; exact h_217_10
  have hg_220_8 : (b0_g_220 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[8]'(by decide) = scC0 := by
    unfold b0_g_220; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_219; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_218; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_217; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_216; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_215; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_214; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_213; rw [gpr_set_ne (by decide) (by decide)]; unfold b0_g_212; rw [gpr_set_ne (by decide) (by decide)]; exact hg_211_8
  have hg_220_16 : (b0_g_220 base g sp fl V b.d0 b.d1 a.d0 a.d1 b.d2 b.d3 a.d2 a.d3 lo109 hi109 lo130 hi130 lo267 hi267)[16]'(by decide) = 0x0000000000005FC5#64 := by
    unfold b0_g_220; rw [gpr_set_ne (by decide) (by decide)]; exact h_219_16
  obtain ⟨e0, e1, e2, e3⟩ := p4_eq_mulP4 r
  exact ⟨hg_220_11.trans e0, hg_220_9.trans e1, hg_220_10.trans e2, h_220_12.trans e3, hg_220_8, hg_220_16⟩

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScMulP234
end
