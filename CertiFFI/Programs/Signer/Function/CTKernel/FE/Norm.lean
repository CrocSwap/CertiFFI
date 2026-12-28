/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Spec
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.ClangBridge
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Step
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeNormWalk
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Static

/-! Binary-to-math functional correctness contract for `ct_fe_norm` (27w straight-line,
0 calls, 0 stack). Joins generated `CtFeNormWalk.walk_run` with `FE.ClangBridge.norm_clang_eq`
and `FE.Spec.{FeMemAt, feNorm, feNorm_val, feNorm_canonical}`. -/

open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs formAvoidsOkPL_append_left)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open IsaWitness.Release.Export.KitMem (InFoot)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.FE
open CertiFFI.Math.Limbs4
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.Listing
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open CertiFFI.Programs.Signer.Function.CTKernel.FE.Static (StaticAt Frame tlsDest protectedLocs checks staticAt)
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeNorm
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeNormWalk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Forms.Impl
open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (pbytes2 storeData)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

private theorem norm_checked : (List.range count).all (checks listing) = true := by
  decide +kernel

private theorem norm_facts {i : Nat} (hi : i < count) : StaticAt listing i :=
  staticAt norm_checked hi

private theorem norm_op_plain {i : Nat} (hi : i < 26) :
    tlsDest (listing.op i) = none ∧
    protectedLocs (listing.op i) = rebuildAvoid ++ fpLocs ++ btLocs := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
  | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ => exact ⟨rfl, rfl⟩
  | _ + 26, h => omega

private theorem norm_cont {i : Nat} (hi : i < 26) : Continues (words i) := by
  have f := norm_facts (Nat.lt_trans hi (by decide : 26 < count))
  have ⟨htls, hloc⟩ := norm_op_plain hi
  have hfr : ChecksFor (rebuildAvoid ++ fpLocs ++ btLocs) (words i) := by
    have hf := f.frame
    unfold CertiFFI.Programs.Signer.Function.CTKernel.FE.Static.Frame at hf
    rw [htls, hloc] at hf
    exact hf
  exact hfr.cont rfl f.notEret

private theorem norm_pcAt_succ (base : BitVec 64) (i : Nat) :
    pcAt base i + 4#64 = pcAt base (i + 1) := by
  unfold pcAt
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Persistent invariant across all 27 instructions of `ct_fe_norm`. -/
structure NormBase (E : Env) (rPtr : BitVec 64) (s₀ s : State) : Prop where
  x0 : s.regs.gpr[0] = rPtr
  sp : s.regs.SP_EL0 = s₀.regs.SP_EL0
  callee : ∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]
  rRead : FeReadAccess s rPtr
  rWrite : FeWriteAccess E s rPtr
  memFrame : ∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot rPtr 32 q →
    el0ReadByte? s q = el0ReadByte? s₀ q

private theorem setIfInBounds_ne' (g : Vector (BitVec 64) 31) {d i : Nat} (hi : i < 31)
    (hne : i ≠ d) (v : BitVec 64) : (g.setIfInBounds d v)[i] = g[i] := by
  rw [Vector.getElem_setIfInBounds]
  split
  · omega
  · rfl

private theorem NormBase.of_reg {E : Env} {rPtr : BitVec 64} {s₀ s t : State}
    {w : BitVec 32} {d : Nat} {v : BitVec 64} {fl : BitVec 4}
    (hb : NormBase E rPtr s₀ s) (r : RegPost s t w d v fl)
    (hw : Walks (seeReset s) (seeReset t)) (hd0 : d ≠ 0) (hdC : d < 19) :
    NormBase E rPtr s₀ t where
  x0 := by rw [r.out.2.1, setIfInBounds_ne' _ (by omega) (by omega), hb.x0]
  sp := r.out.2.2.2.1.trans hb.sp
  callee := fun reg hreg h19 => by
    rw [r.out.2.1, setIfInBounds_ne' _ hreg (by omega), hb.callee reg hreg h19]
  rRead := hb.rRead.carry hw
  rWrite := hb.rWrite.carry hw
  memFrame := fun q hlo hnot => by
    rw [r.frame q, el0ReadByte_seeReset, hb.memFrame q hlo hnot]

private theorem NormBase.of_ldp {E : Env} {rPtr : BitVec 64} {s₀ s t : State}
    {x : LdpOffset.Fields} {lo hi : BitVec 64}
    (hb : NormBase E rPtr s₀ s) (r : PairResult s t x lo hi)
    (hw : Walks (seeReset s) (seeReset t))
    (ht0 : x.Rt.toNat ≠ 0) (htC : x.Rt.toNat < 19)
    (ht20 : x.Rt2.toNat ≠ 0) (ht2C : x.Rt2.toNat < 19) :
    NormBase E rPtr s₀ t where
  x0 := by
    rw [r.gpr, setIfInBounds_ne' _ (by omega) (by omega), setIfInBounds_ne' _ (by omega) (by omega), hb.x0]
  sp := r.sp.trans hb.sp
  callee := fun reg hreg h19 => by
    rw [r.gpr, setIfInBounds_ne' _ hreg (by omega), setIfInBounds_ne' _ hreg (by omega), hb.callee reg hreg h19]
  rRead := hb.rRead.carry hw
  rWrite := hb.rWrite.carry hw
  memFrame := fun q hlo hnot => by
    rw [r.frame q hlo, el0ReadByte_seeReset, hb.memFrame q hlo hnot]

private theorem NormBase.of_stp {E : Env} {rPtr : BitVec 64} {s₀ s t : State}
    {k : Nat} (hk : k < 2) {v : BitVec (pbytes2 64 * 8)}
    (hb : NormBase E rPtr s₀ s)
    (r : PairPost s t (rPtr + BitVec.ofNat 64 (16 * k)) (pbytes2 64) v)
    (hw : Walks (seeReset s) (seeReset t)) :
    NormBase E rPtr s₀ t where
  x0 := by rw [r.gpr, hb.x0]
  sp := r.sp.trans hb.sp
  callee := fun reg hreg h19 => by rw [r.gpr, hb.callee reg hreg h19]
  rRead := hb.rRead.carry hw
  rWrite := hb.rWrite.carry hw
  memFrame := fun q hlo hnot => by
    have hnot16 : ¬ InFoot (rPtr + BitVec.ofNat 64 (16 * k)) (pbytes2 64) q :=
      fun h => hnot (inFoot_sub (by change 16 * k + 16 ≤ 32; omega) h)
    rw [r.frame q hlo hnot16, el0ReadByte_seeReset, hb.memFrame q hlo hnot]

private theorem norm_writeHalfGuard16 {E : Env} {pc : BitVec 64} {w : BitVec 32} {s : State}
    {rPtr : BitVec 64} {k : Nat} (hk : k < 2)
    (cur : Cursor E.code s pc w) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hrRead : FeReadAccess s rPtr)
    (hrWrite : FeWriteAccess E s rPtr) :
    WriteHalfGuard s w 0#5 (rPtr + BitVec.ofNat 64 (16 * k)) (pbytes2 64) := by
  have hacc := hrWrite.w16 k hk
  refine ⟨nr, formAvoidsOkPL_append_left hw.av, cur.bt, fun c hc => cur.small c hc, cur.sep,
    hacc.alias, by intro h; simp at h, hacc.wr, ?_, ?_, hacc.low⟩
  · intro i hi
    have hadd : rPtr + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 i =
        rPtr + BitVec.ofNat 64 (16 * k + i) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hadd]; exact hrRead.normal (16 * k + i) (by change i < 16 at hi; omega)
  · exact isAligned8_add16 hrWrite.align k

private theorem disjoint_foot16_01 {ptr : BitVec 64} (hlow : ptr.toNat + 32 ≤ 2 ^ 55)
    {off : Nat} (hoff : off ≤ 8) :
    ∀ j < 8, ¬ InFoot (ptr + BitVec.ofNat 64 (16 * 1)) 16
      (ptr + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  intro j hj ⟨i, hi, heq⟩
  have ha : (ptr + BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat < 2 ^ 55 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hb : (ptr + BitVec.ofNat 64 (16 * 1) + BitVec.ofNat 64 i).toNat < 2 ^ 55 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hnat := tagEq_low_toNat ha hb heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  omega

-- Pure carry chain for `r + feC` matching `add4C r (BitVec.ofNat 64 feC)`
private abbrev nC : BitVec 64 := BitVec.ofNat 64 feC
private abbrev nT0 (r : Limbs4) : BitVec 64 := (adc64 r.d0 nC 0).1
private abbrev nC0 (r : Limbs4) : Nat := (adc64 r.d0 nC 0).2
private abbrev nT1 (r : Limbs4) : BitVec 64 := (adc64 r.d1 0#64 (nC0 r)).1
private abbrev nC1 (r : Limbs4) : Nat := (adc64 r.d1 0#64 (nC0 r)).2
private abbrev nT2 (r : Limbs4) : BitVec 64 := (adc64 r.d2 0#64 (nC1 r)).1
private abbrev nC2 (r : Limbs4) : Nat := (adc64 r.d2 0#64 (nC1 r)).2
private abbrev nT3 (r : Limbs4) : BitVec 64 := (adc64 r.d3 0#64 (nC2 r)).1
private abbrev nC3 (r : Limbs4) : Nat := (adc64 r.d3 0#64 (nC2 r)).2
private abbrev nBit (r : Limbs4) : BitVec 64 := BitVec.ofNat 64 (nC3 r)
private abbrev nM (r : Limbs4) : BitVec 64 := 0#64 - nBit r
private abbrev nNM (r : Limbs4) : BitVec 64 := if nC3 r = 0 then BitVec.allOnes 64 else 0#64
private abbrev nOut0 (r : Limbs4) : BitVec 64 := (nNM r &&& r.d0) ||| (nM r &&& nT0 r)
private abbrev nOut1 (r : Limbs4) : BitVec 64 := (nNM r &&& r.d1) ||| (nM r &&& nT1 r)
private abbrev nOut2 (r : Limbs4) : BitVec 64 := (nNM r &&& r.d2) ||| (nM r &&& nT2 r)
private abbrev nOut3 (r : Limbs4) : BitVec 64 := (nNM r &&& r.d3) ||| (nM r &&& nT3 r)

private theorem normOut_eq_feNorm (r : Limbs4) :
    Limbs4.mk (nOut0 r) (nOut1 r) (nOut2 r) (nOut3 r) = feNorm r := by
  have hbridge := norm_clang_eq r
  dsimp only at hbridge
  rw [← hbridge]
  have hadd : add4C r nC = (⟨nT0 r, nT1 r, nT2 r, nT3 r⟩, nC3 r) := rfl
  have hc3_le : nC3 r ≤ 1 := by
    have := add4_cout_le r ⟨nC, 0#64, 0#64, 0#64⟩
    exact this
  rw [hadd]
  unfold cmov maskSelect64
  have hcases : nC3 r = 0 ∨ nC3 r = 1 := by omega
  rcases hcases with h0 | h1
  · simp only [nOut0, nOut1, nOut2, nOut3, nNM, nM, nBit, h0, ↓reduceIte]
    have hmask0 : (0#64 - BitVec.ofNat 64 0 : BitVec 64) = 0#64 := by decide
    have hnot0 : ~~~(0#64 : BitVec 64) = BitVec.allOnes 64 := by decide
    simp only [hmask0, hnot0, BitVec.and_zero, BitVec.zero_and, BitVec.or_zero,
      BitVec.allOnes_and, BitVec.and_allOnes]
  · simp only [nOut0, nOut1, nOut2, nOut3, nNM, nM, nBit, h1]
    have hne : (1 : Nat) ≠ 0 := by decide
    have hand1 : (1#64 &&& 1#64 : BitVec 64) = 1#64 := by decide
    have hmask1 : (0#64 - BitVec.ofNat 64 1 : BitVec 64) = BitVec.allOnes 64 := by decide
    have hnot1 : ~~~(BitVec.allOnes 64) = 0#64 := by decide
    simp only [hne, ↓reduceIte, hand1, hmask1, hnot1, BitVec.zero_and, BitVec.and_zero,
      BitVec.zero_or, BitVec.allOnes_and, BitVec.and_allOnes]

-- Pure evaluation lemmas for movz/movk/movn/csinc
private theorem movz_977 (g : Vector (BitVec 64) 31) :
    IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨1, 0, 977, 8⟩ g = 977#64 := by
  change IsaWitness.Forms.Impl.Forms.MoveWide.moveResult .MoveWideOp_Z 0 977 (IsaWitness.Release.Export.KitL1.rd64G 8 g) = 977#64
  unfold IsaWitness.Forms.Impl.Forms.MoveWide.moveResult; dsimp only
  rw [ite_eq_right (by decide : ¬ (MoveWideOp.MoveWideOp_Z == MoveWideOp.MoveWideOp_K) = true)]
  decide

private theorem movk_feC (s : State) (h8 : s.regs.gpr[8] = 977#64) :
    IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_K ⟨1, 2, 1, 8⟩ (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)) = nC := by
  change IsaWitness.Forms.Impl.Forms.MoveWide.moveResult .MoveWideOp_K 2 1
    (IsaWitness.Release.Export.KitL1.rd64G 8 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s))) = nC
  simp only [IsaWitness.Release.Export.KitL1.rd64G, ite_eq_right (by decide : (8 : BitVec 5).toNat ≠ 31),
    Vector.getElem?_eq_getElem (by decide : (8 : BitVec 5).toNat < 31), Option.getD_some]
  rw [gprVec_projRegs_bv s 8 8 (by decide) rfl, h8]
  decide

private theorem movn_allOnes (g : Vector (BitVec 64) 31) :
    IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_N ⟨1, 0, 0, 15⟩ g = BitVec.allOnes 64 := by
  change IsaWitness.Forms.Impl.Forms.MoveWide.moveResult .MoveWideOp_N 0 0 (IsaWitness.Release.Export.KitL1.rd64G 15 g) = BitVec.allOnes 64
  unfold IsaWitness.Forms.Impl.Forms.MoveWide.moveResult; dsimp only
  rw [ite_eq_right (by decide : ¬ (MoveWideOp.MoveWideOp_N == MoveWideOp.MoveWideOp_K) = true)]
  decide

private theorem csinc_cset_hs (s : State) (hel : s.regs.PSTATE.EL = 0#2) {c : Nat}
    (hc_le : c ≤ 1) (hC : s.regs.PSTATE.C = BitVec.ofNat 1 c) :
    IsaWitness.Release.Export.KitL1.selectU true false (IsaWitness.Forms.Impl.Forms.Conditional.Csinc.operands ⟨0, 31, 3, 31, 17⟩)
      (projRegs s) = BitVec.ofNat 64 c := by
  rw [IsaWitness.Release.Export.KitL1.selectU_val]
  have hc : (projRegs s).c = s.regs.PSTATE.C := (IsaWitness.Release.Export.KitL1.projRegs_nzcv s hel).2.2.1
  have hholds : IsaWitness.Release.Export.KitL1.holdsU (IsaWitness.Forms.Impl.Forms.Conditional.Csinc.operands ⟨0, 31, 3, 31, 17⟩).condition (projRegs s) =
      (BitVec.ofNat 1 c == 0#1) := by
    change IsaWitness.Release.Export.KitL1.holdsU 3 (projRegs s) = _
    rw [holdsU_3, hc, hC]
  have hcases : c = 0 ∨ c = 1 := by omega
  rcases hcases with rfl | rfl
  · rw [hholds]; rfl
  · rw [hholds]; rfl

private theorem csinc_cinc_lo (s : State) (hel : s.regs.PSTATE.EL = 0#2) {c : Nat}
    (hc_le : c ≤ 1) (hC : s.regs.PSTATE.C = BitVec.ofNat 1 c)
    (h15 : s.regs.gpr[15] = BitVec.allOnes 64) :
    IsaWitness.Release.Export.KitL1.selectU true false (IsaWitness.Forms.Impl.Forms.Conditional.Csinc.operands ⟨1, 15, 3, 15, 15⟩)
      (projRegs s) = if c = 0 then BitVec.allOnes 64 else 0#64 := by
  rw [IsaWitness.Release.Export.KitL1.selectU_val]
  have hc : (projRegs s).c = s.regs.PSTATE.C := (IsaWitness.Release.Export.KitL1.projRegs_nzcv s hel).2.2.1
  have hholds : IsaWitness.Release.Export.KitL1.holdsU (IsaWitness.Forms.Impl.Forms.Conditional.Csinc.operands ⟨1, 15, 3, 15, 15⟩).condition (projRegs s) =
      (BitVec.ofNat 1 c == 0#1) := by
    change IsaWitness.Release.Export.KitL1.holdsU 3 (projRegs s) = _
    rw [holdsU_3, hc, hC]
  have hrd : IsaWitness.Release.Export.KitL1.rd64G 15 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)) = BitVec.allOnes 64 := by
    simp only [IsaWitness.Release.Export.KitL1.rd64G, ite_eq_right (by decide : (15 : BitVec 5).toNat ≠ 31),
      Vector.getElem?_eq_getElem (by decide : (15 : BitVec 5).toNat < 31), Option.getD_some]
    rw [gprVec_projRegs_bv s 15 15 (by decide) rfl, h15]
  have hcases : c = 0 ∨ c = 1 := by omega
  rcases hcases with rfl | rfl
  · change (if true = true then if IsaWitness.Release.Export.KitL1.holdsU _ (projRegs s) = true then IsaWitness.Release.Export.KitL1.rd64G 15 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s))
      else IsaWitness.Forms.Impl.Forms.Conditional.alter true false (IsaWitness.Release.Export.KitL1.rd64G 15 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)))
      else _) = _
    rw [hholds, hrd]; rfl
  · change (if true = true then if IsaWitness.Release.Export.KitL1.holdsU _ (projRegs s) = true then IsaWitness.Release.Export.KitL1.rd64G 15 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s))
      else IsaWitness.Forms.Impl.Forms.Conditional.alter true false (IsaWitness.Release.Export.KitL1.rd64G 15 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)))
      else _) = _
    rw [hholds, hrd]; rfl

/-- Per-instruction register + flag + memory invariant for `ct_fe_norm` (`0..26`). -/
private def NormState (r : Limbs4) (rPtr : BitVec 64) (s : State) : Nat → Prop
  | 0 => FeMemAt s rPtr r
  | 1 => s.regs.gpr[9] = r.d0 ∧ s.regs.gpr[10] = r.d1 ∧
      Word64At s (rPtr + 16#64) r.d2 ∧ Word64At s (rPtr + 24#64) r.d3
  | 2 => s.regs.gpr[8] = 977#64 ∧ s.regs.gpr[9] = r.d0 ∧ s.regs.gpr[10] = r.d1 ∧
      Word64At s (rPtr + 16#64) r.d2 ∧ Word64At s (rPtr + 24#64) r.d3
  | 3 => s.regs.gpr[8] = nC ∧ s.regs.gpr[9] = r.d0 ∧ s.regs.gpr[10] = r.d1 ∧
      Word64At s (rPtr + 16#64) r.d2 ∧ Word64At s (rPtr + 24#64) r.d3
  | 4 => s.regs.gpr[8] = nC ∧ s.regs.gpr[9] = r.d0 ∧ s.regs.gpr[10] = r.d1 ∧
      s.regs.gpr[11] = r.d2 ∧ s.regs.gpr[12] = r.d3
  | 5 => s.regs.gpr[8] = nC ∧ s.regs.gpr[9] = r.d0 ∧ s.regs.gpr[10] = r.d1 ∧
      s.regs.gpr[11] = r.d2 ∧ s.regs.gpr[12] = r.d3 ∧ s.regs.gpr[15] = BitVec.allOnes 64
  | 6 => s.regs.gpr[8] = nT0 r ∧ s.regs.PSTATE.C = BitVec.ofNat 1 (nC0 r) ∧
      s.regs.gpr[9] = r.d0 ∧ s.regs.gpr[10] = r.d1 ∧ s.regs.gpr[11] = r.d2 ∧
      s.regs.gpr[12] = r.d3 ∧ s.regs.gpr[15] = BitVec.allOnes 64
  | 7 => s.regs.gpr[8] = nT0 r ∧ s.regs.gpr[13] = nT1 r ∧ s.regs.PSTATE.C = BitVec.ofNat 1 (nC1 r) ∧
      s.regs.gpr[9] = r.d0 ∧ s.regs.gpr[10] = r.d1 ∧ s.regs.gpr[11] = r.d2 ∧
      s.regs.gpr[12] = r.d3 ∧ s.regs.gpr[15] = BitVec.allOnes 64
  | 8 => s.regs.gpr[8] = nT0 r ∧ s.regs.gpr[13] = nT1 r ∧ s.regs.gpr[14] = nT2 r ∧
      s.regs.PSTATE.C = BitVec.ofNat 1 (nC2 r) ∧ s.regs.gpr[9] = r.d0 ∧ s.regs.gpr[10] = r.d1 ∧
      s.regs.gpr[11] = r.d2 ∧ s.regs.gpr[12] = r.d3 ∧ s.regs.gpr[15] = BitVec.allOnes 64
  | 9 => s.regs.gpr[8] = nT0 r ∧ s.regs.gpr[13] = nT1 r ∧ s.regs.gpr[14] = nT2 r ∧
      s.regs.gpr[16] = nT3 r ∧ s.regs.PSTATE.C = BitVec.ofNat 1 (nC3 r) ∧
      s.regs.gpr[9] = r.d0 ∧ s.regs.gpr[10] = r.d1 ∧ s.regs.gpr[11] = r.d2 ∧
      s.regs.gpr[12] = r.d3 ∧ s.regs.gpr[15] = BitVec.allOnes 64
  | 10 => s.regs.gpr[8] = nT0 r ∧ s.regs.gpr[13] = nT1 r ∧ s.regs.gpr[14] = nT2 r ∧
      s.regs.gpr[16] = nT3 r ∧ s.regs.gpr[17] = nBit r ∧ s.regs.PSTATE.C = BitVec.ofNat 1 (nC3 r) ∧
      s.regs.gpr[9] = r.d0 ∧ s.regs.gpr[10] = r.d1 ∧ s.regs.gpr[11] = r.d2 ∧
      s.regs.gpr[12] = r.d3 ∧ s.regs.gpr[15] = BitVec.allOnes 64
  | 11 => s.regs.gpr[8] = nT0 r ∧ s.regs.gpr[13] = nT1 r ∧ s.regs.gpr[14] = nT2 r ∧
      s.regs.gpr[16] = nT3 r ∧ s.regs.gpr[17] = nBit r ∧ s.regs.gpr[15] = nNM r ∧
      s.regs.gpr[9] = r.d0 ∧ s.regs.gpr[10] = r.d1 ∧ s.regs.gpr[11] = r.d2 ∧ s.regs.gpr[12] = r.d3
  | 12 => s.regs.gpr[8] = nT0 r ∧ s.regs.gpr[13] = nT1 r ∧ s.regs.gpr[14] = nT2 r ∧
      s.regs.gpr[16] = nT3 r ∧ s.regs.gpr[17] = nM r ∧ s.regs.gpr[15] = nNM r ∧
      s.regs.gpr[9] = r.d0 ∧ s.regs.gpr[10] = r.d1 ∧ s.regs.gpr[11] = r.d2 ∧ s.regs.gpr[12] = r.d3
  | 13 => s.regs.gpr[8] = nT0 r ∧ s.regs.gpr[13] = nT1 r ∧ s.regs.gpr[14] = nT2 r ∧
      s.regs.gpr[16] = nT3 r ∧ s.regs.gpr[17] = nM r ∧ s.regs.gpr[15] = nNM r ∧
      s.regs.gpr[9] = (nNM r &&& r.d0) ∧ s.regs.gpr[10] = r.d1 ∧ s.regs.gpr[11] = r.d2 ∧ s.regs.gpr[12] = r.d3
  | 14 => s.regs.gpr[8] = nT0 r ∧ s.regs.gpr[13] = nT1 r ∧ s.regs.gpr[14] = nT2 r ∧
      s.regs.gpr[16] = nT3 r ∧ s.regs.gpr[17] = nM r ∧ s.regs.gpr[15] = nNM r ∧
      s.regs.gpr[9] = (nNM r &&& r.d0) ∧ s.regs.gpr[10] = (nNM r &&& r.d1) ∧ s.regs.gpr[11] = r.d2 ∧ s.regs.gpr[12] = r.d3
  | 15 => s.regs.gpr[8] = (nM r &&& nT0 r) ∧ s.regs.gpr[13] = nT1 r ∧ s.regs.gpr[14] = nT2 r ∧
      s.regs.gpr[16] = nT3 r ∧ s.regs.gpr[17] = nM r ∧ s.regs.gpr[15] = nNM r ∧
      s.regs.gpr[9] = (nNM r &&& r.d0) ∧ s.regs.gpr[10] = (nNM r &&& r.d1) ∧ s.regs.gpr[11] = r.d2 ∧ s.regs.gpr[12] = r.d3
  | 16 => s.regs.gpr[8] = (nM r &&& nT0 r) ∧ s.regs.gpr[13] = (nM r &&& nT1 r) ∧ s.regs.gpr[14] = nT2 r ∧
      s.regs.gpr[16] = nT3 r ∧ s.regs.gpr[17] = nM r ∧ s.regs.gpr[15] = nNM r ∧
      s.regs.gpr[9] = (nNM r &&& r.d0) ∧ s.regs.gpr[10] = (nNM r &&& r.d1) ∧ s.regs.gpr[11] = r.d2 ∧ s.regs.gpr[12] = r.d3
  | 17 => s.regs.gpr[8] = (nM r &&& nT0 r) ∧ s.regs.gpr[13] = (nM r &&& nT1 r) ∧ s.regs.gpr[14] = nT2 r ∧
      s.regs.gpr[16] = nT3 r ∧ s.regs.gpr[17] = nM r ∧ s.regs.gpr[15] = nNM r ∧
      s.regs.gpr[9] = (nNM r &&& r.d0) ∧ s.regs.gpr[10] = (nNM r &&& r.d1) ∧
      s.regs.gpr[11] = (nNM r &&& r.d2) ∧ s.regs.gpr[12] = r.d3
  | 18 => s.regs.gpr[8] = nOut0 r ∧ s.regs.gpr[13] = (nM r &&& nT1 r) ∧ s.regs.gpr[14] = nT2 r ∧
      s.regs.gpr[16] = nT3 r ∧ s.regs.gpr[17] = nM r ∧ s.regs.gpr[15] = nNM r ∧
      s.regs.gpr[10] = (nNM r &&& r.d1) ∧ s.regs.gpr[11] = (nNM r &&& r.d2) ∧ s.regs.gpr[12] = r.d3
  | 19 => s.regs.gpr[8] = nOut0 r ∧ s.regs.gpr[10] = nOut1 r ∧ s.regs.gpr[14] = nT2 r ∧
      s.regs.gpr[16] = nT3 r ∧ s.regs.gpr[17] = nM r ∧ s.regs.gpr[15] = nNM r ∧
      s.regs.gpr[11] = (nNM r &&& r.d2) ∧ s.regs.gpr[12] = r.d3
  | 20 => s.regs.gpr[8] = nOut0 r ∧ s.regs.gpr[10] = nOut1 r ∧ s.regs.gpr[14] = nT2 r ∧
      s.regs.gpr[16] = nT3 r ∧ s.regs.gpr[17] = nM r ∧
      s.regs.gpr[11] = (nNM r &&& r.d2) ∧ s.regs.gpr[12] = (nNM r &&& r.d3)
  | 21 => s.regs.gpr[8] = nOut0 r ∧ s.regs.gpr[10] = nOut1 r ∧ s.regs.gpr[9] = (nM r &&& nT2 r) ∧
      s.regs.gpr[16] = nT3 r ∧ s.regs.gpr[17] = nM r ∧
      s.regs.gpr[11] = (nNM r &&& r.d2) ∧ s.regs.gpr[12] = (nNM r &&& r.d3)
  | 22 => Word64At s rPtr (nOut0 r) ∧ Word64At s (rPtr + 8#64) (nOut1 r) ∧
      s.regs.gpr[9] = (nM r &&& nT2 r) ∧ s.regs.gpr[16] = nT3 r ∧ s.regs.gpr[17] = nM r ∧
      s.regs.gpr[11] = (nNM r &&& r.d2) ∧ s.regs.gpr[12] = (nNM r &&& r.d3)
  | 23 => Word64At s rPtr (nOut0 r) ∧ Word64At s (rPtr + 8#64) (nOut1 r) ∧
      s.regs.gpr[9] = (nM r &&& nT2 r) ∧ s.regs.gpr[8] = (nM r &&& nT3 r) ∧
      s.regs.gpr[11] = (nNM r &&& r.d2) ∧ s.regs.gpr[12] = (nNM r &&& r.d3)
  | 24 => Word64At s rPtr (nOut0 r) ∧ Word64At s (rPtr + 8#64) (nOut1 r) ∧
      s.regs.gpr[9] = nOut2 r ∧ s.regs.gpr[8] = (nM r &&& nT3 r) ∧ s.regs.gpr[12] = (nNM r &&& r.d3)
  | 25 => Word64At s rPtr (nOut0 r) ∧ Word64At s (rPtr + 8#64) (nOut1 r) ∧
      s.regs.gpr[9] = nOut2 r ∧ s.regs.gpr[8] = nOut3 r
  | _ => FeMemAt s rPtr (Limbs4.mk (nOut0 r) (nOut1 r) (nOut2 r) (nOut3 r))

/-- Full binary-to-math `Region.Contract` for `ct_fe_norm` (entry `pcAt base 0` to `ret` at `pcAt base 26`).
Proves `FeMemAt t rPtr (feNorm r)` (which satisfies `(feNorm r).val = r.val % feP` and `FeCanonical (feNorm r)`). -/
theorem ct_fe_norm_contract
    (E : Env) (good : E.Safe) (hdet : CodeDet E) (base : BitVec 64)
    (hcode : ∀ i < count, E.code (pcAt base i) (words i))
    (rPtr : BitVec 64) (r : Limbs4) (s₀ : State) :
    Contract E (pcAt base 0) (pcAt base (count - 1))
      (fun s => NormBase E rPtr s₀ s ∧ FeMemAt s rPtr r)
      (fun t => NormBase E rPtr s₀ t ∧ FeMemAt t rPtr (feNorm r)) := by
  have hwalk := walk_run E base (fun i s => NormBase E rPtr s₀ s ∧ NormState r rPtr s i) ?_
  · refine Contract.conseq (fun s h => h) hwalk (fun t ⟨hb, hs⟩ => ?_)
    rw [← normOut_eq_feNorm r]
    exact ⟨hb, hs⟩
  · intro i hi
    have hmem := hcode i (Nat.lt_of_succ_lt hi)
    have hnext := hcode (i + 1) hi
    have hpc := norm_pcAt_succ base i
    have hi26 : i < 26 := by change i + 1 < 27 at hi; omega
    have hcont := norm_cont hi26
    have hnr := (norm_facts (Nat.lt_of_succ_lt hi)).nr
    match i, hi26 with
    | 0, _ => -- ldp x9, x10, [x0, #0]
      refine step_ldp_contract good hdet hmem hnext hcont hpc ⟨1, 0, 10, 0, 9⟩ ?_
      intro s _ cur ⟨hb, hr⟩
      refine ⟨r.d0, r.d1, ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel,
        by decide, by decide, hnr, formAvoidsOkPL_append_left hcont.av, cur.bt,
        by intro h; simp at h, ?_⟩, ?_⟩
      · have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal (⟨1, 0, 10, 0, 9⟩ : LdpOffset.Fields).Rn s.regs +
            LdpOffset.offset ⟨1, 0, 10, 0, 9⟩ = rPtr := by
          change s.regs.gpr[0] + 0#64 = rPtr; rw [hb.x0, BitVec.add_zero]
        rw [hbase]
        exact ldpView_of_word64At cur.sep hr.1 hr.2.1
          (fun j hj => hb.rRead.normal j (by omega)) (by have := hb.rRead.low; omega)
      · intro t rt hw
        have hrLow := hb.rRead.low
        refine ⟨hb.of_ldp rt hw (by decide) (by decide) (by decide) (by decide), ?_, ?_, ?_, ?_⟩
        · rw [rt.gpr, setIfInBounds_ne' _ (by omega) (by decide)]; simp only [Vector.getElem_setIfInBounds]; rfl
        · rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl
        · exact word64At_frame_of_noWrite rt.frame (by simp [BitVec.toNat_add]; omega) hr.2.2.1
        · exact word64At_frame_of_noWrite rt.frame (by simp [BitVec.toNat_add]; omega) hr.2.2.2
    | 1, _ => -- movz x8, #977
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h9, h10, hr2, hr3⟩
      obtain ⟨t, _, _, rt⟩ := movz cur.ready (cur.guard hcont hnr) ⟨1, 0, 977, 8⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
        fun q _ => rt.frame q
      have hrLow := hb.rRead.low
      refine ⟨8, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide), ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide), movz_977]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h9]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h10]
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) hr2
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) hr3
    | 2, _ => -- movk x8, #1, lsl #32
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h9, h10, hr2, hr3⟩
      obtain ⟨t, _, _, rt⟩ := movk cur.ready (cur.guard hcont hnr) ⟨1, 2, 1, 8⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
        fun q _ => rt.frame q
      have hrLow := hb.rRead.low
      refine ⟨8, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide), ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide), movk_feC s h8]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h9]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h10]
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) hr2
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) hr3
    | 3, _ => -- ldp x11, x12, [x0, #16]
      refine step_ldp_contract good hdet hmem hnext hcont hpc ⟨1, 2, 12, 0, 11⟩ ?_
      intro s _ cur ⟨hb, h8, h9, h10, hr2, hr3⟩
      refine ⟨r.d2, r.d3, ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel,
        by decide, by decide, hnr, formAvoidsOkPL_append_left hcont.av, cur.bt,
        by intro h; simp at h, ?_⟩, ?_⟩
      · have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal (⟨1, 2, 12, 0, 11⟩ : LdpOffset.Fields).Rn s.regs +
            LdpOffset.offset ⟨1, 2, 12, 0, 11⟩ = rPtr + 16#64 := by
          change s.regs.gpr[0] + 16#64 = rPtr + 16#64; rw [hb.x0]
        rw [hbase]
        have hr3' : Word64At s (rPtr + 16#64 + 8#64) r.d3 := by simpa [BitVec.add_assoc] using hr3
        refine ldpView_of_word64At cur.sep hr2 hr3' ?_ (by have := hb.rRead.low; simp [BitVec.toNat_add]; omega)
        intro j hj
        have h1 := hb.rRead.normal (16 + j) (by omega)
        simpa only [BitVec.add_assoc, BitVec.ofNat_add] using h1
      · intro t rt hw
        refine ⟨hb.of_ldp rt hw (by decide) (by decide) (by decide) (by decide), ?_, ?_, ?_, ?_, ?_⟩
        · rw [rt.gpr, setIfInBounds_ne' _ (by omega) (by decide), setIfInBounds_ne' _ (by omega) (by decide), h8]
        · rw [rt.gpr, setIfInBounds_ne' _ (by omega) (by decide), setIfInBounds_ne' _ (by omega) (by decide), h9]
        · rw [rt.gpr, setIfInBounds_ne' _ (by omega) (by decide), setIfInBounds_ne' _ (by omega) (by decide), h10]
        · rw [rt.gpr, setIfInBounds_ne' _ (by omega) (by decide)]; simp only [Vector.getElem_setIfInBounds]; rfl
        · rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl
    | 4, _ => -- movn x15, #0
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h9, h10, h11, h12⟩
      obtain ⟨t, _, _, rt⟩ := movn cur.ready (cur.guard hcont hnr) ⟨1, 0, 0, 15⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      refine ⟨15, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h9]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h10]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h12]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide), movn_allOnes]
    | 5, _ => -- adds x8, x9, x8
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h9, h10, h11, h12, h15⟩
      obtain ⟨t, _, _, rt⟩ := addsShift cur.ready (cur.guard hcont hnr) ⟨1, 0, 8, 0, 9, 8⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have hres : IsaWitness.Forms.Impl.Forms.AddSubShift.result true false ⟨1, 0, 8, 0, 9, 8⟩
          (IsaWitness.Release.Export.KitL1.onGpr (IsaWitness.Release.Export.KitL1.gprVec (projRegs s))) = AddWithCarry r.d0 nC 0#1 := by
        change AddWithCarry (IsaWitness.Release.Export.KitL1.rd64G 9 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)))
          (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 false (IsaWitness.Release.Export.KitL1.rd64G 8 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)) <<< (0 : Nat)))
          (IsaWitness.Forms.Impl.Forms.AddSubImm.cin false) = _
        rw [BitVec.shiftLeft_zero]
        simp only [IsaWitness.Release.Export.KitL1.rd64G, ite_eq_right (by decide : (9 : BitVec 5).toNat ≠ 31),
          ite_eq_right (by decide : (8 : BitVec 5).toNat ≠ 31),
          Vector.getElem?_eq_getElem (by decide : (9 : BitVec 5).toNat < 31),
          Vector.getElem?_eq_getElem (by decide : (8 : BitVec 5).toNat < 31), Option.getD_some,
          IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2, IsaWitness.Forms.Impl.Forms.AddSubImm.cin,
          Bool.false_eq_true, ↓reduceIte]
        rw [gprVec_projRegs_bv s 9 9 (by decide) rfl, gprVec_projRegs_bv s 8 8 (by decide) rfl, h9, h8]
      have hawc := addWithCarry64_eq_adc64 r.d0 nC 0#1
      refine ⟨8, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide), hres]; exact hawc.1
      · rw [rt.out.2.2.1.2.2.1, hres]; exact hawc.2
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h9]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h10]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h12]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h15]
    | 6, _ => -- adcs x13, x10, xzr
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, hC, h9, h10, h11, h12, h15⟩
      obtain ⟨t, _, _, rt⟩ := adcs cur.ready (cur.guard hcont hnr) ⟨1, 31, 10, 13⟩
        (by decide +kernel) (by decide +kernel)
      have hc0_le : nC0 r ≤ 1 := adc64_cout_le r.d0 nC (by decide)
      have hres : carryResult false (IsaWitness.Forms.Impl.Forms.AddSubCarry.Adcs.operands ⟨1, 31, 10, 13⟩)
          (projRegs s) = AddWithCarry r.d1 0#64 (BitVec.ofNat 1 (nC0 r)) := by
        have hc' : (projRegs s).c = BitVec.ofNat 1 (nC0 r) := (IsaWitness.Release.Export.KitL1.projRegs_nzcv s cur.ready.el).2.2.1.trans hC
        unfold carryResult carryVal
        rw [hc']
        change (if true = true then AddWithCarry (IsaWitness.Release.Export.KitL1.rd64G 10 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)))
          (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 false (IsaWitness.Release.Export.KitL1.rd64G 31 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s))))
          (BitVec.ofNat 1 (nC0 r)) else _) = _
        simp only [↓reduceIte, IsaWitness.Release.Export.KitL1.rd64G, ite_eq_right (by decide : (10 : BitVec 5).toNat ≠ 31),
          Vector.getElem?_eq_getElem (by decide : (10 : BitVec 5).toNat < 31), Option.getD_some,
          IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2, Bool.false_eq_true]
        rw [gprVec_projRegs_bv s 10 10 (by decide) rfl, h10]
        rfl
      have hawc := addWithCarry64_eq_adc64 r.d1 0#64 (BitVec.ofNat 1 (nC0 r))
      have hcnat : (BitVec.ofNat 1 (nC0 r)).toNat = nC0 r := by simp only [BitVec.toNat_ofNat]; omega
      rw [hcnat] at hawc
      refine ⟨13, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide), hres]; exact hawc.1
      · rw [rt.out.2.2.1.2.2.1, hres]; exact hawc.2
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h9]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h10]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h12]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h15]
    | 7, _ => -- adcs x14, x11, xzr
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h13, hC, h9, h10, h11, h12, h15⟩
      obtain ⟨t, _, _, rt⟩ := adcs cur.ready (cur.guard hcont hnr) ⟨1, 31, 11, 14⟩
        (by decide +kernel) (by decide +kernel)
      have hc0_le : nC0 r ≤ 1 := adc64_cout_le r.d0 nC (by decide)
      have hc1_le : nC1 r ≤ 1 := adc64_cout_le r.d1 0#64 hc0_le
      have hres : carryResult false (IsaWitness.Forms.Impl.Forms.AddSubCarry.Adcs.operands ⟨1, 31, 11, 14⟩)
          (projRegs s) = AddWithCarry r.d2 0#64 (BitVec.ofNat 1 (nC1 r)) := by
        have hc' : (projRegs s).c = BitVec.ofNat 1 (nC1 r) := (IsaWitness.Release.Export.KitL1.projRegs_nzcv s cur.ready.el).2.2.1.trans hC
        unfold carryResult carryVal
        rw [hc']
        change (if true = true then AddWithCarry (IsaWitness.Release.Export.KitL1.rd64G 11 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)))
          (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 false (IsaWitness.Release.Export.KitL1.rd64G 31 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s))))
          (BitVec.ofNat 1 (nC1 r)) else _) = _
        simp only [↓reduceIte, IsaWitness.Release.Export.KitL1.rd64G, ite_eq_right (by decide : (11 : BitVec 5).toNat ≠ 31),
          Vector.getElem?_eq_getElem (by decide : (11 : BitVec 5).toNat < 31), Option.getD_some,
          IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2, Bool.false_eq_true]
        rw [gprVec_projRegs_bv s 11 11 (by decide) rfl, h11]
        rfl
      have hawc := addWithCarry64_eq_adc64 r.d2 0#64 (BitVec.ofNat 1 (nC1 r))
      have hcnat : (BitVec.ofNat 1 (nC1 r)).toNat = nC1 r := by simp only [BitVec.toNat_ofNat]; omega
      rw [hcnat] at hawc
      refine ⟨14, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h13]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide), hres]; exact hawc.1
      · rw [rt.out.2.2.1.2.2.1, hres]; exact hawc.2
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h9]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h10]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h12]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h15]
    | 8, _ => -- adcs x16, x12, xzr
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h13, h14, hC, h9, h10, h11, h12, h15⟩
      obtain ⟨t, _, _, rt⟩ := adcs cur.ready (cur.guard hcont hnr) ⟨1, 31, 12, 16⟩
        (by decide +kernel) (by decide +kernel)
      have hc0_le : nC0 r ≤ 1 := adc64_cout_le r.d0 nC (by decide)
      have hc1_le : nC1 r ≤ 1 := adc64_cout_le r.d1 0#64 hc0_le
      have hc2_le : nC2 r ≤ 1 := adc64_cout_le r.d2 0#64 hc1_le
      have hres : carryResult false (IsaWitness.Forms.Impl.Forms.AddSubCarry.Adcs.operands ⟨1, 31, 12, 16⟩)
          (projRegs s) = AddWithCarry r.d3 0#64 (BitVec.ofNat 1 (nC2 r)) := by
        have hc' : (projRegs s).c = BitVec.ofNat 1 (nC2 r) := (IsaWitness.Release.Export.KitL1.projRegs_nzcv s cur.ready.el).2.2.1.trans hC
        unfold carryResult carryVal
        rw [hc']
        change (if true = true then AddWithCarry (IsaWitness.Release.Export.KitL1.rd64G 12 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)))
          (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 false (IsaWitness.Release.Export.KitL1.rd64G 31 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s))))
          (BitVec.ofNat 1 (nC2 r)) else _) = _
        simp only [↓reduceIte, IsaWitness.Release.Export.KitL1.rd64G, ite_eq_right (by decide : (12 : BitVec 5).toNat ≠ 31),
          Vector.getElem?_eq_getElem (by decide : (12 : BitVec 5).toNat < 31), Option.getD_some,
          IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2, Bool.false_eq_true]
        rw [gprVec_projRegs_bv s 12 12 (by decide) rfl, h12]
        rfl
      have hawc := addWithCarry64_eq_adc64 r.d3 0#64 (BitVec.ofNat 1 (nC2 r))
      have hcnat : (BitVec.ofNat 1 (nC2 r)).toNat = nC2 r := by simp only [BitVec.toNat_ofNat]; omega
      rw [hcnat] at hawc
      refine ⟨16, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h13]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h14]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide), hres]; exact hawc.1
      · rw [rt.out.2.2.1.2.2.1, hres]; exact hawc.2
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h9]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h10]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h12]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h15]
    | 9, _ => -- csinc w17, wzr, wzr, lo
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h13, h14, h16, hC, h9, h10, h11, h12, h15⟩
      obtain ⟨t, _, _, rt⟩ := csinc cur.ready (cur.guard hcont hnr) ⟨0, 31, 3, 31, 17⟩
        (by decide +kernel) (by decide +kernel)
      have hc3_le : nC3 r ≤ 1 := add4_cout_le r ⟨nC, 0#64, 0#64, 0#64⟩
      have hkeepC : t.regs.PSTATE.C = BitVec.ofNat 1 (nC3 r) := by
        rw [rt.out.2.2.1.2.2.1]
        have hbit : ∀ (a b c d : BitVec 1), Sail.BitVec.extractLsb (a +++ b +++ c +++ d) 1 1 = c := by decide
        unfold IsaWitness.Release.Export.KitL1.userNZCV
        rw [hbit, (IsaWitness.Release.Export.KitL1.projRegs_nzcv s cur.ready.el).2.2.1, hC]
      refine ⟨17, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, hkeepC, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h13]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h14]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h16]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        exact csinc_cset_hs s cur.ready.el hc3_le hC
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h9]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h10]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h12]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h15]
    | 10, _ => -- csinc x15, x15, x15, lo
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h13, h14, h16, h17, hC, h9, h10, h11, h12, h15⟩
      obtain ⟨t, _, _, rt⟩ := csinc cur.ready (cur.guard hcont hnr) ⟨1, 15, 3, 15, 15⟩
        (by decide +kernel) (by decide +kernel)
      have hc3_le : nC3 r ≤ 1 := add4_cout_le r ⟨nC, 0#64, 0#64, 0#64⟩
      refine ⟨15, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h13]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h14]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h16]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h17]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        exact csinc_cinc_lo s cur.ready.el hc3_le hC h15
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h9]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h10]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h12]
    | 11, _ => -- neg x17, x17
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h13, h14, h16, h17, h15, h9, h10, h11, h12⟩
      obtain ⟨t, _, _, rt⟩ := subShift cur.ready (cur.guard hcont hnr) ⟨1, 0, 17, 0, 31, 17⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      refine ⟨17, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h13]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h14]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h16]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide), negX_val _ 17 17 (by decide),
            gprVec_projRegs_bv s 17 17 (by decide) rfl, h17]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h15]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h9]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h10]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h12]
    | 12, _ => -- and x9, x15, x9
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h13, h14, h16, h17, h15, h9, h10, h11, h12⟩
      obtain ⟨t, _, _, rt⟩ := andReg cur.ready (cur.guard hcont hnr) ⟨1, 0, 9, 0, 15, 9⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      refine ⟨9, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h13]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h14]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h16]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h17]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h15]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        unfold logicalValue; rw [andX_val _ 9 15 9 (by decide) (by decide),
          gprVec_projRegs_bv s 15 15 (by decide) rfl, gprVec_projRegs_bv s 9 9 (by decide) rfl, h15, h9]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h10]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h12]
    | 13, _ => -- and x10, x15, x10
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h13, h14, h16, h17, h15, h9, h10, h11, h12⟩
      obtain ⟨t, _, _, rt⟩ := andReg cur.ready (cur.guard hcont hnr) ⟨1, 0, 10, 0, 15, 10⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      refine ⟨10, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h13]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h14]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h16]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h17]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h15]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h9]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        unfold logicalValue; rw [andX_val _ 10 15 10 (by decide) (by decide),
          gprVec_projRegs_bv s 15 15 (by decide) rfl, gprVec_projRegs_bv s 10 10 (by decide) rfl, h15, h10]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h12]
    | 14, _ => -- and x8, x17, x8
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h13, h14, h16, h17, h15, h9, h10, h11, h12⟩
      obtain ⟨t, _, _, rt⟩ := andReg cur.ready (cur.guard hcont hnr) ⟨1, 0, 8, 0, 17, 8⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      refine ⟨8, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        unfold logicalValue; rw [andX_val _ 8 17 8 (by decide) (by decide),
          gprVec_projRegs_bv s 17 17 (by decide) rfl, gprVec_projRegs_bv s 8 8 (by decide) rfl, h17, h8]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h13]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h14]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h16]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h17]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h15]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h9]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h10]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h12]
    | 15, _ => -- and x13, x17, x13
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h13, h14, h16, h17, h15, h9, h10, h11, h12⟩
      obtain ⟨t, _, _, rt⟩ := andReg cur.ready (cur.guard hcont hnr) ⟨1, 0, 13, 0, 17, 13⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      refine ⟨13, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        unfold logicalValue; rw [andX_val _ 13 17 13 (by decide) (by decide),
          gprVec_projRegs_bv s 17 17 (by decide) rfl, gprVec_projRegs_bv s 13 13 (by decide) rfl, h17, h13]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h14]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h16]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h17]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h15]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h9]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h10]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h12]
    | 16, _ => -- and x11, x15, x11
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h13, h14, h16, h17, h15, h9, h10, h11, h12⟩
      obtain ⟨t, _, _, rt⟩ := andReg cur.ready (cur.guard hcont hnr) ⟨1, 0, 11, 0, 15, 11⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      refine ⟨11, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h13]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h14]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h16]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h17]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h15]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h9]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h10]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        unfold logicalValue; rw [andX_val _ 11 15 11 (by decide) (by decide),
          gprVec_projRegs_bv s 15 15 (by decide) rfl, gprVec_projRegs_bv s 11 11 (by decide) rfl, h15, h11]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h12]
    | 17, _ => -- orr x8, x9, x8
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h13, h14, h16, h17, h15, h9, h10, h11, h12⟩
      obtain ⟨t, _, _, rt⟩ := orr cur.ready (cur.guard hcont hnr) ⟨1, 0, 8, 0, 9, 8⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      refine ⟨8, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        unfold orrValue; rw [orrX_val _ 8 9 8 (by decide) (by decide),
          gprVec_projRegs_bv s 9 9 (by decide) rfl, gprVec_projRegs_bv s 8 8 (by decide) rfl, h9, h8]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h13]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h14]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h16]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h17]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h15]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h10]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h12]
    | 18, _ => -- orr x10, x10, x13
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h13, h14, h16, h17, h15, h10, h11, h12⟩
      obtain ⟨t, _, _, rt⟩ := orr cur.ready (cur.guard hcont hnr) ⟨1, 0, 13, 0, 10, 10⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      refine ⟨10, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        unfold orrValue; rw [orrX_val _ 13 10 10 (by decide) (by decide),
          gprVec_projRegs_bv s 10 10 (by decide) rfl, gprVec_projRegs_bv s 13 13 (by decide) rfl, h10, h13]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h14]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h16]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h17]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h15]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h12]
    | 19, _ => -- and x12, x15, x12
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h10, h14, h16, h17, h15, h11, h12⟩
      obtain ⟨t, _, _, rt⟩ := andReg cur.ready (cur.guard hcont hnr) ⟨1, 0, 12, 0, 15, 12⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      refine ⟨12, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h10]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h14]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h16]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h17]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        unfold logicalValue; rw [andX_val _ 12 15 12 (by decide) (by decide),
          gprVec_projRegs_bv s 15 15 (by decide) rfl, gprVec_projRegs_bv s 12 12 (by decide) rfl, h15, h12]
    | 20, _ => -- and x9, x17, x14
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, h8, h10, h14, h16, h17, h11, h12⟩
      obtain ⟨t, _, _, rt⟩ := andReg cur.ready (cur.guard hcont hnr) ⟨1, 0, 14, 0, 17, 9⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      refine ⟨9, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h10]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        unfold logicalValue; rw [andX_val _ 14 17 9 (by decide) (by decide),
          gprVec_projRegs_bv s 17 17 (by decide) rfl, gprVec_projRegs_bv s 14 14 (by decide) rfl, h17, h14]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h16]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h17]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h12]
    | 21, _ => -- stp x8, x10, [x0, #0]
      refine step_stp_half_contract good hdet hmem hnext hcont hpc ⟨1, 0, 10, 0, 8⟩
        (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) ?_
      intro s _ cur ⟨hb, h8, h10, h9, h16, h17, h11, h12⟩
      have hva : pairVa ⟨1, 0, 10, 0, 8⟩ s = rPtr + BitVec.ofNat 64 (16 * 0) := by
        change s.regs.gpr[0] + 0#64 = rPtr + 0#64; rw [hb.x0]
      have hd1 : storeData 64 (⟨1, 0, 10, 0, 8⟩ : StpOffset.Fields).Rt s.regs = nOut0 r := by
        change s.regs.gpr[8] = _; exact h8
      have hd2 : storeData 64 (⟨1, 0, 10, 0, 8⟩ : StpOffset.Fields).Rt2 s.regs = nOut1 r := by
        change s.regs.gpr[10] = _; exact h10
      rw [hva]
      refine ⟨norm_writeHalfGuard16 (k := 0) (by decide) cur hcont hnr hb.rRead hb.rWrite,
        fun q hq => hb.rWrite.inW16 (k := 0) (by decide) hq, ?_⟩
      intro t rt hw
      refine ⟨hb.of_stp (k := 0) (by decide) rt hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hw0 := word64At_of_pairPost_lo rt
        rw [hd1] at hw0
        have hz : rPtr + BitVec.ofNat 64 (16 * 0) = rPtr := BitVec.add_zero rPtr
        rw [hz] at hw0; exact hw0
      · have hw1 := word64At_of_pairPost_hi rt
        rw [hd2] at hw1
        have hz : rPtr + BitVec.ofNat 64 (16 * 0) + 8#64 = rPtr + 8#64 := by rw [BitVec.add_zero]
        rw [hz] at hw1; exact hw1
      · rw [rt.gpr, h9]
      · rw [rt.gpr, h16]
      · rw [rt.gpr, h17]
      · rw [rt.gpr, h11]
      · rw [rt.gpr, h12]
    | 22, _ => -- and x8, x17, x16
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, ho0, ho1, h9, h16, h17, h11, h12⟩
      obtain ⟨t, _, _, rt⟩ := andReg cur.ready (cur.guard hcont hnr) ⟨1, 0, 16, 0, 17, 8⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
        fun q _ => rt.frame q
      have hrLow := hb.rRead.low
      refine ⟨8, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact word64At_frame_of_noWrite hframe (by omega) ho0
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ho1
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h9]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        unfold logicalValue; rw [andX_val _ 16 17 8 (by decide) (by decide),
          gprVec_projRegs_bv s 17 17 (by decide) rfl, gprVec_projRegs_bv s 16 16 (by decide) rfl, h17, h16]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h11]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h12]
    | 23, _ => -- orr x9, x11, x9
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, ho0, ho1, h9, h8, h11, h12⟩
      obtain ⟨t, _, _, rt⟩ := orr cur.ready (cur.guard hcont hnr) ⟨1, 0, 9, 0, 11, 9⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
        fun q _ => rt.frame q
      have hrLow := hb.rRead.low
      refine ⟨9, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide), ?_, ?_, ?_, ?_, ?_⟩
      · exact word64At_frame_of_noWrite hframe (by omega) ho0
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ho1
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        unfold orrValue; rw [orrX_val _ 9 11 9 (by decide) (by decide),
          gprVec_projRegs_bv s 11 11 (by decide) rfl, gprVec_projRegs_bv s 9 9 (by decide) rfl, h11, h9]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h8]
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h12]
    | 24, _ => -- orr x8, x12, x8
      refine step_reg_contract good hdet hmem hnext hcont hpc ?_
      intro s _ cur ⟨hb, ho0, ho1, h9, h8, h12⟩
      obtain ⟨t, _, _, rt⟩ := orr cur.ready (cur.guard hcont hnr) ⟨1, 0, 8, 0, 12, 8⟩
        (by decide +kernel) (by decide +kernel) (by decide +kernel)
      have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
        fun q _ => rt.frame q
      have hrLow := hb.rRead.low
      refine ⟨8, _, _, t, rt, fun hw => ?_⟩
      refine ⟨hb.of_reg rt hw (by decide) (by decide), ?_, ?_, ?_, ?_⟩
      · exact word64At_frame_of_noWrite hframe (by omega) ho0
      · exact word64At_frame_of_noWrite hframe (by simp [BitVec.toNat_add]; omega) ho1
      · rw [rt.out.2.1, setIfInBounds_ne' _ (by omega) (by decide), h9]
      · rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
        unfold orrValue; rw [orrX_val _ 8 12 8 (by decide) (by decide),
          gprVec_projRegs_bv s 12 12 (by decide) rfl, gprVec_projRegs_bv s 8 8 (by decide) rfl, h12, h8]
    | 25, _ => -- stp x9, x8, [x0, #16]
      refine step_stp_half_contract good hdet hmem hnext hcont hpc ⟨1, 2, 8, 0, 9⟩
        (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) ?_
      intro s _ cur ⟨hb, ho0, ho1, h9, h8⟩
      have hva : pairVa ⟨1, 2, 8, 0, 9⟩ s = rPtr + BitVec.ofNat 64 (16 * 1) := by
        change s.regs.gpr[0] + 16#64 = rPtr + 16#64; rw [hb.x0]
      have hd1 : storeData 64 (⟨1, 2, 8, 0, 9⟩ : StpOffset.Fields).Rt s.regs = nOut2 r := by
        change s.regs.gpr[9] = _; exact h9
      have hd2 : storeData 64 (⟨1, 2, 8, 0, 9⟩ : StpOffset.Fields).Rt2 s.regs = nOut3 r := by
        change s.regs.gpr[8] = _; exact h8
      rw [hva]
      refine ⟨norm_writeHalfGuard16 (k := 1) (by decide) cur hcont hnr hb.rRead hb.rWrite,
        fun q hq => hb.rWrite.inW16 (k := 1) (by decide) hq, ?_⟩
      intro t rt hw
      have hrLow := hb.rRead.low
      refine ⟨hb.of_stp (k := 1) (by decide) rt hw, ?_, ?_, ?_, ?_⟩
      · exact word64At_frame_of_pairPost rt (by omega)
          (by simpa [BitVec.add_zero] using disjoint_foot16_01 hrLow (off := 0) (by decide)) ho0
      · exact word64At_frame_of_pairPost rt (by simp [BitVec.toNat_add]; omega)
          (disjoint_foot16_01 hrLow (off := 8) (by decide)) ho1
      · have hw2 := word64At_of_pairPost_lo rt
        rw [hd1] at hw2; exact hw2
      · have hw3 := word64At_of_pairPost_hi rt
        rw [hd2] at hw3
        have h24 : rPtr + BitVec.ofNat 64 (16 * 1) + 8#64 = rPtr + 24#64 := by
          rw [BitVec.add_assoc]; rfl
        rw [h24] at hw3; exact hw3
    | _ + 26, h => omega

end CertiFFI.Programs.Signer.Function.CTKernel.FE
end
