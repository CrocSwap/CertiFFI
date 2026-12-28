/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Spec
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Step
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Cmov
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.FromBytes
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeToBytesWalk
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Static
public import CertiFFI.Card.Walk.ExtrRev

/-! Binary-to-math functional correctness contract for `ct_fe_to_bytes` (23w straight-line,
1 `bl` call to `ct_fe_norm`, 64B stack frame `[sp1, sp1 + 64)`). Joins generated
`CtFeToBytesWalk.walk_run` with `FE.Spec.{FeMemAt, Bytes32MemAt, feToBytes}`. -/

open IsaWitness.Release.Export.KitStore (storeVAB)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs formAvoidsOkPL_append_left site_bti)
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
open IsaWitness.Release.Export.KitStore (storeVAB)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open CertiFFI.Programs.Signer.Function.CTKernel.FE.Static (StaticAt Frame tlsDest protectedLocs checks staticAt)
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeToBytes
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeToBytesWalk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open IsaWitness.Forms.Impl
open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes pbytes2 loadVal storeData)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch

private theorem tb_checked : (List.range count).all (checks listing) = true := by
  decide +kernel

private theorem tb_facts {i : Nat} (hi : i < count) : StaticAt listing i :=
  staticAt tb_checked hi

private theorem tb_op_plain {i : Nat} (hi : i < 22) :
    tlsDest (listing.op i) = none ∧
    protectedLocs (listing.op i) = rebuildAvoid ++ fpLocs ++ btLocs := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _
  | 19, _ | 20, _ | 21, _ => exact ⟨rfl, rfl⟩
  | _ + 22, h => omega

private theorem tb_cont {i : Nat} (hi : i < 22) : Continues (words i) := by
  have f := tb_facts (Nat.lt_trans hi (by decide : 22 < count))
  have ⟨htls, hloc⟩ := tb_op_plain hi
  have hfr : ChecksFor (rebuildAvoid ++ fpLocs ++ btLocs) (words i) := by
    have hf := f.frame
    unfold CertiFFI.Programs.Signer.Function.CTKernel.FE.Static.Frame at hf
    rw [htls, hloc] at hf
    exact hf
  exact hfr.cont rfl f.notEret

private theorem tb_pcAt_succ (base : BitVec 64) (i : Nat) :
    pcAt base i + 4#64 = pcAt base (i + 1) := by
  unfold pcAt
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem setIfInBounds_ne_tb (g : Vector (BitVec 64) 31) {d i : Nat}
    (hi : i < 31) (hne : i ≠ d) (v : BitVec 64) :
    (g.setIfInBounds d v)[i] = g[i] := by
  rw [Vector.getElem_setIfInBounds]
  split
  · omega
  · rfl

theorem rev64_extractLsb' (v : BitVec 64) {j : Nat} (hj : j < 8) :
    (rev64 v).extractLsb' (8 * j) 8 = BitVec.setWidth 8 (v >>> (8 * (7 - j))) := by
  unfold rev64
  apply BitVec.eq_of_getElem_eq
  intro k hk
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
    | _ + 8, h => omega
  | _ + 8, h => omega

theorem bytes32MemAt_of_rev64_words {s : State} {outPtr : BitVec 64} {n : Limbs4}
    (h0 : Word64At s outPtr (rev64 n.d3))
    (h1 : Word64At s (outPtr + 8#64) (rev64 n.d2))
    (h2 : Word64At s (outPtr + 16#64) (rev64 n.d1))
    (h3 : Word64At s (outPtr + 24#64) (rev64 n.d0)) :
    Bytes32MemAt s outPtr (toBytes4 n) := by
  intro j hj
  unfold toBytes4
  by_cases hlt8 : j < 8
  · simp only [hlt8, ite_true, Nat.mod_eq_of_lt hlt8]
    rw [h0 j hlt8, rev64_extractLsb' n.d3 hlt8]
  · by_cases hlt16 : j < 16
    · have hj' : j - 8 < 8 := by omega
      have hmod : j % 8 = j - 8 := by omega
      have haddr : outPtr + BitVec.ofNat 64 j = outPtr + 8#64 + BitVec.ofNat 64 (j - 8) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp only [hlt8, hlt16, ite_false, ite_true, hmod]
      rw [haddr, h1 (j - 8) hj', rev64_extractLsb' n.d2 hj']
    · by_cases hlt24 : j < 24
      · have hj' : j - 16 < 8 := by omega
        have hmod : j % 8 = j - 16 := by omega
        have haddr : outPtr + BitVec.ofNat 64 j = outPtr + 16#64 + BitVec.ofNat 64 (j - 16) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        simp only [hlt8, hlt16, hlt24, ite_false, ite_true, hmod]
        rw [haddr, h2 (j - 16) hj', rev64_extractLsb' n.d1 hj']
      · have hj' : j - 24 < 8 := by omega
        have hmod : j % 8 = j - 24 := by omega
        have haddr : outPtr + BitVec.ofNat 64 j = outPtr + 24#64 + BitVec.ofNat 64 (j - 24) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        simp only [hlt8, hlt16, hlt24, ite_false, hmod]
        rw [haddr, h3 (j - 24) hj', rev64_extractLsb' n.d0 hj']

/-- Access bundle for the 64-byte stack frame `[sp1, sp1 + 64)` of `ct_fe_to_bytes`,
wrapping `CalleeFrame.StackBudget` with the single 8-byte store slot at `sp1 + 48#64` for `str x19, [sp, #48]`. -/
structure Stack64Access (E : Env) (s : State) (sp1 : BitVec 64) : Prop where
  budget : CalleeFrame.StackBudget E s sp1 64
  store8_48 : StoreAccess s (sp1 + 48#64) 8

theorem Stack64Access.carry {E : Env} {s t : State} {sp1 : BitVec 64}
    (h : Stack64Access E s sp1) (w : Walks (seeReset s) (seeReset t)) :
    Stack64Access E t sp1 :=
  ⟨h.budget.carry w, h.store8_48.carry w⟩

private theorem tb_writeGuard16 {E : Env} {pc : BitVec 64} {w : BitVec 32} {s : State}
    {sp1 : BitVec 64} {k : Nat} (hk : k < 3)
    (cur : Cursor E.code s pc w) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hsp : s.regs.SP_EL0 = sp1) (hstk : Stack64Access E s sp1) :
    WriteGuard s w 31#5 (sp1 + BitVec.ofNat 64 (16 * k)) (pbytes2 64) := by
  have hacc := hstk.budget.w16 k (by omega)
  refine ⟨nr, formAvoidsOkPL_append_left hw.av, cur.bt, fun c hc => cur.small c hc, cur.sep,
    hacc.alias, fun _ => by rw [hsp]; simpa using hstk.budget.alignBits 0 (by decide), hacc.wr,
    hstk.budget.align16_at k, Or.inr (Or.inr (Or.inr (Or.inr rfl))), hacc.low⟩

private theorem tb_writeGuard8_48 {E : Env} {pc : BitVec 64} {w : BitVec 32} {s : State}
    {sp1 : BitVec 64} (cur : Cursor E.code s pc w) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hsp : s.regs.SP_EL0 = sp1) (hstk : Stack64Access E s sp1) :
    WriteGuard s w 31#5 (sp1 + 48#64) (dbytes 64) := by
  have hacc := hstk.store8_48
  refine ⟨nr, formAvoidsOkPL_append_left hw.av, cur.bt, fun c hc => cur.small c hc, cur.sep,
    hacc.alias, fun _ => by rw [hsp]; simpa using hstk.budget.alignBits 0 (by decide), hacc.wr,
    hstk.budget.align8_at 6, Or.inr (Or.inr (Or.inr (Or.inl rfl))), hacc.low⟩

/-- 8-byte-aligned output buffer access (read `NormalLeaf` + 16B pair write) for `ct_fe_to_bytes`. -/
structure ToBytesOutAccess (E : Env) (s : State) (outPtr : BitVec 64) : Prop where
  r : FeReadAccess s outPtr
  w : FeWriteAccess E s outPtr

theorem ToBytesOutAccess.carry {E : Env} {s t : State} {outPtr : BitVec 64}
    (h : ToBytesOutAccess E s outPtr) (w : Walks (seeReset s) (seeReset t)) :
    ToBytesOutAccess E t outPtr :=
  ⟨h.r.carry w, h.w.carry w⟩

private theorem tb_writeHalfGuardOut16 {E : Env} {pc : BitVec 64} {w : BitVec 32} {s : State}
    {outPtr : BitVec 64} {k : Nat} (hk : k < 2)
    (cur : Cursor E.code s pc w) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hoW : ToBytesOutAccess E s outPtr) :
    WriteHalfGuard s w 19#5 (outPtr + BitVec.ofNat 64 (16 * k)) (pbytes2 64) := by
  have hacc := hoW.w.w16 k hk
  refine ⟨nr, formAvoidsOkPL_append_left hw.av, cur.bt, fun c hc => cur.small c hc, cur.sep,
    hacc.alias, fun h => by simp at h, hacc.wr, ?_, isAligned8_add16 hoW.w.align k, hacc.low⟩
  intro i hi
  have hadd : outPtr + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 i =
      outPtr + BitVec.ofNat 64 (16 * k + i) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hadd]; exact hoW.r.normal (16 * k + i) (by change i < 16 at hi; omega)

private theorem tb_disj_slot {p : BitVec 64} {off1 off2 n2 m : Nat}
    (hlow : p.toNat + m ≤ 2 ^ 55) (h1 : off1 + 8 ≤ m) (h2 : off2 + n2 ≤ m)
    (hdisj : off1 + 8 ≤ off2 ∨ off2 + n2 ≤ off1) :
    ∀ j < 8, ¬ InFoot (p + BitVec.ofNat 64 off2) n2 (p + BitVec.ofNat 64 off1 + BitVec.ofNat 64 j) := by
  intro j hj ⟨i, hi, heq⟩
  have hL : (p + BitVec.ofNat 64 off1 + BitVec.ofNat 64 j).toNat < 2 ^ 55 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hR : (p + BitVec.ofNat 64 off2 + BitVec.ofNat 64 i).toNat < 2 ^ 55 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hnat := tagEq_low_toNat hL hR heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  omega

private theorem tb_not_inFoot_sub {p q : BitVec 64} {off n m : Nat}
    (hm : off + n ≤ m) (hq : ¬ InFoot p m q) : ¬ InFoot (p + BitVec.ofNat 64 off) n q :=
  fun h => hq (inFoot_sub hm h)

private theorem rev_step_eval_reg (s : State) (rn : BitVec 5) (rni : Nat)
    (hrn : rn.toNat = rni) (hlt : rni < 31) (v : BitVec 64) (hreg : s.regs.gpr[rni] = v) :
    IsaWitness.Forms.Impl.Forms.Reversal.Byte.value .X64 rn (IsaWitness.Release.Export.KitL1.onGpr (IsaWitness.Release.Export.KitL1.gprVec (projRegs s))) =
      rev64 v := by
  rw [rev64_eq_byteSwapX64]
  simp only [IsaWitness.Release.Export.KitL1.rd64G, ite_eq_right (by omega : rn.toNat ≠ 31),
    Vector.getElem?_eq_getElem (by omega : rn.toNat < 31), Option.getD_some]
  rw [gprVec_projRegs_bv s rn rni hlt hrn, hreg]

/-- Callee-contract shape for `ct_fe_norm` at `normTarget` returning to `retPC` (with `x0 = sp1`, `SP = sp1`),
stated as a genuine `Region.Contract` from `normTarget` to `retPC` (through `ret`). -/
def NormOnStack64CalleeContract (E : Env) (normTarget retPC sp1 outPtr : BitVec 64)
    (a : Limbs4) (s₀ : State) : Prop :=
  Contract E normTarget retPC
    (fun u =>
      u.regs.gpr[0] = sp1 ∧ u.regs.gpr[19] = outPtr ∧ u.regs.gpr[30] = retPC ∧ u.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 20 ≤ reg → reg < 29 → u.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At u (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At u (sp1 + 40#64) s₀.regs.gpr[30] ∧
      Word64At u (sp1 + 48#64) s₀.regs.gpr[19] ∧
      Stack64Access E u sp1 ∧ ToBytesOutAccess E u outPtr ∧ FeMemAt u sp1 a ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 64 q →
        el0ReadByte? u q = el0ReadByte? s₀ q))
    (fun t =>
      t.regs.gpr[19] = outPtr ∧ t.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 20 ≤ reg → reg < 29 → t.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At t (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At t (sp1 + 40#64) s₀.regs.gpr[30] ∧
      Word64At t (sp1 + 48#64) s₀.regs.gpr[19] ∧
      Stack64Access E t sp1 ∧ ToBytesOutAccess E t outPtr ∧ FeMemAt t sp1 (feNorm a) ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 64 q →
        el0ReadByte? t q = el0ReadByte? s₀ q))

/-- Step invariant for `ct_fe_to_bytes` across PCs `0..22`. -/
def ToBytesState (E : Env) (outPtr aPtr sp1 : BitVec 64) (a : Limbs4) (s₀ s : State) : Nat → Prop
  | 0 => s.regs.gpr[0] = outPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.SP_EL0 = sp1 + 64#64 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Stack64Access E s sp1 ∧ FeReadAccess s aPtr ∧ ToBytesOutAccess E s outPtr ∧
      FeMemAt s aPtr a ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 1 => s.regs.gpr[0] = outPtr ∧ s.regs.gpr[1] = aPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Stack64Access E s sp1 ∧ FeReadAccess s aPtr ∧ ToBytesOutAccess E s outPtr ∧
      FeMemAt s aPtr a ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 64 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 2 => s.regs.gpr[0] = outPtr ∧ s.regs.gpr[1] = aPtr ∧
      s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = a.d1 ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Stack64Access E s sp1 ∧ FeReadAccess s aPtr ∧ ToBytesOutAccess E s outPtr ∧
      Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 64 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 3 => s.regs.gpr[0] = outPtr ∧ s.regs.gpr[1] = aPtr ∧
      s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = a.d1 ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 20 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 48#64) s₀.regs.gpr[19] ∧
      Stack64Access E s sp1 ∧ FeReadAccess s aPtr ∧ ToBytesOutAccess E s outPtr ∧
      Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 64 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 4 => s.regs.gpr[1] = aPtr ∧ s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = a.d1 ∧
      s.regs.gpr[19] = outPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 20 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 48#64) s₀.regs.gpr[19] ∧
      Stack64Access E s sp1 ∧ FeReadAccess s aPtr ∧ ToBytesOutAccess E s outPtr ∧
      Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 64 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 5 => s.regs.gpr[0] = sp1 ∧ s.regs.gpr[1] = aPtr ∧
      s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = a.d1 ∧
      s.regs.gpr[19] = outPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 20 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 48#64) s₀.regs.gpr[19] ∧
      Stack64Access E s sp1 ∧ FeReadAccess s aPtr ∧ ToBytesOutAccess E s outPtr ∧
      Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 64 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 6 => s.regs.gpr[0] = sp1 ∧ s.regs.gpr[1] = aPtr ∧
      s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = a.d1 ∧
      s.regs.gpr[19] = outPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 20 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 40#64) s₀.regs.gpr[30] ∧
      Word64At s (sp1 + 48#64) s₀.regs.gpr[19] ∧
      Stack64Access E s sp1 ∧ FeReadAccess s aPtr ∧ ToBytesOutAccess E s outPtr ∧
      Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 64 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 7 => s.regs.gpr[0] = sp1 ∧ s.regs.gpr[1] = aPtr ∧
      s.regs.gpr[8] = a.d0 ∧ s.regs.gpr[9] = a.d1 ∧
      s.regs.gpr[19] = outPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 20 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 40#64) s₀.regs.gpr[30] ∧
      Word64At s (sp1 + 48#64) s₀.regs.gpr[19] ∧
      Stack64Access E s sp1 ∧ FeReadAccess s aPtr ∧ ToBytesOutAccess E s outPtr ∧
      Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 64 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 8 => s.regs.gpr[0] = sp1 ∧ s.regs.gpr[1] = aPtr ∧
      s.regs.gpr[19] = outPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 20 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s sp1 a.d0 ∧ Word64At s (sp1 + 8#64) a.d1 ∧
      Word64At s (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 40#64) s₀.regs.gpr[30] ∧
      Word64At s (sp1 + 48#64) s₀.regs.gpr[19] ∧
      Stack64Access E s sp1 ∧ FeReadAccess s aPtr ∧ ToBytesOutAccess E s outPtr ∧
      Word64At s (aPtr + 16#64) a.d2 ∧ Word64At s (aPtr + 24#64) a.d3 ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 64 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 9 => s.regs.gpr[0] = sp1 ∧ s.regs.gpr[8] = a.d2 ∧ s.regs.gpr[10] = a.d3 ∧
      s.regs.gpr[19] = outPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 20 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s sp1 a.d0 ∧ Word64At s (sp1 + 8#64) a.d1 ∧
      Word64At s (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 40#64) s₀.regs.gpr[30] ∧
      Word64At s (sp1 + 48#64) s₀.regs.gpr[19] ∧
      Stack64Access E s sp1 ∧ ToBytesOutAccess E s outPtr ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 64 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 10 => s.regs.gpr[0] = sp1 ∧ s.regs.gpr[19] = outPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 20 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 40#64) s₀.regs.gpr[30] ∧
      Word64At s (sp1 + 48#64) s₀.regs.gpr[19] ∧
      Stack64Access E s sp1 ∧ ToBytesOutAccess E s outPtr ∧ FeMemAt s sp1 a ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 64 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 11 => s.regs.gpr[19] = outPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 20 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 40#64) s₀.regs.gpr[30] ∧
      Word64At s (sp1 + 48#64) s₀.regs.gpr[19] ∧
      Stack64Access E s sp1 ∧ ToBytesOutAccess E s outPtr ∧ FeMemAt s sp1 (feNorm a) ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 64 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 12 => s.regs.gpr[8] = (feNorm a).d3 ∧ s.regs.gpr[9] = (feNorm a).d2 ∧
      s.regs.gpr[19] = outPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 20 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s sp1 (feNorm a).d0 ∧ Word64At s (sp1 + 8#64) (feNorm a).d1 ∧
      Word64At s (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 40#64) s₀.regs.gpr[30] ∧
      Word64At s (sp1 + 48#64) s₀.regs.gpr[19] ∧
      Stack64Access E s sp1 ∧ ToBytesOutAccess E s outPtr ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 64 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 13 => s.regs.gpr[8] = (feNorm a).d3 ∧ s.regs.gpr[9] = (feNorm a).d2 ∧
      s.regs.gpr[10] = (feNorm a).d1 ∧ s.regs.gpr[11] = (feNorm a).d0 ∧
      s.regs.gpr[19] = outPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 20 ≤ reg → reg < 29 → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 32#64) s₀.regs.gpr[29] ∧ Word64At s (sp1 + 40#64) s₀.regs.gpr[30] ∧
      Word64At s (sp1 + 48#64) s₀.regs.gpr[19] ∧
      Stack64Access E s sp1 ∧ ToBytesOutAccess E s outPtr ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 64 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 14 => s.regs.gpr[8] = (feNorm a).d3 ∧ s.regs.gpr[9] = (feNorm a).d2 ∧
      s.regs.gpr[10] = (feNorm a).d1 ∧ s.regs.gpr[11] = (feNorm a).d0 ∧
      s.regs.gpr[19] = outPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 20 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 48#64) s₀.regs.gpr[19] ∧
      Stack64Access E s sp1 ∧ ToBytesOutAccess E s outPtr ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 64 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 15 => s.regs.gpr[8] = rev64 (feNorm a).d3 ∧ s.regs.gpr[9] = (feNorm a).d2 ∧
      s.regs.gpr[10] = (feNorm a).d1 ∧ s.regs.gpr[11] = (feNorm a).d0 ∧
      s.regs.gpr[19] = outPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 20 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 48#64) s₀.regs.gpr[19] ∧
      Stack64Access E s sp1 ∧ ToBytesOutAccess E s outPtr ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 64 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 16 => s.regs.gpr[8] = rev64 (feNorm a).d3 ∧ s.regs.gpr[9] = rev64 (feNorm a).d2 ∧
      s.regs.gpr[10] = (feNorm a).d1 ∧ s.regs.gpr[11] = (feNorm a).d0 ∧
      s.regs.gpr[19] = outPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 20 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s (sp1 + 48#64) s₀.regs.gpr[19] ∧
      Stack64Access E s sp1 ∧ ToBytesOutAccess E s outPtr ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot sp1 64 q → el0ReadByte? s q = el0ReadByte? s₀ q)
  | 17 => s.regs.gpr[10] = (feNorm a).d1 ∧ s.regs.gpr[11] = (feNorm a).d0 ∧
      s.regs.gpr[19] = outPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 20 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s outPtr (rev64 (feNorm a).d3) ∧ Word64At s (outPtr + 8#64) (rev64 (feNorm a).d2) ∧
      Word64At s (sp1 + 48#64) s₀.regs.gpr[19] ∧
      Stack64Access E s sp1 ∧ ToBytesOutAccess E s outPtr ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot outPtr 32 q → ¬ InFoot sp1 64 q →
        el0ReadByte? s q = el0ReadByte? s₀ q)
  | 18 => s.regs.gpr[8] = rev64 (feNorm a).d1 ∧ s.regs.gpr[11] = (feNorm a).d0 ∧
      s.regs.gpr[19] = outPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 20 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s outPtr (rev64 (feNorm a).d3) ∧ Word64At s (outPtr + 8#64) (rev64 (feNorm a).d2) ∧
      Word64At s (sp1 + 48#64) s₀.regs.gpr[19] ∧
      Stack64Access E s sp1 ∧ ToBytesOutAccess E s outPtr ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot outPtr 32 q → ¬ InFoot sp1 64 q →
        el0ReadByte? s q = el0ReadByte? s₀ q)
  | 19 => s.regs.gpr[8] = rev64 (feNorm a).d1 ∧ s.regs.gpr[9] = rev64 (feNorm a).d0 ∧
      s.regs.gpr[19] = outPtr ∧ s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 20 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Word64At s outPtr (rev64 (feNorm a).d3) ∧ Word64At s (outPtr + 8#64) (rev64 (feNorm a).d2) ∧
      Word64At s (sp1 + 48#64) s₀.regs.gpr[19] ∧
      Stack64Access E s sp1 ∧ ToBytesOutAccess E s outPtr ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot outPtr 32 q → ¬ InFoot sp1 64 q →
        el0ReadByte? s q = el0ReadByte? s₀ q)
  | 20 => s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 20 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Bytes32MemAt s outPtr (feToBytes a) ∧
      Word64At s (sp1 + 48#64) s₀.regs.gpr[19] ∧
      Stack64Access E s sp1 ∧ ToBytesOutAccess E s outPtr ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot outPtr 32 q → ¬ InFoot sp1 64 q →
        el0ReadByte? s q = el0ReadByte? s₀ q)
  | 21 => s.regs.SP_EL0 = sp1 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Bytes32MemAt s outPtr (feToBytes a) ∧
      Stack64Access E s sp1 ∧ ToBytesOutAccess E s outPtr ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot outPtr 32 q → ¬ InFoot sp1 64 q →
        el0ReadByte? s q = el0ReadByte? s₀ q)
  | _ => s.regs.SP_EL0 = sp1 + 64#64 ∧
      (∀ reg (hr : reg < 31), 19 ≤ reg → s.regs.gpr[reg] = s₀.regs.gpr[reg]) ∧
      Bytes32MemAt s outPtr (feToBytes a) ∧
      Stack64Access E s sp1 ∧ ToBytesOutAccess E s outPtr ∧
      (∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot outPtr 32 q → ¬ InFoot sp1 64 q →
        el0ReadByte? s q = el0ReadByte? s₀ q)

/-- Full binary-to-math `Region.Contract` for `ct_fe_to_bytes` (entry `pcAt base 0` to `ret` at `pcAt base 22`). -/
theorem ct_fe_to_bytes_contract
    (E : Env) (good : E.Safe) (hdet : CodeDet E) (base normTarget : BitVec 64)
    (blW : BitVec 32) (blImm : BitVec 26)
    (hcode : ∀ i < count, i ≠ 10 → E.code (pcAt base i) (words i))
    (hbl : CalleeFrame.BlSite E (pcAt base 10) normTarget blW blImm)
    (outPtr aPtr sp1 : BitVec 64) (a : Limbs4) (s₀ : State)
    (hdisjAS : ∀ j < 32, ¬ InFoot sp1 64 (aPtr + BitVec.ofNat 64 j))
    (hdisjSO : ∀ j < 64, ¬ InFoot outPtr 32 (sp1 + BitVec.ofNat 64 j))
    (hnorm : NormOnStack64CalleeContract E normTarget (pcAt base 11) sp1 outPtr a s₀) :
    Contract E (pcAt base 0) (pcAt base (count - 1))
      (fun s => ToBytesState E outPtr aPtr sp1 a s₀ s 0)
      (fun t => ToBytesState E outPtr aPtr sp1 a s₀ t 22) := by
  refine walk_run E base (fun i s => ToBytesState E outPtr aPtr sp1 a s₀ s i) ?_
  intro i hi
  have hi22 : i < 22 := by change i + 1 < 23 at hi; omega
  have hpc := tb_pcAt_succ base i
  match i, hi22 with
  | 0, _ => -- sub sp, sp, #64
    have hmem := hcode 0 (by decide) (by decide)
    have hnext := hcode 1 (by decide) (by decide)
    have hcont := tb_cont (i := 0) (by decide)
    have hnr := (tb_facts (i := 0) (by decide)).nr
    refine step_sp_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hx0, hx1, hsp, hcal, hstk, haR, hoW, ha, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := subSp cur.ready (cur.guard hcont hnr) ⟨1, 31, 31, 64, 0⟩
      (by decide) (by decide +kernel) (by decide +kernel)
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q :=
      fun q _ => rt.frame q
    have hsp' : t.regs.SP_EL0 = sp1 := by
      rw [rt.sp]
      unfold IsaWitness.Release.Export.KitL1.addSubImmU IsaWitness.Release.Export.KitL1.op64U IsaWitness.Forms.Impl.Forms.AddSubImm.immOf
      simp only [dite_eq_right (by decide : ¬ (31 : BitVec 5).toNat < 31), IsaWitness.Release.Export.KitL1.awc_sub64, projRegs]
      change s.regs.SP_EL0 - 64#64 = sp1; rw [hsp]; bv_omega
    have haLow := haR.low
    refine ⟨_, t, rt, fun hw => ⟨by rw [rt.gpr, hx0], by rw [rt.gpr, hx1], hsp',
      fun reg hreg h19 => by rw [rt.gpr, hcal reg hreg h19],
      hstk.carry hw, haR.carry hw, hoW.carry hw,
      ⟨word64At_frame_of_noWrite hframe (by omega) ha.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha.2.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha.2.2.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha.2.2.2⟩,
      fun q hlo _ => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo]⟩⟩
  | 1, _ => -- ldp x8, x9, [x1, #0]
    have hmem := hcode 1 (by decide) (by decide)
    have hnext := hcode 2 (by decide) (by decide)
    have hcont := tb_cont (i := 1) (by decide)
    have hnr := (tb_facts (i := 1) (by decide)).nr
    refine step_ldp_contract good hdet hmem hnext hcont hpc ⟨1, 0, 9, 1, 8⟩ ?_
    intro s _ cur ⟨hx0, hx1, hsp, hcal, hstk, haR, hoW, ha, hmem0⟩
    refine ⟨a.d0, a.d1, ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel,
      by decide, by decide, hnr, formAvoidsOkPL_append_left hcont.av, cur.bt,
      by intro h; simp at h, ?_⟩, ?_⟩
    · have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal (⟨1, 0, 9, 1, 8⟩ : LdpOffset.Fields).Rn s.regs +
          LdpOffset.offset ⟨1, 0, 9, 1, 8⟩ = aPtr := by
        change s.regs.gpr[1] + 0#64 = aPtr; rw [hx1, BitVec.add_zero]
      rw [hbase]
      exact ldpView_of_word64At cur.sep ha.1 ha.2.1
        (fun j hj => haR.normal j (by omega)) (by have := haR.low; omega)
    · intro t rt hw
      have haLow := haR.low
      refine ⟨by rw [rt.gpr, setIfInBounds_ne_tb _ (by omega) (by decide), setIfInBounds_ne_tb _ (by omega) (by decide), hx0],
        by rw [rt.gpr, setIfInBounds_ne_tb _ (by omega) (by decide), setIfInBounds_ne_tb _ (by omega) (by decide), hx1],
        by rw [rt.gpr, setIfInBounds_ne_tb _ (by omega) (by decide)]; simp only [Vector.getElem_setIfInBounds]; rfl,
        by rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl,
        rt.sp.trans hsp,
        fun reg hreg h19 => by rw [rt.gpr, setIfInBounds_ne_tb _ hreg (by change reg ≠ 9; omega), setIfInBounds_ne_tb _ hreg (by change reg ≠ 8; omega), hcal reg hreg h19],
        hstk.carry hw, haR.carry hw, hoW.carry hw,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha.2.2.1,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha.2.2.2,
        fun q hlo hnotS => by rw [rt.frame q hlo, el0ReadByte_seeReset, hmem0 q hlo hnotS]⟩
  | 2, _ => -- str x19, [sp, #48]
    have hmem := hcode 2 (by decide) (by decide)
    have hnext := hcode 3 (by decide) (by decide)
    have hcont := tb_cont (i := 2) (by decide)
    have hnr := (tb_facts (i := 2) (by decide)).nr
    refine step_str64_contract good hdet hmem hnext hcont hpc ⟨1, 6, 31, 19⟩
      (by decide +kernel) (by decide +kernel) ?_
    intro s _ cur ⟨hx0, hx1, hx8, hx9, hsp, hcal, hstk, haR, hoW, ha2, ha3, hmem0⟩
    have hva : storeVAB (⟨1, 6, 31, 19⟩ : StrImmU.Fields).Rn (StrImmU.offset ⟨1, 6, 31, 19⟩) s.regs = sp1 + 48#64 := by
      change s.regs.SP_EL0 + 48#64 = _; rw [hsp]
    have hdata : Sail.BitVec.castWidth (storeData (StrImmU.dsz ⟨1, 6, 31, 19⟩) (⟨1, 6, 31, 19⟩ : StrImmU.Fields).Rt s.regs) = s₀.regs.gpr[19] := by
      change s.regs.gpr[19] = _; exact hcal 19 (by decide) (by decide)
    rw [hva]
    refine ⟨tb_writeGuard8_48 cur hcont hnr hsp hstk,
      fun q hq => hstk.budget.inW q (inFoot_sub (off := 48) (m := 8) (n := 64) (by decide) hq), ?_⟩
    intro t rt hw
    have haLow := haR.low
    refine ⟨rt.gpr ▸ hx0, rt.gpr ▸ hx1, rt.gpr ▸ hx8, rt.gpr ▸ hx9, rt.kept.1.1.trans hsp,
      fun reg hreg h20 => by rw [rt.gpr]; exact hcal reg hreg (by omega),
      by rw [← hdata]; exact word64At_of_writePost rt,
      hstk.carry hw, haR.carry hw, hoW.carry hw,
      word64At_frame_of_writePost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (fun j hj => tb_not_inFoot_sub (off := 48) (n := 8) (m := 64) (by decide) (by
          have := hdisjAS (16 + j) (by omega); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)) ha2,
      word64At_frame_of_writePost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (fun j hj => tb_not_inFoot_sub (off := 48) (n := 8) (m := 64) (by decide) (by
          have := hdisjAS (24 + j) (by omega); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)) ha3,
      fun q hlo hnotS => by
        rw [rt.frame q hlo (tb_not_inFoot_sub (off := 48) (n := 8) (m := 64) (by decide) hnotS),
            el0ReadByte_seeReset, hmem0 q hlo hnotS]⟩
  | 3, _ => -- orr x19, xzr, x0
    have hmem := hcode 3 (by decide) (by decide)
    have hnext := hcode 4 (by decide) (by decide)
    have hcont := tb_cont (i := 3) (by decide)
    have hnr := (tb_facts (i := 3) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hx0, hx1, hx8, hx9, hsp, hcal, hx19m, hstk, haR, hoW, ha2, ha3, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := orr cur.ready (cur.guard hcont hnr) ⟨1, 0, 0, 0, 31, 19⟩
      (by decide) (by decide +kernel) (by decide +kernel)
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q := fun q _ => rt.frame q
    have haLow := haR.low; have hsLow := hstk.budget.low
    refine ⟨19, _, _, t, rt, fun hw => ⟨
      by rw [rt.out.2.1, setIfInBounds_ne_tb _ (by omega) (by decide), hx1],
      by rw [rt.out.2.1, setIfInBounds_ne_tb _ (by omega) (by decide), hx8],
      by rw [rt.out.2.1, setIfInBounds_ne_tb _ (by omega) (by decide), hx9],
      by rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
         change (IsaWitness.Release.Export.KitL1.rd64G 31 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)) |||
                 (IsaWitness.Release.Export.KitL1.rd64G 0 (IsaWitness.Release.Export.KitL1.gprVec (projRegs s)) <<< 0)) = outPtr
         rw [BitVec.shiftLeft_zero]
         simp only [IsaWitness.Release.Export.KitL1.rd64G, ite_eq_left (by decide : (31 : BitVec 5).toNat = 31),
           ite_eq_right (by decide : (0 : BitVec 5).toNat ≠ 31),
           Vector.getElem?_eq_getElem (by decide : (0 : BitVec 5).toNat < 31), Option.getD_some]
         rw [gprVec_projRegs_bv s 0 0 (by decide) rfl, hx0, BitVec.zero_or],
      rt.out.2.2.2.1.trans hsp,
      fun reg hreg h20 => by rw [rt.out.2.1, setIfInBounds_ne_tb _ hreg (by change reg ≠ 19; omega), hcal reg hreg h20],
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hx19m,
      hstk.carry hw, haR.carry hw, hoW.carry hw,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha2,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha3,
      fun q hlo hnotS => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnotS]⟩⟩
  | 4, _ => -- add x0, sp, #0
    have hmem := hcode 4 (by decide) (by decide)
    have hnext := hcode 5 (by decide) (by decide)
    have hcont := tb_cont (i := 4) (by decide)
    have hnr := (tb_facts (i := 4) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hx1, hx8, hx9, hx19, hsp, hcal, hx19m, hstk, haR, hoW, ha2, ha3, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := addGpr cur.ready (cur.guard hcont hnr) ⟨1, 0, 31, 0, 0⟩
      (by decide) (by decide +kernel) (by decide +kernel)
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q := fun q _ => rt.frame q
    have haLow := haR.low; have hsLow := hstk.budget.low
    refine ⟨0, _, _, t, rt, fun hw => ⟨
      by rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
         unfold IsaWitness.Release.Export.KitL1.addSubImmU IsaWitness.Release.Export.KitL1.op64U IsaWitness.Forms.Impl.Forms.AddSubImm.immOf
         simp only [dite_eq_right (by decide : ¬ (31 : BitVec 5).toNat < 31), IsaWitness.Release.Export.KitL1.awc_add64, projRegs]
         change s.regs.SP_EL0 + 0#64 = sp1; rw [hsp, BitVec.add_zero],
      by rw [rt.out.2.1, setIfInBounds_ne_tb _ (by omega) (by decide), hx1],
      by rw [rt.out.2.1, setIfInBounds_ne_tb _ (by omega) (by decide), hx8],
      by rw [rt.out.2.1, setIfInBounds_ne_tb _ (by omega) (by decide), hx9],
      by rw [rt.out.2.1, setIfInBounds_ne_tb _ (by omega) (by decide), hx19],
      rt.out.2.2.2.1.trans hsp,
      fun reg hreg h20 => by rw [rt.out.2.1, setIfInBounds_ne_tb _ hreg (by change reg ≠ 0; omega), hcal reg hreg h20],
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hx19m,
      hstk.carry hw, haR.carry hw, hoW.carry hw,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha2,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha3,
      fun q hlo hnotS => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnotS]⟩⟩
  | 5, _ => -- stp x29, x30, [sp, #32]
    have hmem := hcode 5 (by decide) (by decide)
    have hnext := hcode 6 (by decide) (by decide)
    have hcont := tb_cont (i := 5) (by decide)
    have hnr := (tb_facts (i := 5) (by decide)).nr
    refine step_stp_contract good hdet hmem hnext hcont hpc ⟨1, 4, 30, 31, 29⟩
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) ?_
    intro s _ cur ⟨hx0, hx1, hx8, hx9, hx19, hsp, hcal, hx19m, hstk, haR, hoW, ha2, ha3, hmem0⟩
    have hva : pairVa ⟨1, 4, 30, 31, 29⟩ s = sp1 + BitVec.ofNat 64 (16 * 2) := by
      change s.regs.SP_EL0 + 32#64 = _; rw [hsp]
    have hd0 : storeData 64 (⟨1, 4, 30, 31, 29⟩ : StpOffset.Fields).Rt s.regs = s₀.regs.gpr[29] := by
      change s.regs.gpr[29] = _; exact hcal 29 (by decide) (by decide)
    have hd1 : storeData 64 (⟨1, 4, 30, 31, 29⟩ : StpOffset.Fields).Rt2 s.regs = s₀.regs.gpr[30] := by
      change s.regs.gpr[30] = _; exact hcal 30 (by decide) (by decide)
    rw [hva]
    refine ⟨tb_writeGuard16 (k := 2) (by decide) cur hcont hnr hsp hstk,
      fun q hq => hstk.budget.inW q (inFoot_sub (off := 32) (m := 16) (n := 64) (by decide) hq), ?_⟩
    intro t rt hw
    have haLow := haR.low; have hsLow := hstk.budget.low
    refine ⟨rt.gpr ▸ hx0, rt.gpr ▸ hx1, rt.gpr ▸ hx8, rt.gpr ▸ hx9, rt.gpr ▸ hx19, rt.sp.trans hsp,
      fun reg hreg h20 _ => by rw [rt.gpr]; exact hcal reg hreg h20,
      by rw [← hd0]; exact word64At_of_pairPost_lo rt,
      by rw [← hd1]; simpa only [BitVec.add_assoc, show BitVec.ofNat 64 (16 * 2) + 8#64 = 40#64 by decide] using word64At_of_pairPost_hi rt,
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (tb_disj_slot hsLow (off1 := 48) (off2 := 32) (n2 := 16) (m := 64) (by decide) (by decide) (Or.inr (by decide))) hx19m,
      hstk.carry hw, haR.carry hw, hoW.carry hw,
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (fun j hj => tb_not_inFoot_sub (off := 32) (n := 16) (m := 64) (by decide) (by
          have := hdisjAS (16 + j) (by omega); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)) ha2,
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (fun j hj => tb_not_inFoot_sub (off := 32) (n := 16) (m := 64) (by decide) (by
          have := hdisjAS (24 + j) (by omega); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)) ha3,
      fun q hlo hnotS => by
        rw [rt.frame q hlo (tb_not_inFoot_sub (off := 32) (n := 16) (m := 64) (by decide) hnotS),
            el0ReadByte_seeReset, hmem0 q hlo hnotS]⟩
  | 6, _ => -- add x29, sp, #32
    have hmem := hcode 6 (by decide) (by decide)
    have hnext := hcode 7 (by decide) (by decide)
    have hcont := tb_cont (i := 6) (by decide)
    have hnr := (tb_facts (i := 6) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hx0, hx1, hx8, hx9, hx19, hsp, hcal, hfp, hlr, hx19m, hstk, haR, hoW, ha2, ha3, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := addGpr cur.ready (cur.guard hcont hnr) ⟨1, 29, 31, 32, 0⟩
      (by decide) (by decide +kernel) (by decide +kernel)
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q := fun q _ => rt.frame q
    have haLow := haR.low; have hsLow := hstk.budget.low
    refine ⟨29, _, _, t, rt, fun hw => ⟨
      by rw [rt.out.2.1, setIfInBounds_ne_tb _ (by omega) (by decide), hx0],
      by rw [rt.out.2.1, setIfInBounds_ne_tb _ (by omega) (by decide), hx1],
      by rw [rt.out.2.1, setIfInBounds_ne_tb _ (by omega) (by decide), hx8],
      by rw [rt.out.2.1, setIfInBounds_ne_tb _ (by omega) (by decide), hx9],
      by rw [rt.out.2.1, setIfInBounds_ne_tb _ (by omega) (by decide), hx19],
      rt.out.2.2.2.1.trans hsp,
      fun reg hreg h20 h29 => by rw [rt.out.2.1, setIfInBounds_ne_tb _ hreg (by change reg ≠ 29; omega), hcal reg hreg h20 h29],
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hfp,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hlr,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hx19m,
      hstk.carry hw, haR.carry hw, hoW.carry hw,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha2,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ha3,
      fun q hlo hnotS => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnotS]⟩⟩
  | 7, _ => -- stp x8, x9, [sp, #0]
    have hmem := hcode 7 (by decide) (by decide)
    have hnext := hcode 8 (by decide) (by decide)
    have hcont := tb_cont (i := 7) (by decide)
    have hnr := (tb_facts (i := 7) (by decide)).nr
    refine step_stp_contract good hdet hmem hnext hcont hpc ⟨1, 0, 9, 31, 8⟩
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) ?_
    intro s _ cur ⟨hx0, hx1, hx8, hx9, hx19, hsp, hcal, hfp, hlr, hx19m, hstk, haR, hoW, ha2, ha3, hmem0⟩
    have hva : pairVa ⟨1, 0, 9, 31, 8⟩ s = sp1 + BitVec.ofNat 64 (16 * 0) := by
      change s.regs.SP_EL0 + 0#64 = _; rw [hsp]
    have hd0 : storeData 64 (⟨1, 0, 9, 31, 8⟩ : StpOffset.Fields).Rt s.regs = a.d0 := by
      change s.regs.gpr[8] = _; exact hx8
    have hd1 : storeData 64 (⟨1, 0, 9, 31, 8⟩ : StpOffset.Fields).Rt2 s.regs = a.d1 := by
      change s.regs.gpr[9] = _; exact hx9
    rw [hva]
    refine ⟨tb_writeGuard16 (k := 0) (by decide) cur hcont hnr hsp hstk,
      fun q hq => hstk.budget.inW q (inFoot_sub (off := 0) (m := 16) (n := 64) (by decide) hq), ?_⟩
    intro t rt hw
    have haLow := haR.low; have hsLow := hstk.budget.low
    refine ⟨rt.gpr ▸ hx0, rt.gpr ▸ hx1, rt.gpr ▸ hx19, rt.sp.trans hsp,
      fun reg hreg h20 h29 => by rw [rt.gpr]; exact hcal reg hreg h20 h29,
      by rw [← hd0]; simpa [BitVec.add_zero] using word64At_of_pairPost_lo rt,
      by rw [← hd1]; simpa [BitVec.add_zero] using word64At_of_pairPost_hi rt,
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (tb_disj_slot hsLow (off1 := 32) (off2 := 0) (n2 := 16) (m := 64) (by decide) (by decide) (Or.inr (by decide))) hfp,
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (tb_disj_slot hsLow (off1 := 40) (off2 := 0) (n2 := 16) (m := 64) (by decide) (by decide) (Or.inr (by decide))) hlr,
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (tb_disj_slot hsLow (off1 := 48) (off2 := 0) (n2 := 16) (m := 64) (by decide) (by decide) (Or.inr (by decide))) hx19m,
      hstk.carry hw, haR.carry hw, hoW.carry hw,
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (fun j hj => tb_not_inFoot_sub (off := 0) (n := 16) (m := 64) (by decide) (by
          have := hdisjAS (16 + j) (by omega); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)) ha2,
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (fun j hj => tb_not_inFoot_sub (off := 0) (n := 16) (m := 64) (by decide) (by
          have := hdisjAS (24 + j) (by omega); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)) ha3,
      fun q hlo hnotS => by
        rw [rt.frame q hlo (tb_not_inFoot_sub (off := 0) (n := 16) (m := 64) (by decide) hnotS),
            el0ReadByte_seeReset, hmem0 q hlo hnotS]⟩
  | 8, _ => -- ldp x8, x10, [x1, #16]
    have hmem := hcode 8 (by decide) (by decide)
    have hnext := hcode 9 (by decide) (by decide)
    have hcont := tb_cont (i := 8) (by decide)
    have hnr := (tb_facts (i := 8) (by decide)).nr
    refine step_ldp_contract good hdet hmem hnext hcont hpc ⟨1, 2, 10, 1, 8⟩ ?_
    intro s _ cur ⟨hx0, hx1, hx19, hsp, hcal, hd0, hd1, hfp, hlr, hx19m, hstk, haR, hoW, ha2, ha3, hmem0⟩
    refine ⟨a.d2, a.d3, ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel,
      by decide, by decide, hnr, formAvoidsOkPL_append_left hcont.av, cur.bt,
      by intro h; simp at h, ?_⟩, ?_⟩
    · have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal (⟨1, 2, 10, 1, 8⟩ : LdpOffset.Fields).Rn s.regs +
          LdpOffset.offset ⟨1, 2, 10, 1, 8⟩ = aPtr + 16#64 := by
        change s.regs.gpr[1] + 16#64 = _; rw [hx1]
      rw [hbase]
      exact ldpView_of_word64At cur.sep ha2
        (by simpa [BitVec.add_assoc, BitVec.ofNat_add] using ha3)
        (fun j hj => by
          have := haR.normal (16 + j) (by omega)
          simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)
        (by have := haR.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    · intro t rt hw
      have hsLow := hstk.budget.low
      refine ⟨by rw [rt.gpr, setIfInBounds_ne_tb _ (by omega) (by decide), setIfInBounds_ne_tb _ (by omega) (by decide), hx0],
        by rw [rt.gpr, setIfInBounds_ne_tb _ (by omega) (by decide)]; simp only [Vector.getElem_setIfInBounds]; rfl,
        by rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl,
        by rw [rt.gpr, setIfInBounds_ne_tb _ (by omega) (by decide), setIfInBounds_ne_tb _ (by omega) (by decide), hx19],
        rt.sp.trans hsp,
        fun reg hreg h20 h29 => by
          rw [rt.gpr, setIfInBounds_ne_tb _ hreg (by change reg ≠ 10; omega),
              setIfInBounds_ne_tb _ hreg (by change reg ≠ 8; omega), hcal reg hreg h20 h29],
        word64At_frame_of_noWrite rt.frame (by omega) hd0,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hd1,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hfp,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hlr,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hx19m,
        hstk.carry hw, hoW.carry hw,
        fun q hlo hnotS => by rw [rt.frame q hlo, el0ReadByte_seeReset, hmem0 q hlo hnotS]⟩
  | 9, _ => -- stp x8, x10, [sp, #16]
    have hmem := hcode 9 (by decide) (by decide)
    have hnext := hbl.mem
    have hcont := tb_cont (i := 9) (by decide)
    have hnr := (tb_facts (i := 9) (by decide)).nr
    refine step_stp_contract good hdet hmem hnext hcont hpc ⟨1, 2, 10, 31, 8⟩
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) ?_
    intro s _ cur ⟨hx0, hx8, hx10, hx19, hsp, hcal, hd0, hd1, hfp, hlr, hx19m, hstk, hoW, hmem0⟩
    have hva : pairVa ⟨1, 2, 10, 31, 8⟩ s = sp1 + BitVec.ofNat 64 (16 * 1) := by
      change s.regs.SP_EL0 + 16#64 = _; rw [hsp]
    have hd2 : storeData 64 (⟨1, 2, 10, 31, 8⟩ : StpOffset.Fields).Rt s.regs = a.d2 := by
      change s.regs.gpr[8] = _; exact hx8
    have hd3 : storeData 64 (⟨1, 2, 10, 31, 8⟩ : StpOffset.Fields).Rt2 s.regs = a.d3 := by
      change s.regs.gpr[10] = _; exact hx10
    rw [hva]
    refine ⟨tb_writeGuard16 (k := 1) (by decide) cur hcont hnr hsp hstk,
      fun q hq => hstk.budget.inW q (inFoot_sub (off := 16) (m := 16) (n := 64) (by decide) hq), ?_⟩
    intro t rt hw
    have hsLow := hstk.budget.low
    refine ⟨rt.gpr ▸ hx0, rt.gpr ▸ hx19, rt.sp.trans hsp,
      fun reg hreg h20 h29 => by rw [rt.gpr]; exact hcal reg hreg h20 h29,
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (tb_disj_slot hsLow (off1 := 32) (off2 := 16) (n2 := 16) (m := 64) (by decide) (by decide) (Or.inr (by decide))) hfp,
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (tb_disj_slot hsLow (off1 := 40) (off2 := 16) (n2 := 16) (m := 64) (by decide) (by decide) (Or.inr (by decide))) hlr,
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (tb_disj_slot hsLow (off1 := 48) (off2 := 16) (n2 := 16) (m := 64) (by decide) (by decide) (Or.inr (by decide))) hx19m,
      hstk.carry hw, hoW.carry hw,
      ⟨word64At_frame_of_pairPost rt (by omega)
        (by simpa [BitVec.add_zero] using tb_disj_slot hsLow (off1 := 0) (off2 := 16) (n2 := 16) (m := 64) (by decide) (by decide) (Or.inl (by decide))) hd0,
       word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (tb_disj_slot hsLow (off1 := 8) (off2 := 16) (n2 := 16) (m := 64) (by decide) (by decide) (Or.inl (by decide))) hd1,
       by rw [← hd2]; exact word64At_of_pairPost_lo rt,
       by rw [← hd3]; simpa only [BitVec.add_assoc, show BitVec.ofNat 64 (16 * 1) + 8#64 = 24#64 by decide] using word64At_of_pairPost_hi rt⟩,
      fun q hlo hnotS => by
        rw [rt.frame q hlo (tb_not_inFoot_sub (off := 16) (n := 16) (m := 64) (by decide) hnotS),
            el0ReadByte_seeReset, hmem0 q hlo hnotS]⟩
  | 10, _ => -- bl ct_fe_norm
    rw [← hpc]
    refine CalleeFrame.compose_bl_call good hdet hbl ?_ (hpc ▸ hnorm) (fun t ht => ht)
    intro s u hpcS ⟨hx0, hx19, hsp, hcal, hfp, hlr, hx19m, hstk, hoW, hfe, hmem0⟩ ru hw _
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? u q = el0ReadByte? (seeReset s) q := fun q _ => ru.frame q
    have hsLow := hstk.budget.low
    refine ⟨
      by rw [ru.gpr, Vector.getElem_set]; exact hx0,
      by rw [ru.gpr, Vector.getElem_set]; exact hx19,
      by rw [ru.gpr, Vector.getElem_set_self, hpcS],
      ru.sp.trans hsp,
      fun reg hreg h20 h29 => by rw [ru.gpr, Vector.getElem_set, ite_eq_right (by omega)]; exact hcal reg hreg h20 h29,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hfp,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hlr,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hx19m,
      hstk.carry hw, hoW.carry hw,
      ⟨word64At_frame_of_noWrite hframe (by omega) hfe.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hfe.2.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hfe.2.2.1,
       word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hfe.2.2.2⟩,
      fun q hlo hnotS => by rw [ru.frame q, el0ReadByte_seeReset, hmem0 q hlo hnotS]⟩
  | 11, _ => -- ldp x9, x8, [sp, #16]
    have hmem := hcode 11 (by decide) (by decide)
    have hnext := hcode 12 (by decide) (by decide)
    have hcont := tb_cont (i := 11) (by decide)
    have hnr := (tb_facts (i := 11) (by decide)).nr
    refine step_ldp_contract good hdet hmem hnext hcont hpc ⟨1, 2, 8, 31, 9⟩ ?_
    intro s _ cur ⟨hx19, hsp, hcal, hfp, hlr, hx19m, hstk, hoW, hfe, hmem0⟩
    refine ⟨(feNorm a).d2, (feNorm a).d3, ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel,
      by decide, by decide, hnr, formAvoidsOkPL_append_left hcont.av, cur.bt,
      fun _ => by rw [hsp]; exact by simpa using hstk.budget.alignBits 0 (by decide), ?_⟩, ?_⟩
    · have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal (⟨1, 2, 8, 31, 9⟩ : LdpOffset.Fields).Rn s.regs +
          LdpOffset.offset ⟨1, 2, 8, 31, 9⟩ = sp1 + 16#64 := by
        change s.regs.SP_EL0 + 16#64 = _; rw [hsp]
      rw [hbase]
      exact ldpView_of_word64At cur.sep hfe.2.2.1
        (by simpa [BitVec.add_assoc, BitVec.ofNat_add] using hfe.2.2.2)
        (fun j hj => by
          have := hstk.budget.normal (16 + j) (by omega)
          simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)
        (by have := hstk.budget.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    · intro t rt hw
      have hsLow := hstk.budget.low
      refine ⟨by rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl,
        by rw [rt.gpr, setIfInBounds_ne_tb _ (by omega) (by decide)]; simp only [Vector.getElem_setIfInBounds]; rfl,
        by rw [rt.gpr, setIfInBounds_ne_tb _ (by omega) (by decide), setIfInBounds_ne_tb _ (by omega) (by decide), hx19],
        rt.sp.trans hsp,
        fun reg hreg h20 h29 => by
          rw [rt.gpr, setIfInBounds_ne_tb _ hreg (by change reg ≠ 8; omega),
              setIfInBounds_ne_tb _ hreg (by change reg ≠ 9; omega), hcal reg hreg h20 h29],
        word64At_frame_of_noWrite rt.frame (by omega) hfe.1,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hfe.2.1,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hfp,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hlr,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hx19m,
        hstk.carry hw, hoW.carry hw,
        fun q hlo hnotS => by rw [rt.frame q hlo, el0ReadByte_seeReset, hmem0 q hlo hnotS]⟩
  | 12, _ => -- ldp x11, x10, [sp, #0]
    have hmem := hcode 12 (by decide) (by decide)
    have hnext := hcode 13 (by decide) (by decide)
    have hcont := tb_cont (i := 12) (by decide)
    have hnr := (tb_facts (i := 12) (by decide)).nr
    refine step_ldp_contract good hdet hmem hnext hcont hpc ⟨1, 0, 10, 31, 11⟩ ?_
    intro s _ cur ⟨hx8, hx9, hx19, hsp, hcal, hd0, hd1, hfp, hlr, hx19m, hstk, hoW, hmem0⟩
    refine ⟨(feNorm a).d0, (feNorm a).d1, ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel,
      by decide, by decide, hnr, formAvoidsOkPL_append_left hcont.av, cur.bt,
      fun _ => by rw [hsp]; exact by simpa using hstk.budget.alignBits 0 (by decide), ?_⟩, ?_⟩
    · have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal (⟨1, 0, 10, 31, 11⟩ : LdpOffset.Fields).Rn s.regs +
          LdpOffset.offset ⟨1, 0, 10, 31, 11⟩ = sp1 := by
        change s.regs.SP_EL0 + 0#64 = _; rw [hsp, BitVec.add_zero]
      rw [hbase]
      exact ldpView_of_word64At cur.sep hd0 hd1
        (fun j hj => hstk.budget.normal j (by omega)) (by have := hstk.budget.low; omega)
    · intro t rt hw
      have hsLow := hstk.budget.low
      refine ⟨by rw [rt.gpr, setIfInBounds_ne_tb _ (by omega) (by decide), setIfInBounds_ne_tb _ (by omega) (by decide), hx8],
        by rw [rt.gpr, setIfInBounds_ne_tb _ (by omega) (by decide), setIfInBounds_ne_tb _ (by omega) (by decide), hx9],
        by rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl,
        by rw [rt.gpr, setIfInBounds_ne_tb _ (by omega) (by decide)]; simp only [Vector.getElem_setIfInBounds]; rfl,
        by rw [rt.gpr, setIfInBounds_ne_tb _ (by omega) (by decide), setIfInBounds_ne_tb _ (by omega) (by decide), hx19],
        rt.sp.trans hsp,
        fun reg hreg h20 h29 => by
          rw [rt.gpr, setIfInBounds_ne_tb _ hreg (by change reg ≠ 10; omega),
              setIfInBounds_ne_tb _ hreg (by change reg ≠ 11; omega), hcal reg hreg h20 h29],
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hfp,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hlr,
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hx19m,
        hstk.carry hw, hoW.carry hw,
        fun q hlo hnotS => by rw [rt.frame q hlo, el0ReadByte_seeReset, hmem0 q hlo hnotS]⟩
  | 13, _ => -- ldp x29, x30, [sp, #32]
    have hmem := hcode 13 (by decide) (by decide)
    have hnext := hcode 14 (by decide) (by decide)
    have hcont := tb_cont (i := 13) (by decide)
    have hnr := (tb_facts (i := 13) (by decide)).nr
    refine step_ldp_contract good hdet hmem hnext hcont hpc ⟨1, 4, 30, 31, 29⟩ ?_
    intro s _ cur ⟨hx8, hx9, hx10, hx11, hx19, hsp, hcal, hfp, hlr, hx19m, hstk, hoW, hmem0⟩
    refine ⟨s₀.regs.gpr[29], s₀.regs.gpr[30], ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel,
      by decide, by decide, hnr, formAvoidsOkPL_append_left hcont.av, cur.bt,
      fun _ => by rw [hsp]; exact by simpa using hstk.budget.alignBits 0 (by decide), ?_⟩, ?_⟩
    · have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal (⟨1, 4, 30, 31, 29⟩ : LdpOffset.Fields).Rn s.regs +
          LdpOffset.offset ⟨1, 4, 30, 31, 29⟩ = sp1 + 32#64 := by
        change s.regs.SP_EL0 + 32#64 = _; rw [hsp]
      rw [hbase]
      exact ldpView_of_word64At cur.sep hfp
        (by simpa [BitVec.add_assoc, BitVec.ofNat_add] using hlr)
        (fun j hj => by
          have := hstk.budget.normal (32 + j) (by omega)
          simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)
        (by have := hstk.budget.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    · intro t rt hw
      have hsLow := hstk.budget.low
      refine ⟨by rw [rt.gpr, setIfInBounds_ne_tb _ (by omega) (by decide), setIfInBounds_ne_tb _ (by omega) (by decide), hx8],
        by rw [rt.gpr, setIfInBounds_ne_tb _ (by omega) (by decide), setIfInBounds_ne_tb _ (by omega) (by decide), hx9],
        by rw [rt.gpr, setIfInBounds_ne_tb _ (by omega) (by decide), setIfInBounds_ne_tb _ (by omega) (by decide), hx10],
        by rw [rt.gpr, setIfInBounds_ne_tb _ (by omega) (by decide), setIfInBounds_ne_tb _ (by omega) (by decide), hx11],
        by rw [rt.gpr, setIfInBounds_ne_tb _ (by omega) (by decide), setIfInBounds_ne_tb _ (by omega) (by decide), hx19],
        rt.sp.trans hsp,
        fun reg hreg h20 => by
          by_cases h30 : reg = 30
          · subst h30; rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl
          · by_cases h29 : reg = 29
            · subst h29; rw [rt.gpr, setIfInBounds_ne_tb _ (by omega) (by decide)]; simp only [Vector.getElem_setIfInBounds]; rfl
            · rw [rt.gpr, setIfInBounds_ne_tb _ hreg (by change reg ≠ 30; omega),
                  setIfInBounds_ne_tb _ hreg (by change reg ≠ 29; omega)]
              exact hcal reg hreg h20 (by omega),
        word64At_frame_of_noWrite rt.frame (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hx19m,
        hstk.carry hw, hoW.carry hw,
        fun q hlo hnotS => by rw [rt.frame q hlo, el0ReadByte_seeReset, hmem0 q hlo hnotS]⟩
  | 14, _ => -- rev x8, x8
    have hmem := hcode 14 (by decide) (by decide)
    have hnext := hcode 15 (by decide) (by decide)
    have hcont := tb_cont (i := 14) (by decide)
    have hnr := (tb_facts (i := 14) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hx8, hx9, hx10, hx11, hx19, hsp, hcal, hx19m, hstk, hoW, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := rev cur.ready (cur.guard hcont hnr) ⟨1, 1, 8, 8⟩
      (by decide +kernel) (by decide +kernel) .X64 rfl
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q := fun q _ => rt.frame q
    have hsLow := hstk.budget.low
    refine ⟨8, _, _, t, rt, fun hw => ⟨
      by rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
         exact rev_step_eval_reg s 8 8 rfl (by decide) _ hx8,
      by rw [rt.out.2.1, setIfInBounds_ne_tb _ (by omega) (by decide), hx9],
      by rw [rt.out.2.1, setIfInBounds_ne_tb _ (by omega) (by decide), hx10],
      by rw [rt.out.2.1, setIfInBounds_ne_tb _ (by omega) (by decide), hx11],
      by rw [rt.out.2.1, setIfInBounds_ne_tb _ (by omega) (by decide), hx19],
      rt.out.2.2.2.1.trans hsp,
      fun reg hreg h20 => by rw [rt.out.2.1, setIfInBounds_ne_tb _ hreg (by change reg ≠ 8; omega), hcal reg hreg h20],
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hx19m,
      hstk.carry hw, hoW.carry hw,
      fun q hlo hnotS => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnotS]⟩⟩
  | 15, _ => -- rev x9, x9
    have hmem := hcode 15 (by decide) (by decide)
    have hnext := hcode 16 (by decide) (by decide)
    have hcont := tb_cont (i := 15) (by decide)
    have hnr := (tb_facts (i := 15) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hx8, hx9, hx10, hx11, hx19, hsp, hcal, hx19m, hstk, hoW, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := rev cur.ready (cur.guard hcont hnr) ⟨1, 1, 9, 9⟩
      (by decide +kernel) (by decide +kernel) .X64 rfl
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q := fun q _ => rt.frame q
    have hsLow := hstk.budget.low
    refine ⟨9, _, _, t, rt, fun hw => ⟨
      by rw [rt.out.2.1, setIfInBounds_ne_tb _ (by omega) (by decide), hx8],
      by rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
         exact rev_step_eval_reg s 9 9 rfl (by decide) _ hx9,
      by rw [rt.out.2.1, setIfInBounds_ne_tb _ (by omega) (by decide), hx10],
      by rw [rt.out.2.1, setIfInBounds_ne_tb _ (by omega) (by decide), hx11],
      by rw [rt.out.2.1, setIfInBounds_ne_tb _ (by omega) (by decide), hx19],
      rt.out.2.2.2.1.trans hsp,
      fun reg hreg h20 => by rw [rt.out.2.1, setIfInBounds_ne_tb _ hreg (by change reg ≠ 9; omega), hcal reg hreg h20],
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hx19m,
      hstk.carry hw, hoW.carry hw,
      fun q hlo hnotS => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnotS]⟩⟩
  | 16, _ => -- stp x8, x9, [x19, #0]
    have hmem := hcode 16 (by decide) (by decide)
    have hnext := hcode 17 (by decide) (by decide)
    have hcont := tb_cont (i := 16) (by decide)
    have hnr := (tb_facts (i := 16) (by decide)).nr
    refine step_stp_half_contract good hdet hmem hnext hcont hpc ⟨1, 0, 9, 19, 8⟩
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) ?_
    intro s _ cur ⟨hx8, hx9, hx10, hx11, hx19, hsp, hcal, hx19m, hstk, hoW, hmem0⟩
    have hva : pairVa ⟨1, 0, 9, 19, 8⟩ s = outPtr + BitVec.ofNat 64 (16 * 0) := by
      change s.regs.gpr[19] + 0#64 = _; rw [hx19]
    have hd0 : storeData 64 (⟨1, 0, 9, 19, 8⟩ : StpOffset.Fields).Rt s.regs = rev64 (feNorm a).d3 := by
      change s.regs.gpr[8] = _; exact hx8
    have hd1 : storeData 64 (⟨1, 0, 9, 19, 8⟩ : StpOffset.Fields).Rt2 s.regs = rev64 (feNorm a).d2 := by
      change s.regs.gpr[9] = _; exact hx9
    rw [hva]
    refine ⟨tb_writeHalfGuardOut16 (k := 0) (by decide) cur hcont hnr hoW,
      fun q hq => hoW.w.inW q (inFoot_sub (off := 0) (m := 16) (n := 32) (by decide) hq), ?_⟩
    intro t rt hw
    have hsLow := hstk.budget.low
    refine ⟨rt.gpr ▸ hx10, rt.gpr ▸ hx11, rt.gpr ▸ hx19, rt.sp.trans hsp,
      fun reg hreg h20 => by rw [rt.gpr]; exact hcal reg hreg h20,
      by rw [← hd0]; simpa [BitVec.add_zero] using word64At_of_pairPost_lo rt,
      by rw [← hd1]; simpa [BitVec.add_zero] using word64At_of_pairPost_hi rt,
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (fun j hj => tb_not_inFoot_sub (off := 0) (n := 16) (m := 32) (by decide) (by
          have := hdisjSO (48 + j) (by omega); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)) hx19m,
      hstk.carry hw, hoW.carry hw,
      fun q hlo hnotO hnotS => by
        rw [rt.frame q hlo (tb_not_inFoot_sub (off := 0) (n := 16) (m := 32) (by decide) hnotO),
            el0ReadByte_seeReset, hmem0 q hlo hnotS]⟩
  | 17, _ => -- rev x8, x10
    have hmem := hcode 17 (by decide) (by decide)
    have hnext := hcode 18 (by decide) (by decide)
    have hcont := tb_cont (i := 17) (by decide)
    have hnr := (tb_facts (i := 17) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hx10, hx11, hx19, hsp, hcal, ho0, ho1, hx19m, hstk, hoW, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := rev cur.ready (cur.guard hcont hnr) ⟨1, 1, 10, 8⟩
      (by decide +kernel) (by decide +kernel) .X64 rfl
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q := fun q _ => rt.frame q
    have hoLow := hoW.w.low; have hsLow := hstk.budget.low
    refine ⟨8, _, _, t, rt, fun hw => ⟨
      by rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
         exact rev_step_eval_reg s 10 10 rfl (by decide) _ hx10,
      by rw [rt.out.2.1, setIfInBounds_ne_tb _ (by omega) (by decide), hx11],
      by rw [rt.out.2.1, setIfInBounds_ne_tb _ (by omega) (by decide), hx19],
      rt.out.2.2.2.1.trans hsp,
      fun reg hreg h20 => by rw [rt.out.2.1, setIfInBounds_ne_tb _ hreg (by change reg ≠ 8; omega), hcal reg hreg h20],
      word64At_frame_of_noWrite hframe (by omega) ho0,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ho1,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hx19m,
      hstk.carry hw, hoW.carry hw,
      fun q hlo hnotO hnotS => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnotO hnotS]⟩⟩
  | 18, _ => -- rev x9, x11
    have hmem := hcode 18 (by decide) (by decide)
    have hnext := hcode 19 (by decide) (by decide)
    have hcont := tb_cont (i := 18) (by decide)
    have hnr := (tb_facts (i := 18) (by decide)).nr
    refine step_reg_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hx8, hx11, hx19, hsp, hcal, ho0, ho1, hx19m, hstk, hoW, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := rev cur.ready (cur.guard hcont hnr) ⟨1, 1, 11, 9⟩
      (by decide +kernel) (by decide +kernel) .X64 rfl
    have hframe : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q := fun q _ => rt.frame q
    have hoLow := hoW.w.low; have hsLow := hstk.budget.low
    refine ⟨9, _, _, t, rt, fun hw => ⟨
      by rw [rt.out.2.1, setIfInBounds_ne_tb _ (by omega) (by decide), hx8],
      by rw [rt.out.2.1, Vector.getElem_setIfInBounds, ite_eq_left (by decide)]
         exact rev_step_eval_reg s 11 11 rfl (by decide) _ hx11,
      by rw [rt.out.2.1, setIfInBounds_ne_tb _ (by omega) (by decide), hx19],
      rt.out.2.2.2.1.trans hsp,
      fun reg hreg h20 => by rw [rt.out.2.1, setIfInBounds_ne_tb _ hreg (by change reg ≠ 9; omega), hcal reg hreg h20],
      word64At_frame_of_noWrite hframe (by omega) ho0,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) ho1,
      word64At_frame_of_noWrite hframe (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) hx19m,
      hstk.carry hw, hoW.carry hw,
      fun q hlo hnotO hnotS => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnotO hnotS]⟩⟩
  | 19, _ => -- stp x8, x9, [x19, #16]
    have hmem := hcode 19 (by decide) (by decide)
    have hnext := hcode 20 (by decide) (by decide)
    have hcont := tb_cont (i := 19) (by decide)
    have hnr := (tb_facts (i := 19) (by decide)).nr
    refine step_stp_half_contract good hdet hmem hnext hcont hpc ⟨1, 2, 9, 19, 8⟩
      (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) ?_
    intro s _ cur ⟨hx8, hx9, hx19, hsp, hcal, ho0, ho1, hx19m, hstk, hoW, hmem0⟩
    have hva : pairVa ⟨1, 2, 9, 19, 8⟩ s = outPtr + BitVec.ofNat 64 (16 * 1) := by
      change s.regs.gpr[19] + 16#64 = _; rw [hx19]
    have hd0 : storeData 64 (⟨1, 2, 9, 19, 8⟩ : StpOffset.Fields).Rt s.regs = rev64 (feNorm a).d1 := by
      change s.regs.gpr[8] = _; exact hx8
    have hd1 : storeData 64 (⟨1, 2, 9, 19, 8⟩ : StpOffset.Fields).Rt2 s.regs = rev64 (feNorm a).d0 := by
      change s.regs.gpr[9] = _; exact hx9
    rw [hva]
    refine ⟨tb_writeHalfGuardOut16 (k := 1) (by decide) cur hcont hnr hoW,
      fun q hq => hoW.w.inW q (inFoot_sub (off := 16) (m := 16) (n := 32) (by decide) hq), ?_⟩
    intro t rt hw
    have hoLow := hoW.w.low; have hsLow := hstk.budget.low
    have hw0 : Word64At t outPtr (rev64 (feNorm a).d3) :=
      word64At_frame_of_pairPost rt (by omega)
        (by simpa [BitVec.add_zero] using tb_disj_slot hoLow (off1 := 0) (off2 := 16) (n2 := 16) (m := 32) (by decide) (by decide) (Or.inl (by decide))) ho0
    have hw1 : Word64At t (outPtr + 8#64) (rev64 (feNorm a).d2) :=
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (tb_disj_slot hoLow (off1 := 8) (off2 := 16) (n2 := 16) (m := 32) (by decide) (by decide) (Or.inl (by decide))) ho1
    have hw2 : Word64At t (outPtr + 16#64) (rev64 (feNorm a).d1) := by
      rw [← hd0]; exact word64At_of_pairPost_lo rt
    have hw3 : Word64At t (outPtr + 24#64) (rev64 (feNorm a).d0) := by
      rw [← hd1]; simpa only [BitVec.add_assoc, show BitVec.ofNat 64 (16 * 1) + 8#64 = 24#64 by decide] using word64At_of_pairPost_hi rt
    refine ⟨rt.sp.trans hsp,
      fun reg hreg h20 => by rw [rt.gpr]; exact hcal reg hreg h20,
      bytes32MemAt_of_rev64_words hw0 hw1 hw2 hw3,
      word64At_frame_of_pairPost rt (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        (fun j hj => tb_not_inFoot_sub (off := 16) (n := 16) (m := 32) (by decide) (by
          have := hdisjSO (48 + j) (by omega); simpa [BitVec.add_assoc, BitVec.ofNat_add] using this)) hx19m,
      hstk.carry hw, hoW.carry hw,
      fun q hlo hnotO hnotS => by
        rw [rt.frame q hlo (tb_not_inFoot_sub (off := 16) (n := 16) (m := 32) (by decide) hnotO),
            el0ReadByte_seeReset, hmem0 q hlo hnotO hnotS]⟩
  | 20, _ => -- ldr x19, [sp, #48]
    have hmem := hcode 20 (by decide) (by decide)
    have hnext := hcode 21 (by decide) (by decide)
    have hcont := tb_cont (i := 20) (by decide)
    have hnr := (tb_facts (i := 20) (by decide)).nr
    refine step_ldr64_contract good hdet hmem hnext hcont hpc ⟨1, 6, 31, 19⟩
      (by decide +kernel) (by decide +kernel) (by decide) ?_
    intro s _ cur ⟨hsp, hcal, hbytes, hx19m, hstk, hoW, hmem0⟩
    have hbase : IsaWitness.Release.Export.KitLdpPost.baseVal 31#5 s.regs + LdrImmU.offset ⟨1, 6, 31, 19⟩ = sp1 + 48#64 := by
      change s.regs.SP_EL0 + 48#64 = _; rw [hsp]
    have hlv : LoadView s (words 20) LdrImmU.form.seeIndex 64 31#5 (LdrImmU.offset ⟨1, 6, 31, 19⟩) s₀.regs.gpr[19] := by
      refine ⟨hnr, formAvoidsOkPL_append_left hcont.av, ?_, cur.sep,
        fun _ => by rw [hsp]; exact by simpa using hstk.budget.alignBits 0 (by decide), Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_, ?_, ?_, ?_⟩
      · rintro u ⟨f, draw, reach⟩
        obtain ⟨_, _, _, B⟩ := cur.ready.start
        exact site_bti IsaWitness.Export.S4.s4_fetchInstr LdrImmU.form.seeIndex B.H reach cur.bt
      · intro j hj; rw [hbase, el0ReadByte_seeReset]; exact hx19m j hj
      · intro j hj; rw [hbase]; change j < 8 at hj
        have h1 := hstk.budget.normal (48 + j) (by omega)
        simpa only [BitVec.add_assoc, BitVec.ofNat_add] using h1
      · rw [hbase]; change (sp1 + 48#64).toNat + 8 ≤ 2 ^ 55
        have hlow := hstk.budget.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · rw [hbase]; exact hstk.budget.align8_at 6
    refine ⟨s₀.regs.gpr[19], hlv, ?_⟩
    intro t rt hw
    have hoLow := hoW.w.low
    refine ⟨rt.kept.1.1.trans hsp,
      fun reg hreg h19 => by
        by_cases h19eq : reg = 19
        · subst h19eq; rw [rt.gpr]; simp only [Vector.getElem_setIfInBounds]; rfl
        · rw [rt.gpr, setIfInBounds_ne_tb _ hreg (by change reg ≠ 19; omega)]; exact hcal reg hreg (by omega),
      hbytes.mono (fun j hj => by
        have hlt : (outPtr + BitVec.ofNat 64 j).toNat < 2 ^ 55 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hb55 : (outPtr + BitVec.ofNat 64 j).getLsbD 55 = false := by
          rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat]
          have hdiv : (outPtr + BitVec.ofNat 64 j).toNat / 2 ^ 55 = 0 := Nat.div_eq_of_lt hlt
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
        rw [rt.frame _ hb55, el0ReadByte_seeReset]),
      hstk.carry hw, hoW.carry hw,
      fun q hlo hnotO hnotS => by rw [rt.frame q hlo, el0ReadByte_seeReset, hmem0 q hlo hnotO hnotS]⟩
  | 21, _ => -- add sp, sp, #64
    have hmem := hcode 21 (by decide) (by decide)
    have hnext := hcode 22 (by decide) (by decide)
    have hcont := tb_cont (i := 21) (by decide)
    have hnr := (tb_facts (i := 21) (by decide)).nr
    refine step_sp_contract good hdet hmem hnext hcont hpc ?_
    intro s _ cur ⟨hsp, hcal, hbytes, hstk, hoW, hmem0⟩
    obtain ⟨t, _, _, rt⟩ := addSp cur.ready (cur.guard hcont hnr) ⟨1, 31, 31, 64, 0⟩
      (by decide) (by decide +kernel) (by decide +kernel)
    have hsp' : t.regs.SP_EL0 = sp1 + 64#64 := by
      rw [rt.sp]
      unfold IsaWitness.Release.Export.KitL1.addSubImmU IsaWitness.Release.Export.KitL1.op64U IsaWitness.Forms.Impl.Forms.AddSubImm.immOf
      simp only [dite_eq_right (by decide : ¬ (31 : BitVec 5).toNat < 31), IsaWitness.Release.Export.KitL1.awc_add64, projRegs]
      change s.regs.SP_EL0 + 64#64 = sp1 + 64#64; rw [hsp]
    refine ⟨_, t, rt, fun hw => ⟨hsp',
      fun reg hreg h19 => by rw [rt.gpr, hcal reg hreg h19],
      hbytes.mono (fun j hj => by rw [rt.frame _, el0ReadByte_seeReset]),
      hstk.carry hw, hoW.carry hw,
      fun q hlo hnotO hnotS => by rw [rt.frame q, el0ReadByte_seeReset, hmem0 q hlo hnotO hnotS]⟩⟩
  | _ + 22, h => omega

end CertiFFI.Programs.Signer.Function.CTKernel.FE
end
