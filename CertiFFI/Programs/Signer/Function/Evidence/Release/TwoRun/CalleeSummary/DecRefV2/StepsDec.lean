/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.StepKit
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.AluKeep
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.Arm
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.SiteB
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.Words
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HM0
/-!
# `DecRefV2.StepsDec`: invariant step proofs for `lean_dec_ref_cold` (`0..17` and `39..45`)

Proves `hM_0`..`hM_17` and `hM_39`..`hM_45` (25 steps inside `lean_dec_ref_cold`, zero tracked image
literals). Steps `18..38` (`mi_free`) live in `DecRefV2.StepsMf`.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Std.Translate IsaWitness.Forms.Impl
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
open Push (invF cases_ldr cases_str rdv rdv_eq ldVal)
open Push.Ent (le wr)
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-! ## Compact Value & Byte Helpers -/

theorem stpLE_byte (d1 d2 : BitVec 64) (j : Nat) (_hj : j < 16) :
    (KitStp.stpLE d1 d2).extractLsb' (8 * j) 8 = le (d2 ++ d1) j := by
  unfold KitStp.stpLE IsaWitness.Forms.Impl.LdstKit.pairFull Sail.BitVec.castWidth le
  simp only [IsaWitness.Forms.Impl.LdstKit.pbytes2, ↓reduceDIte]
  rfl

theorem storeData64_eq (Rt : BitVec 5) (hRt : Rt.toNat < 31) (r : ArmFull.Regs) :
    IsaWitness.Forms.Impl.LdstKit.storeData 64 Rt r = r.gpr[Rt.toNat] := by
  simp [IsaWitness.Forms.Impl.LdstKit.storeData, show Rt.toNat ≠ 31 by omega,
    Vector.getElem?_eq_getElem hRt, Sail.BitVec.castWidth]

theorem rdv4_of_reads {e : Ent} {s0 s : State} {k : Nat} (hInv : Inv e s0 k s)
    {va : BitVec 64} {v : BitVec 32} (hlo : va.toNat + 4 ≤ 2 ^ 55)
    (hrd : e.Reads k va v) :
    rdv 4 (seeReset s) va = v :=
  rdv_eq (n := 4) (v := v) fun i hi => by
    have hu : KitMem.Untagged (va + BitVec.ofNat 64 i) := by unfold KitMem.Untagged; bv_omega
    rw [hInv.view _ hu]
    exact hrd i hi

theorem rdv8_of_reads {e : Ent} {s0 s : State} {k : Nat} (hInv : Inv e s0 k s)
    {va : BitVec 64} {v : BitVec 64} (hlo : va.toNat + 8 ≤ 2 ^ 55)
    (hrd : e.Reads k va v) :
    rdv 8 (seeReset s) va = v :=
  rdv_eq (n := 8) (v := v) fun i hi => by
    have hu : KitMem.Untagged (va + BitVec.ofNat 64 i) := by unfold KitMem.Untagged; bv_omega
    rw [hInv.view _ hu]
    exact hrd i hi

private theorem stepG_untouched_19 (e : Ent) (g : Vector (BitVec 64) 31) :
    ∀ m, 9 ≤ m → m ≤ 39 → (e.stepG m g)[19] = g[19]
  | 9,  _, _ => by simp [Ent.stepG]
  | 10, _, _ => by simp [Ent.stepG]
  | 11, _, _ => by simp [Ent.stepG]
  | 12, _, _ => rfl
  | 13, _, _ => rfl
  | 14, _, _ => by simp [Ent.stepG]
  | 15, _, _ => by simp [Ent.stepG]
  | 16, _, _ => rfl
  | 17, _, _ => by simp [Ent.stepG]
  | 18, _, _ => by simp [Ent.stepG]
  | 19, _, _ => by simp [Ent.stepG]
  | 20, _, _ => by simp [Ent.stepG]
  | 21, _, _ => by simp [Ent.stepG]
  | 22, _, _ => by simp [Ent.stepG]
  | 23, _, _ => by simp [Ent.stepG]
  | 24, _, _ => by simp [Ent.stepG]
  | 25, _, _ => by simp [Ent.stepG]
  | 26, _, _ => rfl
  | 27, _, _ => by simp [Ent.stepG]
  | 28, _, _ => by simp [Ent.stepG]
  | 29, _, _ => rfl
  | 30, _, _ => rfl
  | 31, _, _ => by simp [Ent.stepG]
  | 32, _, _ => by simp [Ent.stepG]
  | 33, _, _ => rfl
  | 34, _, _ => rfl
  | 35, _, _ => by simp [Ent.stepG]
  | 36, _, _ => rfl
  | 37, _, _ => rfl
  | 38, _, _ => rfl
  | 39, _, _ => by simp [Ent.stepG]
  | m + 40, _, hm => by omega
  | 0, h9, _ | 1, h9, _ | 2, h9, _ | 3, h9, _ | 4, h9, _
  | 5, h9, _ | 6, h9, _ | 7, h9, _ | 8, h9, _ => by omega

/-- `e.gAt k` leaves `X19` at `0#64` for all `9 ≤ k ≤ 40`. -/
theorem gAt_19_9_40 (e : Ent) : ∀ k, 9 ≤ k → k ≤ 40 → (e.gAt k)[19] = 0#64
  | 0, hk, _ => by omega
  | k + 1, hk, hk40 => by
    by_cases h9 : k + 1 = 9
    · have hk8 : k = 8 := by omega
      subst hk8
      rw [Ent.gAt.eq_2, Ent.stepG]; simp
    · rw [Ent.gAt.eq_2, stepG_untouched_19 e (e.gAt k) k (by omega) (by omega)]
      exact gAt_19_9_40 e k (by omega) (by omega)

private theorem baseVal_sp (r : ArmFull.Regs) : KitLdpPost.baseVal 31#5 r = r.SP_EL0 := rfl

private theorem baseVal_0 (r : ArmFull.Regs) : KitLdpPost.baseVal 0#5 r = r.gpr[0] := by
  simp [KitLdpPost.baseVal, IsaWitness.Forms.Impl.Forms.AddSubShift.rd64]

private abbrev havN [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Step.StepFacts]
    (k : Nat) (hk : k < fastLen) (h28 : k ≠ 28) (h38 : k ≠ 38) (h45 : k ≠ 45) :
    FormAvoidsOkPL @scallPT userPcall invF (rebuildAvoid ++ btLocs) (words k) :=
  hav_nonRet k hk h28 h38 h45

private theorem inv_cast {e : Ent} {s0 t : State} {k₁ k₂ : Nat} (h : k₁ = k₂)
    (hI : Inv e s0 k₁ t) : Inv e s0 k₂ t := h ▸ hI

theorem gAt_step (e : Ent) (k : Nat)
    (f : Vector (BitVec 64) 31 → Vector (BitVec 64) 31)
    (h : ∀ v, e.stepG k v = f v) :
    f (e.gAt k) = e.gAt (k + 1) := by rw [Ent.gAt.eq_2, h]

theorem gAt_noop (e : Ent) (k : Nat) (h : ∀ v, e.stepG k v = v) :
    e.gAt (k + 1) = e.gAt k := by rw [Ent.gAt.eq_2, h]

theorem viewAt_noop (e : Ent) (k : Nat) (p : BitVec 64)
    (h : ∀ v, e.stepView k v p = v p) :
    e.viewAt (k + 1) p = e.viewAt k p := by rw [Ent.viewAt.eq_2, h]

theorem conds_off {k : Nat} {s : State}
    (h7 : k ≠ 7 := by decide) (h13 : k ≠ 13 := by decide) (h30 : k ≠ 30 := by decide)
    (h36 : k ≠ 36 := by decide) (h37 : k ≠ 37 := by decide) : Conds k s :=
  Conds.off h7 h13 h30 h36 h37

private theorem decPc_lt55 {e : Ent} (hok : e.Ok) (i : Nat) (hi : i < 80) :
    (e.b + decEntry + BitVec.ofNat 64 (4 * i)).toNat < 2 ^ 55 := by
  have hb := hok.bLo
  have hd : decEntry.toNat + 4 * 80 ≤ mapLimit := by decide
  bv_omega

private theorem mfPc_lt55 {e : Ent} (hok : e.Ok) (j : Nat) (hj : j < 21) :
    (e.b + mfEntry + BitVec.ofNat 64 (4 * j)).toNat < 2 ^ 55 := by
  have hb := hok.bLo
  have hm : mfEntry.toNat + 4 * 21 ≤ mapLimit := by decide
  bv_omega

theorem pcAt_dec (e : Ent) (k : Nat) (hk : k < fastLen) (h100 : idx k < 100) :
    e.pcAt k = e.b + decEntry + BitVec.ofNat 64 (4 * idx k) := by
  unfold Ent.pcAt pcOf; simp only [hk, h100, ↓reduceIte]; bv_omega

theorem pcAt_mf (e : Ent) (k : Nat) (hk : k < fastLen) (h100 : ¬ idx k < 100) :
    e.pcAt k = e.b + mfEntry + BitVec.ofNat 64 (4 * (idx k - 100)) := by
  unfold Ent.pcAt pcOf; simp only [hk, h100, ↓reduceIte]; bv_omega

theorem bv_eq_kernel {n : Nat} (a b : BitVec n)
    (h : (List.finRange n).all (fun i => a.getLsbD i.val == b.getLsbD i.val) = true) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := (List.all_eq_true.mp h) ⟨i, hi⟩ (List.mem_finRange ⟨i, hi⟩)
  exact beq_iff_eq.mp this

private theorem lsrW9_val (g : Vector (BitVec 64) 31) (x : BitVec 32) (h8 : g[8] = x.setWidth 64) :
    KitL1.bitfieldG false true DecRef.lsrW9 DecRef.lsrW9W DecRef.lsrW9T g = (x >>> 26).setWidth 64 := by
  have hw : DecRef.lsrW9W = (0xffffffff#32 : BitVec 32) := bv_eq_kernel _ _ (by decide +kernel)
  have ht : DecRef.lsrW9T = (0x3f#32 : BitVec 32) := bv_eq_kernel _ _ (by decide +kernel)
  unfold KitL1.bitfieldG; rw [hw, ht]
  unfold KitL1.operandG Forms.Bitfield.result DecRef.lsrW9
  simp only [KitL1.onGpr, IsaWitness.Forms.Impl.Forms.LogicalImm.operand,
    IsaWitness.Forms.Impl.Forms.LogicalImm.width,
    IsaWitness.Forms.Impl.Forms.AddSubShift.rd32,
    show (0#1 = 1#1) = False by decide, show (32 = 64) = False by decide,
    show (8#5).toNat = 8 from rfl, show (26#6).toNat = 26 from rfl,
    show (8 = 31) = False by decide, show (26 == 0) = false by decide,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
    Vector.getElem?_eq_getElem (by decide : 8 < 31), Option.getD_some, h8,
    ArmFull.Functions.ROR, Sail.BitVec.castWidth, Sail.BitVec.length,
    show Nat.mod 26 32 = 26 from rfl]
  clear hw ht h8 g
  apply congrArg (BitVec.setWidth 64)
  rw [show BitVec.extractLsb 31 0 (BitVec.setWidth 64 x) = x by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb, hi, show i < 64 by omega]]
  change (0#32 &&& ~~~0x3f#32 |||
      (0#32 &&& ~~~0xffffffff#32 ||| (x >>> 26 ||| x <<< 6) &&& 0xffffffff#32) &&& 0x3f#32) =
    x >>> 26
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_not,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, Bool.false_and, Bool.false_or]
  have hff : (0xffffffff#32).getLsbD i = true := by
    have : (0xffffffff#32).toNat = 2 ^ 32 - 1 := rfl
    rw [BitVec.getLsbD, this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  have h3f : (0x3f#32).getLsbD i = decide (i < 6) := by
    have : (0x3f#32).toNat = 2 ^ 6 - 1 := rfl
    rw [BitVec.getLsbD, this, Nat.testBit_two_pow_sub_one]
  rw [hff, h3f, Bool.and_true]
  by_cases h6 : i < 6
  · simp [h6, show ¬ 6 ≤ i by omega]
  · simp [h6, BitVec.getLsbD_of_ge x (26 + i) (by omega)]

private theorem lsrX8_val (g : Vector (BitVec 64) 31) (x : BitVec 64) (h8 : g[8] = x) :
    KitL1.bitfieldG false true DecRef.lsrX8 DecRef.lsrX8W DecRef.lsrX8T g = x >>> 13 := by
  have hw : DecRef.lsrX8W = (0xffffffffffffffff#64 : BitVec 64) := bv_eq_kernel _ _ (by decide +kernel)
  have ht : DecRef.lsrX8T = (0x7ffffffffffff#64 : BitVec 64) := bv_eq_kernel _ _ (by decide +kernel)
  unfold KitL1.bitfieldG; rw [hw, ht]
  unfold KitL1.operandG Forms.Bitfield.result DecRef.lsrX8
  simp only [KitL1.onGpr, IsaWitness.Forms.Impl.Forms.LogicalImm.operand,
    IsaWitness.Forms.Impl.Forms.LogicalImm.width,
    IsaWitness.Forms.Impl.Forms.AddSubShift.rd64,
    show (8#5).toNat = 8 from rfl, show (13#6).toNat = 13 from rfl,
    show (8 = 31) = False by decide, show (13 == 0) = false by decide,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
    Vector.getElem?_eq_getElem (by decide : 8 < 31), Option.getD_some, h8,
    ArmFull.Functions.ROR, Sail.BitVec.castWidth, Sail.BitVec.length,
    show Nat.mod 13 64 = 13 from rfl]
  clear hw ht h8 g
  change BitVec.setWidth 64 (0#64 &&& ~~~0x7ffffffffffff#64 |||
      (0#64 &&& ~~~0xffffffffffffffff#64 ||| (x >>> 13 ||| x <<< 51) &&& 0xffffffffffffffff#64) &&& 0x7ffffffffffff#64) =
    x >>> 13
  rw [BitVec.setWidth_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_not,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, Bool.false_and, Bool.false_or]
  have hff : (0xffffffffffffffff#64).getLsbD i = true := by
    have : (0xffffffffffffffff#64).toNat = 2 ^ 64 - 1 := rfl
    rw [BitVec.getLsbD, this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  have h51 : (0x7ffffffffffff#64).getLsbD i = decide (i < 51) := by
    have : (0x7ffffffffffff#64).toNat = 2 ^ 51 - 1 := rfl
    rw [BitVec.getLsbD, this, Nat.testBit_two_pow_sub_one]
  rw [hff, h51, Bool.and_true]
  by_cases hlt : i < 51
  · simp [hlt]
  · simp [hlt, BitVec.getLsbD_of_ge x (13 + i) (by omega)]

private theorem andX22_val (g : Vector (BitVec 64) 31) (x : BitVec 64) (h8 : g[8] = x) :
    Sail.BitVec.zeroExtend (KitL1.logicalImmG .LogicalOp_AND 8#5 0x7f8#64 g) 64 =
      x &&& 0x7f8#64 := by
  unfold KitL1.logicalImmG KitL1.logicalOperandG
  simp only [Forms.LogicalImm.applyOp, KitL1.rd64G,
    show (8#5).toNat = 8 from rfl, show (8 = 31) = False by decide, ↓reduceIte,
    Vector.getElem?_eq_getElem (by decide : 8 < 31), Option.getD_some, h8,
    Sail.BitVec.zeroExtend, BitVec.setWidth_eq]
  rfl

section StepsDec
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

/-! ## Prologue (`0..4`) -/

theorem hM_0 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 0 s)
    (hR : Ready I hI (real := real) invF words Site 0 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 1 t :=
  hM_stpPre I hI hCL hS4 hP hClean hDraws e hok s0 s t DecRef.x0 (by decide +kernel)
    (DecRef.enc_0.trans (words_eq_decRef 0 (.inl (by decide))).symm) rfl (by decide +kernel) rfl
    (fun _ h => h)
    (by
      rw [show DecRef.x0.Rn = 31#5 from rfl, baseVal_sp, hInv.sp,
        show Forms.LoadStore.StpPre.offset DecRef.x0 = -64#64 by decide +kernel]
      change e.sp + (-64#64) = e.sp - 64#64; bv_omega)
    (fun j hj => by
      rw [storeData64_eq _ (by decide), storeData64_eq _ (by decide), hInv.gpr]
      exact stpLE_byte _ _ j hj)
    hInv hR (havN 0 (by decide) (by decide) (by decide) (by decide)) hcyc

theorem hM_1 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 1 s)
    (hR : Ready I hI (real := real) invF words Site 1 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 2 t :=
  hM_stpOff I hI hCL hS4 hP hClean hDraws e hok s0 s t 1 DecRef.x1 (by decide +kernel)
    (DecRef.enc_1.trans (words_eq_decRef 1 (.inl (by decide))).symm) rfl (by decide +kernel)
    (fun _ h => h) (e.spF + 16#64) (le (e.g0[23] ++ e.g0[24]))
    (by
      rw [show DecRef.x1.Rn = 31#5 from rfl, baseVal_sp, hInv.sp,
        show Forms.LoadStore.StpOffset.offset DecRef.x1 = 16#64 by decide +kernel]; rfl)
    (by simp [Ent.stores])
    (fun j hj => by
      rw [storeData64_eq _ (by decide), storeData64_eq _ (by decide), hInv.gpr]
      exact stpLE_byte _ _ j hj)
    rfl rfl (fun _ => rfl) hInv hR (havN 1 (by decide) (by decide) (by decide) (by decide)) hcyc conds_off

theorem hM_2 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 2 s)
    (hR : Ready I hI (real := real) invF words Site 2 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 3 t :=
  hM_stpOff I hI hCL hS4 hP hClean hDraws e hok s0 s t 2 DecRef.x2 (by decide +kernel)
    (DecRef.enc_2.trans (words_eq_decRef 2 (.inl (by decide))).symm) rfl (by decide +kernel)
    (fun _ h => h) (e.spF + 32#64) (le (e.g0[21] ++ e.g0[22]))
    (by
      rw [show DecRef.x2.Rn = 31#5 from rfl, baseVal_sp, hInv.sp,
        show Forms.LoadStore.StpOffset.offset DecRef.x2 = 32#64 by decide +kernel]; rfl)
    (by simp [Ent.stores])
    (fun j hj => by
      rw [storeData64_eq _ (by decide), storeData64_eq _ (by decide), hInv.gpr]
      exact stpLE_byte _ _ j hj)
    rfl rfl (fun _ => rfl) hInv hR (havN 2 (by decide) (by decide) (by decide) (by decide)) hcyc conds_off

theorem hM_3 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 3 s)
    (hR : Ready I hI (real := real) invF words Site 3 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 4 t :=
  hM_stpOff I hI hCL hS4 hP hClean hDraws e hok s0 s t 3 DecRef.x3 (by decide +kernel)
    (DecRef.enc_3.trans (words_eq_decRef 3 (.inl (by decide))).symm) rfl (by decide +kernel)
    (fun _ h => h) (e.spF + 48#64) (le (e.g0[19] ++ e.g0[20]))
    (by
      rw [show DecRef.x3.Rn = 31#5 from rfl, baseVal_sp, hInv.sp,
        show Forms.LoadStore.StpOffset.offset DecRef.x3 = 48#64 by decide +kernel]; rfl)
    (by simp [Ent.stores])
    (fun j hj => by
      rw [storeData64_eq _ (by decide), storeData64_eq _ (by decide), hInv.gpr]
      exact stpLE_byte _ _ j hj)
    rfl rfl (fun _ => rfl) hInv hR (havN 3 (by decide) (by decide) (by decide) (by decide)) hcyc conds_off

theorem hM_4 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 4 s)
    (hR : Ready I hI (real := real) invF words Site 4 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 5 t := by
  have hout := Push.movX29Step I hI invF words Site hCL hS4 hP hClean hDraws 4
    (by decide +kernel) (fun _ h => h) s t hR hcyc
  have hk := Push.movX29Keep I hI invF words Site hCL hS4 hP hClean hDraws 4
    (by decide +kernel) (fun _ h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 4 hInv hR
    (havN 4 (by decide) (by decide) (by decide) (by decide)) hcyc hout hk ?_ rfl (fun _ => rfl) conds_off⟩
  rw [hInv.gpr, Push.movX29_val, show (projRegs s).sp = e.spF from hInv.sp, Ent.gAt.eq_2]; rfl

/-! ## Header & Tag Check (`5..17`) -/

theorem hM_5 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 5 s)
    (hR : Ready I hI (real := real) invF words Site 5 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 6 t := by
  obtain ⟨ks, hc⟩ := cases_ldr
  refine hM_ld I hI hCL hS4 hP hClean hDraws e hok s0 s t 5 hInv hR
    (havN 5 (by decide) (by decide) (by decide) (by decide)) hcyc Forms.LoadStore.LdrImmU.data rfl
    (by decide +kernel) _ _ ks hc DecRef.x5
    (DecRef.enc_5.trans (words_eq_decRef 5 (.inl (by decide))).symm)
    32 32 false 0#5 8#5 0#64 DecRef.prog_5 (by decide) (ldVal 4 0#5 0#64)
    (fun _ h => h.1) (fun _ h => h.2) ?_ rfl (fun _ => rfl) conds_off
  have hbase : KitLdpPost.baseVal 0#5 (seeReset s).regs + 0#64 = e.a := by
    rw [baseVal_0, show (seeReset s).regs.gpr = s.regs.gpr from rfl, hInv.gpr, gAt_0_le25 e 5 (by decide), BitVec.add_zero]
  have hrd : ldVal 4 0#5 0#64 (seeReset s) = (1#32).setWidth 64 := by
    unfold ldVal
    rw [hbase, rdv4_of_reads hInv (by have := hok.aLo; omega) hok.rcR]
  rw [hrd, Ent.gAt.eq_2]; rfl

theorem hM_6 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 6 s)
    (hR : Ready I hI (real := real) invF words Site 6 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 7 t := by
  have hout := Push.cmpW8Step I hI invF words Site hCL hS4 hP hClean hDraws 6
    (by decide +kernel) (fun _ h => h) s t hR hcyc
  have hk := Push.cmpW8Keep I hI invF words Site hCL hS4 hP hClean hDraws 6
    (by decide +kernel) (fun _ h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 6 hInv hR
    (havN 6 (by decide) (by decide) (by decide) (by decide)) hcyc hout hk ?_ rfl (fun _ => rfl) ?_⟩
  · rw [hInv.gpr, Push.set31, Ent.gAt.eq_2]; rfl
  · refine ⟨fun _ => ?_, fun h => absurd h (by decide), fun h => absurd h (by decide),
            fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    obtain ⟨-, -, ⟨-, hZ, -, -⟩, -⟩ := hout
    apply Push.eq_of_flags
    rw [hZ]
    have h8 : (projRegs s).gpr 8 = (1#32).setWidth 64 := by
      change s.regs.gpr[8] = (1#32).setWidth 64
      rw [hInv.gpr, Ent.gAt.eq_2, Ent.stepG]; simp
    have hsub : (KitL1.addSubImmU true Push.cmpW8 (projRegs s)).2 =
        (ArmFull.Functions.AddWithCarry 1#32 (~~~1#32) 1#1).2 := by
      simp only [KitL1.addSubImmU, KitL1.op64U, Push.cmpW8,
        IsaWitness.Forms.Impl.Forms.AddSubImm.immOf32,
        IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2,
        IsaWitness.Forms.Impl.Forms.AddSubImm.cin,
        show (0#1 = 1#1) = False by decide,
        show (8#5).toNat < 31 by decide, ↓reduceIte, ↓reduceDIte]
      have h8' : (projRegs s).gpr ⟨(8#5).toNat, by decide⟩ = (1#32).setWidth 64 := h8
      rw [h8', BitVec.setWidth_setWidth_of_le 1#32 (by decide : 32 ≤ 64), BitVec.setWidth_eq,
        show Sail.BitVec.zeroExtend (1#12) 32 = 1#32 from rfl]
    rw [hsub, IsaWitness.ModelIface.KitL1BitsM.awc32_snd, Push.flag_z]
    have h0 : (1#32 : BitVec 32) + ~~~1#32 + (1#1).setWidth 32 = 0#32 := by bv_omega
    rw [h0]; rfl

theorem hM_7 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 7 s)
    (hR : Ready I hI (real := real) invF words Site 7 (seeReset s))
    (hcyc : UserCycle real invF s t)
    (hpcS : s.regs._PC = e.pcAt 7) :
    t.regs._PC = e.pcAt 8 ∧ Inv e s0 8 t := by
  have htgt : Forms.Branch.Cond.target (bcondFieldsOf (words 7)).imm19 s.regs = e.pcAt 8 := by
    have hse : Forms.Branch.Cond.target (bcondFieldsOf (words 7)).imm19 s.regs =
        s.regs._PC + BitVec.ofNat 64 (4 * 17) := by unfold Forms.Branch.Cond.target; congr 1
    rw [hse, hpcS, pcAt_dec e 7 (by decide) (by decide), pcAt_dec e 8 (by decide) (by decide)]
    simp only [idx]; bv_omega
  have hlow : (Forms.Branch.Cond.target (bcondFieldsOf (words 7)).imm19 s.regs).toNat < 2 ^ 55 := by
    rw [htgt, pcAt_dec e 8 (by decide) (by decide)]; exact decPc_lt55 hok 24 (by decide)
  have ⟨hpc, hI'⟩ := hM_bcond I hI hCL hS4 hP hClean hDraws e hok s0 s t 7 hInv
    (bcondFieldsOf (words 7)) (by decide +kernel) (by decide +kernel) (fun _ h => h) hlow hR
    (havN 7 (by decide) (by decide) (by decide) (by decide)) hcyc
    (gAt_noop e 7 (fun _ => rfl)) rfl (fun _ => viewAt_noop e 7 _ (fun _ => rfl)) conds_off
  refine ⟨?_, hI'⟩
  have hcond : (bcondFieldsOf (words 7)).cond = 0#4 := by decide +kernel
  rw [hpc, hcond, hInv.conds.eq7 rfl]
  simp only [↓reduceIte, htgt]

theorem hM_8 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 8 s)
    (hR : Ready I hI (real := real) invF words Site 8 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 9 t := by
  have hout := DecRef.movX19ZStep I hI invF words Site hCL hS4 hP hClean hDraws 8
    (by decide +kernel) (fun _ h => h) s t hR hcyc
  have hk := movX19ZKeep I hI invF words Site hCL hS4 hP hClean hDraws 8
    (by rw [DecRef.encode_movX19Z]; decide +kernel) (fun _ h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 8 hInv hR
    (havN 8 (by decide) (by decide) (by decide) (by decide)) hcyc hout hk ?_ rfl
    (fun _ => viewAt_noop e 8 _ (fun _ => rfl)) conds_off⟩
  rw [hInv.gpr]
  have hval : (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_ORR false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands DecRef.movX19Z)
      (KitL1.onGpr (KitL1.gprVec (projRegs s)))).1 = 0#64 := by
    simp [IsaWitness.Forms.Impl.Forms.LogicalShift.result,
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands, DecRef.movX19Z,
      IsaWitness.Forms.Impl.Forms.LogicalShift.value,
      IsaWitness.Forms.Impl.Forms.AddSubShift.decShift,
      IsaWitness.Forms.Impl.Forms.AddSubShift.rd64]
    rfl
  rw [hval]
  exact gAt_step e 8 _ (fun _ => rfl)

theorem hM_9 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 9 s)
    (hR : Ready I hI (real := real) invF words Site 9 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 10 t := by
  have hout := DecRef.movzW21Step I hI invF words Site hCL hS4 hP hClean hDraws 9
    (by decide +kernel) (fun _ h => h) s t hR hcyc
  have hk := movzW21Keep I hI invF words Site hCL hS4 hP hClean hDraws 9
    (by rw [DecRef.encode_movzW21]; decide +kernel) (fun _ h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 9 hInv hR
    (havN 9 (by decide) (by decide) (by decide) (by decide)) hcyc hout hk ?_ rfl
    (fun _ => viewAt_noop e 9 _ (fun _ => rfl)) conds_off⟩
  rw [hInv.gpr]
  have hval : KitL1.moveWideG .MoveWideOp_Z DecRef.movzW21
      (KitL1.gprVec (projRegs s)) = 0xa0000000#64 := by
    unfold KitL1.moveWideG Forms.MoveWide.moveResult DecRef.movzW21
    simp only [show (0#1 = 1#1) = False by decide,
      show (ArmFull.MoveWideOp.MoveWideOp_Z == .MoveWideOp_N) = false by decide,
      show (ArmFull.MoveWideOp.MoveWideOp_Z == .MoveWideOp_K) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    decide
  rw [hval]
  exact gAt_step e 9 _ (fun _ => rfl)

theorem hM_10 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 10 s)
    (hR : Ready I hI (real := real) invF words Site 10 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 11 t := by
  obtain ⟨ks, hc⟩ := cases_ldr
  refine hM_ld I hI hCL hS4 hP hClean hDraws e hok s0 s t 10 hInv hR
    (havN 10 (by decide) (by decide) (by decide) (by decide)) hcyc Forms.LoadStore.LdrImmU.data rfl
    (by decide +kernel) _ _ ks hc DecRef.x10
    (DecRef.enc_10.trans (words_eq_decRef 10 (.inl (by decide))).symm)
    32 32 false 0#5 8#5 4#64 DecRef.prog_10 (by decide) (ldVal 4 0#5 4#64)
    (fun _ h => h.1) (fun _ h => h.2) ?_ rfl (fun _ => viewAt_noop e 10 _ (fun _ => rfl)) conds_off
  have hbase : KitLdpPost.baseVal 0#5 (seeReset s).regs + 4#64 = e.a + 4#64 := by
    rw [baseVal_0, show (seeReset s).regs.gpr = s.regs.gpr from rfl, hInv.gpr, gAt_0_le25 e 10 (by decide)]
  have hrd : ldVal 4 0#5 4#64 (seeReset s) = e.hi.setWidth 64 := by
    unfold ldVal
    rw [hbase, rdv4_of_reads hInv (by have := hok.aLo; bv_omega) hok.hiR]
  rw [hrd, Ent.gAt.eq_2]; rfl

theorem hM_11 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 11 s)
    (hR : Ready I hI (real := real) invF words Site 11 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 12 t := by
  have hout := DecRef.lsrW9Step I hI invF words Site hCL hS4 hP hClean hDraws 11
    (by decide +kernel) (fun _ h => h) s t hR hcyc
  have hk := lsrW9Keep I hI invF words Site hCL hS4 hP hClean hDraws 11
    (by rw [DecRef.encode_lsrW9]; decide +kernel) (fun _ h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 11 hInv hR
    (havN 11 (by decide) (by decide) (by decide) (by decide)) hcyc hout hk ?_ rfl
    (fun _ => viewAt_noop e 11 _ (fun _ => rfl)) conds_off⟩
  rw [hInv.gpr]
  have h8 : (KitL1.gprVec (projRegs s))[8] = e.hi.setWidth 64 := by
    rw [KitL1.gprVec_projRegs, hInv.gpr, Ent.gAt.eq_2, Ent.stepG]; simp
  have hval := lsrW9_val (KitL1.gprVec (projRegs s)) e.hi h8
  rw [hval]
  exact gAt_step e 11 _ (fun _ => rfl)

theorem hM_12 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 12 s)
    (hR : Ready I hI (real := real) invF words Site 12 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 13 t := by
  have hout := DecRef.cmpW9Step I hI invF words Site hCL hS4 hP hClean hDraws 12
    (by decide +kernel) (fun _ h => h) s t hR hcyc
  have hk := cmpW9Keep I hI invF words Site hCL hS4 hP hClean hDraws 12
    (by rw [DecRef.encode_cmpW9]; decide +kernel) (fun _ h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 12 hInv hR
    (havN 12 (by decide) (by decide) (by decide) (by decide)) hcyc hout hk ?_ rfl
    (fun _ => viewAt_noop e 12 _ (fun _ => rfl)) ?_⟩
  · rw [hInv.gpr, Push.set31, Ent.gAt.eq_2]; rfl
  · refine ⟨fun h => absurd h (by decide), fun _ => ?_, fun h => absurd h (by decide),
            fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    obtain ⟨-, -, ⟨-, hZ, hC, -⟩, -⟩ := hout
    have h9 : (projRegs s).gpr 9 = (e.hi >>> 26).setWidth 64 := by
      change s.regs.gpr[9] = (e.hi >>> 26).setWidth 64
      rw [hInv.gpr, Ent.gAt.eq_2, Ent.stepG]; simp
    have hhi : (t.regs.PSTATE.C == 1#1 && !(t.regs.PSTATE.Z == 1#1)) = false := by
      rw [hC, hZ]; exact cmpW9_hi_false (projRegs s) hok.tag h9
    rw [Forms.Conditional.holds]
    simp only [show BitVec.extractLsb' 1 3 8#4 = 4#3 by decide,
      show ((8#4 : BitVec 4).getLsbD 0 && (8#4 != 15#4)) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    rcases Push.bit1_cases t.regs.PSTATE.Z with hz | hz <;>
      rcases Push.bit1_cases t.regs.PSTATE.C with hc | hc <;>
      rw [hz, hc] at hhi ⊢ <;> first | decide | exact hhi

theorem hM_13 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 13 s)
    (hR : Ready I hI (real := real) invF words Site 13 (seeReset s))
    (hcyc : UserCycle real invF s t)
    (hpcS : s.regs._PC = e.pcAt 13) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 14 t := by
  have hlow : (Forms.Branch.Cond.target (bcondFieldsOf (words 13)).imm19 s.regs).toNat < 2 ^ 55 := by
    have hse : Forms.Branch.Cond.target (bcondFieldsOf (words 13)).imm19 s.regs =
        s.regs._PC + BitVec.ofNat 64 (4 * 46) := by unfold Forms.Branch.Cond.target; congr 1
    rw [hse, hpcS, pcAt_dec e 13 (by decide) (by decide)]
    have heq : e.b + decEntry + BitVec.ofNat 64 (4 * idx 13) + BitVec.ofNat 64 (4 * 46) =
        e.b + decEntry + BitVec.ofNat 64 (4 * 75) := by simp only [idx]; bv_omega
    rw [heq]; exact decPc_lt55 hok 75 (by decide)
  have ⟨hpc, hI'⟩ := hM_bcond I hI hCL hS4 hP hClean hDraws e hok s0 s t 13 hInv
    (bcondFieldsOf (words 13)) (by decide +kernel) (by decide +kernel) (fun _ h => h) hlow hR
    (havN 13 (by decide) (by decide) (by decide) (by decide)) hcyc
    (gAt_noop e 13 (fun _ => rfl)) rfl (fun _ => viewAt_noop e 13 _ (fun _ => rfl)) conds_off
  refine ⟨?_, hI'⟩
  have hcond : (bcondFieldsOf (words 13)).cond = 8#4 := by decide +kernel
  rw [hpc, hcond, hInv.conds.hi13 rfl]
  rfl

theorem hM_14 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 14 s)
    (hR : Ready I hI (real := real) invF words Site 14 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 15 t := by
  have hout := DecRef.lsrX8Step I hI invF words Site hCL hS4 hP hClean hDraws 14
    (by decide +kernel) (fun _ h => h) s t hR hcyc
  have hk := lsrX8Keep I hI invF words Site hCL hS4 hP hClean hDraws 14
    (by rw [DecRef.encode_lsrX8]; decide +kernel) (fun _ h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 14 hInv hR
    (havN 14 (by decide) (by decide) (by decide) (by decide)) hcyc hout hk ?_ rfl
    (fun _ => viewAt_noop e 14 _ (fun _ => rfl)) conds_off⟩
  rw [hInv.gpr]
  have h8 : (KitL1.gprVec (projRegs s))[8] = e.hi.setWidth 64 := by
    rw [KitL1.gprVec_projRegs, hInv.gpr]
    change (e.stepG 13 (e.stepG 12 (e.stepG 11 (e.stepG 10 (e.gAt 10)))))[8] = e.hi.setWidth 64
    simp [Ent.stepG]
  have hval := lsrX8_val (KitL1.gprVec (projRegs s)) (e.hi.setWidth 64) h8
  rw [hval]
  exact gAt_step e 14 _ (fun _ => rfl)

theorem hM_15 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 15 s)
    (hR : Ready I hI (real := real) invF words Site 15 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 16 t := by
  have hout := DecRef.andX22Step I hI invF words Site hCL hS4 hP hClean hDraws 15
    (by decide +kernel) (fun _ h => h) s t hR hcyc
  have hk := andX22Keep I hI invF words Site hCL hS4 hP hClean hDraws 15
    (by rw [DecRef.encode_andX22]; decide +kernel) (fun _ h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 15 hInv hR
    (havN 15 (by decide) (by decide) (by decide) (by decide)) hcyc hout hk ?_ rfl
    (fun _ => viewAt_noop e 15 _ (fun _ => rfl)) conds_off⟩
  rw [hInv.gpr]
  have h8 : (KitL1.gprVec (projRegs s))[8] = (e.hi.setWidth 64) >>> 13 := by
    rw [KitL1.gprVec_projRegs, hInv.gpr, Ent.gAt.eq_2, Ent.stepG]; simp
  have hval := andX22_val (KitL1.gprVec (projRegs s)) ((e.hi.setWidth 64) >>> 13) h8
  rw [hval]
  exact gAt_step e 15 _ (fun _ => rfl)

theorem hM_16 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 16 s)
    (hR : Ready I hI (real := real) invF words Site 16 (seeReset s))
    (hcyc : UserCycle real invF s t)
    (hpcS : s.regs._PC = e.pcAt 16) :
    t.regs._PC = e.pcAt 17 ∧ Inv e s0 17 t := by
  have htgt : Forms.Branch.Compare.target (cbzFieldsOf (words 16)).imm19 s.regs = e.pcAt 17 := by
    have hse : Forms.Branch.Compare.target (cbzFieldsOf (words 16)).imm19 s.regs =
        s.regs._PC + BitVec.ofNat 64 (4 * 34) := by unfold Forms.Branch.Compare.target; congr 1
    rw [hse, hpcS, pcAt_dec e 16 (by decide) (by decide), pcAt_dec e 17 (by decide) (by decide)]
    simp only [idx]; bv_omega
  have hlow : (Forms.Branch.Compare.target (cbzFieldsOf (words 16)).imm19 s.regs).toNat < 2 ^ 55 := by
    rw [htgt, pcAt_dec e 17 (by decide) (by decide)]; exact decPc_lt55 hok 66 (by decide)
  have ⟨hpc, hI'⟩ := hM_cbz I hI hCL hS4 hP hClean hDraws e hok s0 s t 16 hInv
    (cbzFieldsOf (words 16)) (by decide +kernel) (by decide +kernel) (fun _ h => h) hlow hR
    (havN 16 (by decide) (by decide) (by decide) (by decide)) hcyc
    (gAt_noop e 16 (fun _ => rfl)) rfl (fun _ => viewAt_noop e 16 _ (fun _ => rfl)) conds_off
  refine ⟨?_, hI'⟩
  have h22 : s.regs.gpr[22] = 0#64 := by
    rw [hInv.gpr, Ent.gAt.eq_2, Ent.stepG, Vector.getElem_setIfInBounds]; simp only [↓reduceIte]; exact hok.other0
  have hz : ArmFull.Functions.IsZero (Forms.Branch.Compare.operand (cbzFieldsOf (words 16)).sf
      (cbzFieldsOf (words 16)).Rt.toNat s.regs) = true := by
    have hcf : cbzFieldsOf (words 16) = ⟨0#1, (cbzFieldsOf (words 16)).imm19, 22#5⟩ := by
      cases h : cbzFieldsOf (words 16) with
      | mk sf imm rt =>
        have h1 : sf = 0#1 := by
          have := congrArg Forms.Branch.CBZ.Fields.sf h
          exact this.symm.trans (by decide +kernel)
        have h2 : rt = 22#5 := by
          have := congrArg Forms.Branch.CBZ.Fields.Rt h
          exact this.symm.trans (by decide +kernel)
        subst h1; subst h2; rfl
    rw [hcf]
    simp [Forms.Branch.Compare.operand, Forms.Branch.Compare.size, Forms.Branch.Compare.gprValue,
      show (22#5).toNat = 22 from rfl, h22, ArmFull.Functions.IsZero]
    rfl
  rw [hpc, hz]; simp only [↓reduceIte, htgt]

theorem hM_17 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 17 s)
    (hR : Ready I hI (real := real) invF words Site 17 (seeReset s))
    (hcyc : UserCycle real invF s t)
    (hpcS : s.regs._PC = e.pcAt 17) :
    t.regs._PC = e.pcAt 18 ∧ Inv e s0 18 t := by
  have htgt : Forms.Branch.BL.target (blImmOf (words 17)) s.regs = e.pcAt 18 := by
    have hse : Forms.Branch.BL.target (blImmOf (words 17)) s.regs =
        s.regs._PC + bl17Disp := by unfold Forms.Branch.BL.target; congr 1
    rw [hse, hpcS, pcAt_dec e 17 (by decide) (by decide), pcAt_mf e 18 (by decide) (by decide)]
    simp only [idx, Nat.sub_self, Nat.mul_zero, BitVec.add_zero]
    exact bl17_target e.b
  have hlow : (Forms.Branch.BL.target (blImmOf (words 17)) s.regs).toNat < 2 ^ 55 := by
    rw [htgt, pcAt_mf e 18 (by decide) (by decide)]; exact mfPc_lt55 hok 0 (by decide)
  have ⟨hpc, hI'⟩ := hM_bl I hI hCL hS4 hP hClean hDraws e hok s0 s t 17 hInv
    (blImmOf (words 17)) (by decide +kernel) (by decide +kernel) (fun _ h => h) hlow hR
    hav_17 hcyc ?_ rfl (fun _ => viewAt_noop e 17 _ (fun _ => rfl)) conds_off
  · exact ⟨hpc.trans htgt, hI'⟩
  · rw [hInv.gpr, hpcS]
    have hlr : e.pcAt 17 + 4#64 = e.b + decEntry + BitVec.ofNat 64 (4 * 67) := by rw [pcAt_dec e 17 (by decide) (by decide)]; exact bl17_lr e.b
    rw [hlr]
    conv => rhs; rw [Ent.gAt.eq_2, Ent.stepG]
    apply Vector.ext; intro i hi
    by_cases h30 : i = 30
    · subst h30; simp
    · simp [Ne.symm h30]

/-! ## Epilogue (`39..45`) -/

theorem hM_39 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 39 s)
    (hR : Ready I hI (real := real) invF words Site 39 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 40 t := by
  have hout := DecRef.movX0Step I hI invF words Site hCL hS4 hP hClean hDraws 39
    (by decide +kernel) (fun _ h => h) s t hR hcyc
  have hk := movX0Keep I hI invF words Site hCL hS4 hP hClean hDraws 39
    (by rw [DecRef.encode_movX0]; decide +kernel) (fun _ h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 39 hInv hR
    (havN 39 (by decide) (by decide) (by decide) (by decide)) hcyc hout hk ?_ rfl
    (fun _ => viewAt_noop e 39 _ (fun _ => rfl)) conds_off⟩
  rw [hInv.gpr]
  have h19 : (KitL1.gprVec (projRegs s))[19] = 0#64 := by
    rw [KitL1.gprVec_projRegs, hInv.gpr]; exact gAt_19_9_40 e 39 (by decide) (by decide)
  have hval : (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_ORR false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands DecRef.movX0)
      (KitL1.onGpr (KitL1.gprVec (projRegs s)))).1 = 0#64 := by
    simp [IsaWitness.Forms.Impl.Forms.LogicalShift.result,
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands, DecRef.movX0,
      IsaWitness.Forms.Impl.Forms.LogicalShift.value,
      IsaWitness.Forms.Impl.Forms.AddSubShift.decShift,
      IsaWitness.Forms.Impl.Forms.AddSubShift.rd64,
      KitL1.onGpr, h19]
    rfl
  rw [hval]
  exact gAt_step e 39 _ (fun _ => rfl)

theorem hM_40 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 40 s)
    (hR : Ready I hI (real := real) invF words Site 40 (seeReset s))
    (hcyc : UserCycle real invF s t)
    (hpcS : s.regs._PC = e.pcAt 40) :
    t.regs._PC = e.pcAt 41 ∧ Inv e s0 41 t := by
  have htgt : Forms.Branch.Compare.target (cbzFieldsOf (words 40)).imm19 s.regs = e.pcAt 41 := by
    have hse : Forms.Branch.Compare.target (cbzFieldsOf (words 40)).imm19 s.regs =
        s.regs._PC + (-BitVec.ofNat 64 (4 * 49)) := by
      unfold Forms.Branch.Compare.target; congr 1
    rw [hse, hpcS, pcAt_dec e 40 (by decide) (by decide), pcAt_dec e 41 (by decide) (by decide)]
    simp only [idx]; bv_omega
  have hlow : (Forms.Branch.Compare.target (cbzFieldsOf (words 40)).imm19 s.regs).toNat < 2 ^ 55 := by
    rw [htgt, pcAt_dec e 41 (by decide) (by decide)]; exact decPc_lt55 hok 19 (by decide)
  have ⟨hpc, hI'⟩ := hM_cbz I hI hCL hS4 hP hClean hDraws e hok s0 s t 40 hInv
    (cbzFieldsOf (words 40)) (by decide +kernel) (by decide +kernel) (fun _ h => h) hlow hR
    (havN 40 (by decide) (by decide) (by decide) (by decide)) hcyc
    (gAt_noop e 40 (fun _ => rfl)) rfl (fun _ => viewAt_noop e 40 _ (fun _ => rfl)) conds_off
  refine ⟨?_, inv_cast (by decide) hI'⟩
  have h19 : s.regs.gpr[19]'(by decide) = 0#64 :=
    (congrArg (fun v : Vector (BitVec 64) 31 => v[19]'(by decide)) hInv.gpr).trans
      (gAt_19_9_40 e 40 (by decide) (by decide))
  have hz : ArmFull.Functions.IsZero (Forms.Branch.Compare.operand (cbzFieldsOf (words 40)).sf
      (cbzFieldsOf (words 40)).Rt.toNat s.regs) = true := by
    have hcf : cbzFieldsOf (words 40) = ⟨1#1, (cbzFieldsOf (words 40)).imm19, 19#5⟩ := by
      cases h : cbzFieldsOf (words 40) with
      | mk sf imm rt =>
        have h1 : sf = 1#1 := by
          have := congrArg Forms.Branch.CBZ.Fields.sf h
          exact this.symm.trans (by decide +kernel)
        have h2 : rt = 19#5 := by
          have := congrArg Forms.Branch.CBZ.Fields.Rt h
          exact this.symm.trans (by decide +kernel)
        subst h1; subst h2; rfl
    rw [hcf]
    simp [Forms.Branch.Compare.operand, Forms.Branch.Compare.size, Forms.Branch.Compare.gprValue,
      show (19#5).toNat = 19 from rfl, h19, ArmFull.Functions.IsZero]
    rfl
  rw [hpc, hz]; simp only [↓reduceIte, htgt]

theorem hM_41 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 41 s)
    (hR : Ready I hI (real := real) invF words Site 41 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 42 t := by
  have ⟨_, hlo, hhi⟩ := rd_frame_slot hok hInv (by decide) (by decide) 48 (by decide)
    e.g0[20] e.g0[19] (fun i hi => viewAt_4_slot3 e hi)
  have hsp : KitLdpPost.baseVal 31#5 (seeReset s).regs = e.spF := hInv.sp
  have ⟨hpc, hI'⟩ : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (41 + 1) t := by
    refine hM_ldp I hI hCL hS4 hP hClean hDraws e hok s0 s t 41 DecRef.x41
      (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 48#64))
      (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 48#64 + 8#64))
      (by decide +kernel) (DecRef.enc_41.trans (words_eq_decRef 41 (.inr ⟨by decide, by decide⟩)).symm)
      rfl (by decide +kernel) (by decide) (by decide) (fun _ h => h) ?_ rfl
      (fun _ => viewAt_noop e 41 _ (fun _ => rfl)) hInv hR
      (havN 41 (by decide) (by decide) (by decide) (by decide)) hcyc conds_off
    rw [hsp, hlo, hhi]
    exact gAt_step e 41 _ (fun _ => rfl)
  exact ⟨hpc, inv_cast (by decide) hI'⟩

theorem hM_42 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 42 s)
    (hR : Ready I hI (real := real) invF words Site 42 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 43 t := by
  have ⟨_, hlo, hhi⟩ := rd_frame_slot hok hInv (by decide) (by decide) 32 (by decide)
    e.g0[22] e.g0[21] (fun i hi => viewAt_4_slot2 e hi)
  have hsp : KitLdpPost.baseVal 31#5 (seeReset s).regs = e.spF := hInv.sp
  have ⟨hpc, hI'⟩ : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (42 + 1) t := by
    refine hM_ldp I hI hCL hS4 hP hClean hDraws e hok s0 s t 42 DecRef.x42
      (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 32#64))
      (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 32#64 + 8#64))
      (by decide +kernel) (DecRef.enc_42.trans (words_eq_decRef 42 (.inr ⟨by decide, by decide⟩)).symm)
      rfl (by decide +kernel) (by decide) (by decide) (fun _ h => h) ?_ rfl
      (fun _ => viewAt_noop e 42 _ (fun _ => rfl)) hInv hR
      (havN 42 (by decide) (by decide) (by decide) (by decide)) hcyc conds_off
    rw [hsp, hlo, hhi]
    exact gAt_step e 42 _ (fun _ => rfl)
  exact ⟨hpc, inv_cast (by decide) hI'⟩

theorem hM_43 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 43 s)
    (hR : Ready I hI (real := real) invF words Site 43 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 44 t := by
  have ⟨_, hlo, hhi⟩ := rd_frame_slot hok hInv (by decide) (by decide) 16 (by decide)
    e.g0[24] e.g0[23] (fun i hi => viewAt_4_slot1 e hi)
  have hsp : KitLdpPost.baseVal 31#5 (seeReset s).regs = e.spF := hInv.sp
  have ⟨hpc, hI'⟩ : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (43 + 1) t := by
    refine hM_ldp I hI hCL hS4 hP hClean hDraws e hok s0 s t 43 DecRef.x43
      (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 16#64))
      (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 16#64 + 8#64))
      (by decide +kernel) (DecRef.enc_43.trans (words_eq_decRef 43 (.inr ⟨by decide, by decide⟩)).symm)
      rfl (by decide +kernel) (by decide) (by decide) (fun _ h => h) ?_ rfl
      (fun _ => viewAt_noop e 43 _ (fun _ => rfl)) hInv hR
      (havN 43 (by decide) (by decide) (by decide) (by decide)) hcyc conds_off
    rw [hsp, hlo, hhi]
    exact gAt_step e 43 _ (fun _ => rfl)
  exact ⟨hpc, inv_cast (by decide) hI'⟩

theorem hM_44 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 44 s)
    (hR : Ready I hI (real := real) invF words Site 44 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 45 t := by
  have ⟨_, hlo, hhi⟩ := rd_frame_slot hok hInv (by decide) (by decide) 0 (by decide)
    e.g0[29] e.g0[30] (fun i hi => by
      rw [show e.spF + BitVec.ofNat 64 0 + BitVec.ofNat 64 i = e.spF + BitVec.ofNat 64 i by bv_omega]
      exact viewAt_4_slot0 e hi)
  have hsp : KitLdpPost.baseVal 31#5 (seeReset s).regs = e.spF := hInv.sp
  have hlo' : rdv 8 (seeReset s) e.spF = e.g0[29] := by simpa using hlo
  have hhi' : rdv 8 (seeReset s) (e.spF + 8#64) = e.g0[30] := by simpa using hhi
  refine hM_ldpPost I hI hCL hS4 hP hClean hDraws e hok s0 s t DecRef.x44
    (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs))
    (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 8#64))
    (by decide +kernel) (DecRef.enc_44.trans (words_eq_decRef 44 (.inr ⟨by decide, by decide⟩)).symm)
    rfl (by decide +kernel) (by decide +kernel) rfl (by decide) (by decide) (fun _ h => h)
    (by
      rw [show DecRef.x44.Rn = 31#5 from rfl, baseVal_sp, hInv.sp,
        show Forms.LoadStore.LdpPost.offset DecRef.x44 = 64#64 by decide +kernel]
      change e.sp - 64#64 + 64#64 = e.sp; bv_omega)
    ?_ (fun _ => viewAt_noop e 44 _ (fun _ => rfl)) hInv hR
    (havN 44 (by decide) (by decide) (by decide) (by decide)) hcyc
  rw [hsp, hlo', hhi']
  exact gAt_step e 44 _ (fun _ => rfl)

theorem hM_45 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 45 s)
    (hR : Ready I hI (real := real) invF words Site 45 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = e.pcAt 46 ∧ Inv e s0 46 t := by
  have ⟨hpc, hI'⟩ := hM_ret I hI hCL hS4 hP hClean hDraws e hok s0 s t 45 (by decide +kernel)
    (by decide +kernel) (fun _ h => h)
    (gAt_noop e 45 (fun _ => rfl)) rfl (fun _ => viewAt_noop e 45 _ (fun _ => rfl))
    hInv hR hav_45 hcyc conds_off
  refine ⟨?_, inv_cast (by decide) hI'⟩
  rw [hpc, hInv.gpr]
  have h30 : (e.gAt 45)[30] = e.g0[30] := by
    have h44 : ∀ v, (e.stepG 44 v)[30] = e.g0[30] := fun v => by
      simp [Ent.stepG]
    rw [Ent.gAt.eq_2]; exact h44 (e.gAt 44)
  rw [h30]; rfl

end StepsDec
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
