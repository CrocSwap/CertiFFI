/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.SiteA
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HS2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HS3
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.LdrRegView

/-!
# `DecRefV2.SiteB`: memory-site proofs & unified `site_all` (D2617 K1)

Proves `Site k (seeReset t)` from `Inv e s0 k t` + `Start` + `BTYPE = 0` for all 15 remaining
memory steps:
- 6 unsigned-offset loads (`5, 10, 21, 27, 31, 32`);
- 2 register-offset loads (`24, 25`);
- 3 unsigned-offset heap stores (`33, 34, 36`);
- 4 epilogue `ldp` restores (`41, 42, 43, 44`);
and combines `SiteA` + `SiteB` into `site_all` for every `k < fastLen` (`46`).
-/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Std.Translate
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
open Push (invF spA_of rdv rdv_eq ldVal pair16_le le_app_lo le_app_hi)
open Push.Ent (le)
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-! ## Abstract `gAt` / `viewAt` Readback Helpers (O(1) kernel unfolding) -/

theorem mapSlot_bound : mapSlot.toNat + 8 ≤ mapLimit := by decide
theorem mapSlot_align : mapSlot.toNat % 8 = 0 := by decide
private theorem dbytes32 : IsaWitness.Forms.Impl.LdstKit.dbytes 32 = 4 := by decide
private theorem dbytes64 : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide

private theorem stepG_untouched_0 (e : Ent) (g : Vector (BitVec 64) 31) :
    ∀ m, m ≠ 25 → m ≠ 39 → (e.stepG m g)[0] = g[0]
  | 0, _, _ | 1, _, _ | 2, _, _ | 3, _, _ | 6, _, _ | 7, _, _ | 12, _, _ | 13, _, _
  | 16, _, _ | 26, _, _ | 29, _, _ | 30, _, _ | 33, _, _ | 34, _, _ | 36, _, _
  | 37, _, _ | 38, _, _ | 40, _, _ => rfl
  | 4, _, _ | 5, _, _ | 8, _, _ | 9, _, _ | 10, _, _ | 11, _, _ | 14, _, _ | 15, _, _
  | 17, _, _ | 18, _, _ | 19, _, _ | 20, _, _ | 21, _, _ | 22, _, _ | 23, _, _
  | 24, _, _ | 27, _, _ | 28, _, _ | 31, _, _ | 32, _, _ | 35, _, _ => by simp [Ent.stepG]
  | 41, _, _ | 42, _, _ | 43, _, _ | 44, _, _ => by simp [Ent.stepG]
  | 25, h, _ => absurd rfl h
  | 39, _, h => absurd rfl h
  | _ + 45, _, _ => rfl

theorem gAt_0_le25 (e : Ent) : ∀ k ≤ 25, (e.gAt k)[0] = e.a
  | 0, _ => rfl
  | k + 1, hk => by
    rw [Ent.gAt.eq_2, stepG_untouched_0 e (e.gAt k) k (by omega) (by omega)]
    exact gAt_0_le25 e k (by omega)

private theorem stepG_25_0 (e : Ent) (g : Vector (BitVec 64) 31) : (e.stepG 25 g)[0] = e.pg := by
  simp [Ent.stepG]

theorem gAt_0_26_39 (e : Ent) : ∀ k, 26 ≤ k → k ≤ 39 → (e.gAt k)[0] = e.pg
  | 26, _, _ => by rw [Ent.gAt.eq_2]; exact stepG_25_0 e (e.gAt 25)
  | k + 1, h1, h2 => by
    by_cases hk : k = 25
    · subst hk; rw [Ent.gAt.eq_2]; exact stepG_25_0 e (e.gAt 25)
    · rw [Ent.gAt.eq_2, stepG_untouched_0 e (e.gAt k) k (by omega) (by omega)]
      exact gAt_0_26_39 e k (by omega) (by omega)

private theorem stepG_untouched_1 (e : Ent) (g : Vector (BitVec 64) 31) :
    ∀ m, m ≠ 22 → (e.stepG m g)[1] = g[1]
  | 0, _ | 1, _ | 2, _ | 3, _ | 6, _ | 7, _ | 12, _ | 13, _ | 16, _ | 26, _ | 29, _
  | 30, _ | 33, _ | 34, _ | 36, _ | 37, _ | 38, _ | 40, _ => rfl
  | 4, _ | 5, _ | 8, _ | 9, _ | 10, _ | 11, _ | 14, _ | 15, _ | 17, _ | 18, _ | 19, _
  | 20, _ | 21, _ | 23, _ | 24, _ | 25, _ | 27, _ | 28, _ | 31, _ | 32, _ | 35, _
  | 39, _ | 41, _ | 42, _ | 43, _ | 44, _ => by simp [Ent.stepG]
  | 22, h => absurd rfl h
  | _ + 45, _ => rfl

theorem gAt_1_23_40 (e : Ent) : ∀ k, 23 ≤ k → k ≤ 40 → (e.gAt k)[1] = e.a
  | 23, _, _ => by rw [Ent.gAt.eq_2]; simp [Ent.stepG]
  | k + 1, h1, h2 => by
    by_cases hk : k = 22
    · subst hk; rw [Ent.gAt.eq_2]; simp [Ent.stepG]
    · rw [Ent.gAt.eq_2, stepG_untouched_1 e (e.gAt k) k (by omega)]
      exact gAt_1_23_40 e k (by omega) (by omega)

theorem gAt_8_21 (e : Ent) : (e.gAt 21)[8] = e.b + mapPage := by
  have h19 : (e.gAt 19)[8] = e.b + mapPage := by rw [Ent.gAt.eq_2]; simp [Ent.stepG]
  have h20 : (e.gAt 20)[8] = (e.gAt 19)[8] := by rw [Ent.gAt.eq_2]; simp [Ent.stepG]
  have h21 : (e.gAt 21)[8] = (e.gAt 20)[8] := by rw [Ent.gAt.eq_2]; simp [Ent.stepG]
  rw [h21, h20, h19]

theorem gAt_8_24 (e : Ent) : (e.gAt 24)[8] = e.l1 := by
  have h22 : (e.gAt 22)[8] = e.l1 := by rw [Ent.gAt.eq_2]; simp [Ent.stepG]
  have h23 : (e.gAt 23)[8] = (e.gAt 22)[8] := by rw [Ent.gAt.eq_2]; simp [Ent.stepG]
  have h24 : (e.gAt 24)[8] = (e.gAt 23)[8] := by rw [Ent.gAt.eq_2]; simp [Ent.stepG]
  rw [h24, h23, h22]

theorem gAt_8_25 (e : Ent) : (e.gAt 25)[8] = e.l2 := by
  rw [Ent.gAt.eq_2]; simp [Ent.stepG]

theorem gAt_9_24 (e : Ent) : (e.gAt 24)[9] = (e.a >>> 26) &&& 0x3ffffffff8#64 := by
  rw [Ent.gAt.eq_2]; simp [Ent.stepG]

theorem gAt_10_25 (e : Ent) : (e.gAt 25)[10] = (e.a >>> 16) &&& 0x1fff#64 := by
  have h21 : (e.gAt 21)[10] = (e.a >>> 16) &&& 0x1fff#64 := by rw [Ent.gAt.eq_2]; simp [Ent.stepG]
  have h22 : (e.gAt 22)[10] = (e.gAt 21)[10] := by rw [Ent.gAt.eq_2]; simp [Ent.stepG]
  have h23 : (e.gAt 23)[10] = (e.gAt 22)[10] := by rw [Ent.gAt.eq_2]; simp [Ent.stepG]
  have h24 : (e.gAt 24)[10] = (e.gAt 23)[10] := by rw [Ent.gAt.eq_2]; simp [Ent.stepG]
  have h25 : (e.gAt 25)[10] = (e.gAt 24)[10] := by rw [Ent.gAt.eq_2]; simp [Ent.stepG]
  rw [h25, h24, h23, h22, h21]

theorem wr_outside {v : BitVec 64 → Option (BitVec 8)} {base q : BitVec 64} {n : Nat}
    {f : Nat → BitVec 8} (h : ∀ j < n, q ≠ base + BitVec.ofNat 64 j) :
    Push.Ent.wr v base n f q = v q := by
  unfold Push.Ent.wr
  split
  · rename_i hlt
    exfalso
    apply h (q - base).toNat hlt
    bv_omega
  · rfl

theorem wr_inside {v : BitVec 64 → Option (BitVec 8)} {base : BitVec 64} {n i : Nat}
    {f : Nat → BitVec 8} (hi : i < n) (hn : n < 2 ^ 64) :
    Push.Ent.wr v base n f (base + BitVec.ofNat 64 i) = some (f i) := by
  unfold Push.Ent.wr
  have hsub : (base + BitVec.ofNat 64 i - base).toNat = i := by
    have : base + BitVec.ofNat 64 i - base = BitVec.ofNat 64 i := by bv_omega
    rw [this, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), hsub]

private theorem stepView_frame_untouched {e : Ent} (hok : e.Ok) {off : Nat} (hoff : off < 64)
    (v : BitVec 64 → Option (BitVec 8)) :
    ∀ m, 4 ≤ m → m ≤ 44 →
      e.stepView m v (e.spF + BitVec.ofNat 64 off) = v (e.spF + BitVec.ofNat 64 off)
  | 33, _, _ => wr_outside fun j hj => hok.frameDisjPg24 off hoff j hj
  | 34, _, _ => wr_outside fun j hj => hok.frameDisjObj off hoff j hj
  | 36, _, _ => wr_outside fun j hj => hok.frameDisjPg16 off hoff j hj
  | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ | 9, _, _ | 10, _, _ | 11, _, _
  | 12, _, _ | 13, _, _ | 14, _, _ | 15, _, _ | 16, _, _ | 17, _, _ | 18, _, _ | 19, _, _
  | 20, _, _ | 21, _, _ | 22, _, _ | 23, _, _ | 24, _, _ | 25, _, _ | 26, _, _ | 27, _, _
  | 28, _, _ | 29, _, _ | 30, _, _ | 31, _, _ | 32, _, _ | 35, _, _ | 37, _, _ | 38, _, _
  | 39, _, _ | 40, _, _ | 41, _, _ | 42, _, _ | 43, _, _ | 44, _, _ => rfl
  | 0, h, _ | 1, h, _ | 2, h, _ | 3, h, _ => by omega
  | _ + 45, _, h => by omega

private theorem viewAt_frame_eq4 {e : Ent} (hok : e.Ok) {off : Nat} (hoff : off < 64) :
    ∀ k, 4 ≤ k → k ≤ 44 →
      e.viewAt k (e.spF + BitVec.ofNat 64 off) = e.viewAt 4 (e.spF + BitVec.ofNat 64 off)
  | 4, _, _ => rfl
  | k + 1, h1, h2 => by
    by_cases hk : k = 3
    · subst hk; rfl
    · rw [Ent.viewAt.eq_2, stepView_frame_untouched hok hoff (e.viewAt k) k (by omega) (by omega)]
      exact viewAt_frame_eq4 hok hoff k (by omega) (by omega)

private theorem frame_slot_disj (base : BitVec 64) {a b : Nat} (ha : a < 64) (hb : b < 64)
    (hne : a ≠ b) : base + BitVec.ofNat 64 a ≠ base + BitVec.ofNat 64 b := by
  intro heq
  have : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by bv_omega
  have h2 := congrArg BitVec.toNat this
  simp only [BitVec.toNat_ofNat] at h2
  omega

theorem viewAt_4_slot3 (e : Ent) {i : Nat} (hi : i < 16) :
    e.viewAt 4 (e.spF + 48#64 + BitVec.ofNat 64 i) = some (le (e.g0[19] ++ e.g0[20]) i) := by
  rw [Ent.viewAt.eq_2]; exact wr_inside hi (by omega)

theorem viewAt_4_slot2 (e : Ent) {i : Nat} (hi : i < 16) :
    e.viewAt 4 (e.spF + 32#64 + BitVec.ofNat 64 i) = some (le (e.g0[21] ++ e.g0[22]) i) := by
  have h1 : e.spF + 32#64 + BitVec.ofNat 64 i = e.spF + BitVec.ofNat 64 (32 + i) := by bv_omega
  rw [Ent.viewAt.eq_2, show e.stepView 3 (e.viewAt 3) (e.spF + 32#64 + BitVec.ofNat 64 i) =
      e.viewAt 3 (e.spF + 32#64 + BitVec.ofNat 64 i) from wr_outside fun j hj => by
    rw [h1, show e.spF + 48#64 + BitVec.ofNat 64 j = e.spF + BitVec.ofNat 64 (48 + j) by bv_omega]
    exact frame_slot_disj e.spF (by omega) (by omega) (by omega)]
  rw [Ent.viewAt.eq_2]; exact wr_inside hi (by omega)

theorem viewAt_4_slot1 (e : Ent) {i : Nat} (hi : i < 16) :
    e.viewAt 4 (e.spF + 16#64 + BitVec.ofNat 64 i) = some (le (e.g0[23] ++ e.g0[24]) i) := by
  have h1 : e.spF + 16#64 + BitVec.ofNat 64 i = e.spF + BitVec.ofNat 64 (16 + i) := by bv_omega
  rw [Ent.viewAt.eq_2, show e.stepView 3 (e.viewAt 3) (e.spF + 16#64 + BitVec.ofNat 64 i) =
      e.viewAt 3 (e.spF + 16#64 + BitVec.ofNat 64 i) from wr_outside fun j hj => by
    rw [h1, show e.spF + 48#64 + BitVec.ofNat 64 j = e.spF + BitVec.ofNat 64 (48 + j) by bv_omega]
    exact frame_slot_disj e.spF (by omega) (by omega) (by omega)]
  rw [Ent.viewAt.eq_2, show e.stepView 2 (e.viewAt 2) (e.spF + 16#64 + BitVec.ofNat 64 i) =
      e.viewAt 2 (e.spF + 16#64 + BitVec.ofNat 64 i) from wr_outside fun j hj => by
    rw [h1, show e.spF + 32#64 + BitVec.ofNat 64 j = e.spF + BitVec.ofNat 64 (32 + j) by bv_omega]
    exact frame_slot_disj e.spF (by omega) (by omega) (by omega)]
  rw [Ent.viewAt.eq_2]; exact wr_inside hi (by omega)

theorem viewAt_4_slot0 (e : Ent) {i : Nat} (hi : i < 16) :
    e.viewAt 4 (e.spF + BitVec.ofNat 64 i) = some (le (e.g0[30] ++ e.g0[29]) i) := by
  rw [Ent.viewAt.eq_2, show e.stepView 3 (e.viewAt 3) (e.spF + BitVec.ofNat 64 i) =
      e.viewAt 3 (e.spF + BitVec.ofNat 64 i) from wr_outside fun j hj => by
    rw [show e.spF + 48#64 + BitVec.ofNat 64 j = e.spF + BitVec.ofNat 64 (48 + j) by bv_omega]
    exact frame_slot_disj e.spF (by omega) (by omega) (by omega)]
  rw [Ent.viewAt.eq_2, show e.stepView 2 (e.viewAt 2) (e.spF + BitVec.ofNat 64 i) =
      e.viewAt 2 (e.spF + BitVec.ofNat 64 i) from wr_outside fun j hj => by
    rw [show e.spF + 32#64 + BitVec.ofNat 64 j = e.spF + BitVec.ofNat 64 (32 + j) by bv_omega]
    exact frame_slot_disj e.spF (by omega) (by omega) (by omega)]
  rw [Ent.viewAt.eq_2, show e.stepView 1 (e.viewAt 1) (e.spF + BitVec.ofNat 64 i) =
      e.viewAt 1 (e.spF + BitVec.ofNat 64 i) from wr_outside fun j hj => by
    rw [show e.spF + 16#64 + BitVec.ofNat 64 j = e.spF + BitVec.ofNat 64 (16 + j) by bv_omega]
    exact frame_slot_disj e.spF (by omega) (by omega) (by omega)]
  rw [Ent.viewAt.eq_2]; exact wr_inside hi (by omega)

section SiteB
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
include hCL hS4

/-! ## Generic Load/Store Site Helpers -/

omit hCL hS4 in
private theorem base_gpr {e : Ent} {s0 t : State} {k : Nat} (hInv : Inv e s0 k t)
    (Rn : BitVec 5) (n : Nat) (hn : Rn.toNat = n) (hRn : n < 31) :
    KitLdpPost.baseVal Rn (seeReset t).regs = (e.gAt k)[n]'hRn := by
  unfold KitLdpPost.baseVal
  have hne : n ≠ 31 := by omega
  simp only [IsaWitness.Forms.Impl.Forms.AddSubShift.rd64,
    show (seeReset t).regs.gpr = t.regs.gpr from rfl, hInv.gpr, hn, hne, ↓reduceIte,
    Vector.getElem?_eq_getElem hRn, Option.getD_some]

private theorem siteLd32_of {e : Ent} {s0 t : State} {k : Nat} (hInv : Inv e s0 k t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words k) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2)
    (Rn : BitVec 5) (hRn : Rn.toNat ≠ 31) (off va : BitVec 64) (val : BitVec 32)
    (hva : KitLdpPost.baseVal Rn (seeReset t).regs + off = va)
    (hlo : va.toNat + 4 ≤ 2 ^ 55) (hal : va.toNat % 4 = 0)
    (hmem : (va, 4) ∈ e.loads) (hrd : e.Reads k va val) :
    siteLd k IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmU.form.seeIndex 32 Rn off (seeReset t) := by
  have hbytes : ∀ i < 4, el0ReadByte? (seeReset t) (va + BitVec.ofNat 64 i) = some (le val i) := by
    intro i hi
    have hu : KitMem.Untagged (va + BitVec.ofNat 64 i) := by unfold KitMem.Untagged; bv_omega
    rw [hInv.view _ hu]
    exact hrd i hi
  refine ⟨Step.siteLoadUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) (words k) _ 32 Rn off
    B.H hbt hInv.rdd (fun h => absurd h hRn) (by rw [dbytes32]; decide)
    (fun i hi => by rw [hva, hbytes i (by rw [dbytes32] at hi; exact hi)]; rfl)
    (fun i hi => by rw [hva]; exact hInv.nl (va, 4) hmem i (by rw [dbytes32] at hi; exact hi))
    (by rw [hva, dbytes32]; bv_omega), ?_⟩
  show loadBindsB (words k) _ 32 32 false Rn off (ldVal 4 Rn off (seeReset t)) (seeReset t)
  have hld : ldVal 4 Rn off (seeReset t) = val.zeroExtend 64 := by
    unfold ldVal
    rw [hva, rdv_eq (n := 4) (v := val) hbytes]
  rw [hld]
  have hal' : IsaWitness.Std.Mem.Store.isAligned (KitLdpPost.baseVal Rn (seeReset t).regs + off) 4 = true := by
    rw [hva]; unfold IsaWitness.Std.Mem.Store.isAligned; simp only [beq_iff_eq]; omega
  exact loadBindsB_of_view_w (inv := invF) hCL hS4 B.H hInv.rdd (words k) _ Rn off val hal'
    (fun i hi => by rw [hva]; exact hbytes i hi)

private theorem siteLd64_of {e : Ent} {s0 t : State} {k : Nat} (hInv : Inv e s0 k t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words k) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2)
    (Rn : BitVec 5) (hRn : Rn.toNat ≠ 31) (off va : BitVec 64) (val : BitVec 64)
    (hva : KitLdpPost.baseVal Rn (seeReset t).regs + off = va)
    (hlo : va.toNat + 8 ≤ 2 ^ 55) (hal : va.toNat % 8 = 0)
    (hmem : (va, 8) ∈ e.loads) (hrd : e.Reads k va val) :
    siteLd k IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmU.form.seeIndex 64 Rn off (seeReset t) := by
  have hbytes : ∀ i < 8, el0ReadByte? (seeReset t) (va + BitVec.ofNat 64 i) = some (le val i) := by
    intro i hi
    have hu : KitMem.Untagged (va + BitVec.ofNat 64 i) := by unfold KitMem.Untagged; bv_omega
    rw [hInv.view _ hu]
    exact hrd i hi
  refine ⟨Step.siteLoadUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) (words k) _ 64 Rn off
    B.H hbt hInv.rdd (fun h => absurd h hRn) (by rw [dbytes64]; decide)
    (fun i hi => by rw [hva, hbytes i (by rw [dbytes64] at hi; exact hi)]; rfl)
    (fun i hi => by rw [hva]; exact hInv.nl (va, 8) hmem i (by rw [dbytes64] at hi; exact hi))
    (by rw [hva, dbytes64]; bv_omega), ?_⟩
  show loadBindsB (words k) _ 64 64 false Rn off (ldVal 8 Rn off (seeReset t)) (seeReset t)
  have hld : ldVal 8 Rn off (seeReset t) = val := by
    unfold ldVal
    rw [hva, rdv_eq (v := val) hbytes]
    rfl
  rw [hld]
  have hal' : IsaWitness.Std.Mem.Store.isAligned (KitLdpPost.baseVal Rn (seeReset t).regs + off) 8 = true := by
    rw [hva]; unfold IsaWitness.Std.Mem.Store.isAligned; simp only [beq_iff_eq]; omega
  exact loadBindsB_of_view (inv := invF) hCL hS4 B.H hInv.rdd (words k) _ Rn off val hal'
    (fun i hi => by rw [hva]; exact hbytes i hi)

private theorem siteLdR64_of {e : Ent} {s0 t : State} {k : Nat} (hInv : Inv e s0 k t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words k) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2)
    (Rn Rm : BitVec 5) (hRn : Rn.toNat ≠ 31) (hRm : Rm.toNat ≠ 31) (sh : Nat) (va val : BitVec 64)
    (hva : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn (seeReset t).regs +
      Step.KitLoadReg.regOff Rm (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) sh
        (seeReset t).regs = va)
    (hlo : va.toNat + 8 ≤ 2 ^ 55) (hal : va.toNat % 8 = 0)
    (hmem : (va, 8) ∈ e.loads) (hrd : e.Reads k va val) :
    siteLdR k Rn Rm sh (seeReset t) := by
  have hbytes : ∀ i < 8, el0ReadByte? (seeReset t) (va + BitVec.ofNat 64 i) = some (le val i) := by
    intro i hi
    have hu : KitMem.Untagged (va + BitVec.ofNat 64 i) := by unfold KitMem.Untagged; bv_omega
    rw [hInv.view _ hu]
    exact hrd i hi
  refine ⟨Step.siteLoadR_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) (words k) _ 64 Rn Rm
    (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) sh hRn hRm B.H hbt hInv.rdd
    (by rw [dbytes64]; decide)
    (fun i hi => by rw [hva, hbytes i (by rw [dbytes64] at hi; exact hi)]; rfl)
    (fun i hi => by rw [hva]; exact hInv.nl (va, 8) hmem i (by rw [dbytes64] at hi; exact hi))
    (by rw [hva, dbytes64]; bv_omega), ?_⟩
  show Step.loadBindsR (words k) _ 64 64 false Rn Rm _ sh (ldValR Rn Rm sh (seeReset t)) (seeReset t)
  have hld : ldValR Rn Rm sh (seeReset t) = val := by
    unfold ldValR
    rw [hva, rdv_eq (v := val) hbytes]
    rfl
  rw [hld]
  have hal' : IsaWitness.Std.Mem.Store.isAligned
      (IsaWitness.Std.Forms.AddSubShift.rd64 Rn (seeReset t).regs +
        Step.KitLoadReg.regOff Rm (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) sh
          (seeReset t).regs) 8 = true := by
    rw [show IsaWitness.Std.Forms.AddSubShift.rd64 Rn (seeReset t).regs +
        Step.KitLoadReg.regOff Rm (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) sh
          (seeReset t).regs = va from hva]
    unfold IsaWitness.Std.Mem.Store.isAligned; simp only [beq_iff_eq]; omega
  exact Step.loadBindsR_of_view (inv := invF) hCL hS4 B.H hInv.rdd (words k) _ Rn Rm _ sh val hal'
    (fun i hi => by
      rw [show IsaWitness.Std.Forms.AddSubShift.rd64 Rn (seeReset t).regs +
          Step.KitLoadReg.regOff Rm (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) sh
            (seeReset t).regs = va from hva]
      exact hbytes i hi)

/-! ## The 6 Unsigned-Offset Load Sites (`5, 10, 21, 27, 31, 32`) -/

theorem site_5 (e : Ent) (hok : e.Ok) (s0 t : State) (hInv : Inv e s0 5 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 5) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 5 (seeReset t) := by
  have haAl := hok.aAl; have haLo := hok.aLo
  exact siteLd32_of hCL hS4 hInv B hbt 0#5 (by decide) 0#64 e.a 1#32
    (by rw [base_gpr hInv 0#5 0 rfl (by omega), gAt_0_le25 e 5 (by omega), BitVec.add_zero])
    (by omega) (by omega)
    (by simp [Ent.loads]) hok.rcR

theorem site_10 (e : Ent) (hok : e.Ok) (s0 t : State) (hInv : Inv e s0 10 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 10) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 10 (seeReset t) := by
  have haAl := hok.aAl; have haLo := hok.aLo
  exact siteLd32_of hCL hS4 hInv B hbt 0#5 (by decide) 4#64 (e.a + 4#64) e.hi
    (by rw [base_gpr hInv 0#5 0 rfl (by omega), gAt_0_le25 e 10 (by omega)])
    (by bv_omega) (by bv_omega)
    (by simp [Ent.loads]) hok.hiR

theorem site_21 (e : Ent) (hok : e.Ok) (s0 t : State) (hInv : Inv e s0 21 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 21) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 21 (seeReset t) := by
  have hbAl := hok.bAl; have hbLo := hok.bLo
  have hmB := mapSlot_bound; have hmA := mapSlot_align
  exact siteLd64_of hCL hS4 hInv B hbt 8#5 (by decide)
    (mapSlot - mapPage) (e.b + mapSlot) e.l1
    (by rw [base_gpr hInv 8#5 8 rfl (by omega), gAt_8_21]; bv_omega)
    (by bv_omega) (by bv_omega)
    (by simp [Ent.loads]) hok.mapR

theorem site_27 (e : Ent) (hok : e.Ok) (s0 t : State) (hInv : Inv e s0 27 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 27) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 27 (seeReset t) := by
  have hpgAl := hok.pgAl; have hpgLo := hok.pgLo
  exact siteLd64_of hCL hS4 hInv B hbt 0#5 (by decide) 0#64 e.pg e.own
    (by rw [base_gpr hInv 0#5 0 rfl (by omega), gAt_0_26_39 e 27 (by omega) (by omega), BitVec.add_zero])
    (by omega) (by omega)
    (by simp [Ent.loads]) hok.ownR

theorem site_31 (e : Ent) (hok : e.Ok) (s0 t : State) (hInv : Inv e s0 31 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 31) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 31 (seeReset t) := by
  have hpgAl := hok.pgAl; have hpgLo := hok.pgLo
  exact siteLd64_of hCL hS4 hInv B hbt 0#5 (by decide)
    24#64 (e.pg + 24#64) e.head
    (by rw [base_gpr hInv 0#5 0 rfl (by omega), gAt_0_26_39 e 31 (by omega) (by omega)])
    (by bv_omega) (by bv_omega)
    (by simp [Ent.loads]) hok.headR

theorem site_32 (e : Ent) (hok : e.Ok) (s0 t : State) (hInv : Inv e s0 32 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 32) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 32 (seeReset t) := by
  have hpgAl := hok.pgAl; have hpgLo := hok.pgLo
  exact siteLd32_of hCL hS4 hInv B hbt 0#5 (by decide)
    16#64 (e.pg + 16#64) e.used
    (by rw [base_gpr hInv 0#5 0 rfl (by omega), gAt_0_26_39 e 32 (by omega) (by omega)])
    (by bv_omega) (by bv_omega)
    (by simp [Ent.loads]) hok.usedR

/-! ## The 2 Register-Offset Load Sites (`24, 25`) -/

omit hCL hS4 in
private theorem uxtx_regValue0 (x : BitVec 64) :
    IsaWitness.Std.Forms.AddSubExtend.regValue ExtendType.ExtendType_UXTX 0 x = x := by
  change BitVec.zeroExtend 64 (BitVec.extractLsb 63 0 x ++ 0#0) = x
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

omit hCL hS4 in
private theorem uxtx_regValue3 (x : BitVec 64) :
    IsaWitness.Std.Forms.AddSubExtend.regValue ExtendType.ExtendType_UXTX 3 x = x <<< 3 := by
  change BitVec.zeroExtend 64 (BitVec.extractLsb 60 0 x ++ 0#3) = x <<< 3
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  by_cases h3 : i < 3
  · simp [h3]
  · simp [h3]; intro _; omega

omit hCL hS4 in
theorem regOff_uxtx0 (Rm : BitVec 5) (hRm : Rm.toNat ≠ 31) (r : ArmFull.Regs) :
    Step.KitLoadReg.regOff Rm (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) 0 r =
      r.gpr[Rm.toNat]'(by omega) := by
  have hlt : Rm.toNat < 31 := by omega
  have hkind : IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3 = ExtendType.ExtendType_UXTX := rfl
  rw [Step.KitLoadReg.regOff, hkind, uxtx_regValue0]
  simp only [IsaWitness.Std.Forms.AddSubShift.rd64, hRm, ↓reduceIte,
    Vector.getElem?_eq_getElem hlt, Option.getD_some]

omit hCL hS4 in
theorem regOff_uxtx3 (Rm : BitVec 5) (hRm : Rm.toNat ≠ 31) (r : ArmFull.Regs) :
    Step.KitLoadReg.regOff Rm (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) 3 r =
      (r.gpr[Rm.toNat]'(by omega)) <<< 3 := by
  have hlt : Rm.toNat < 31 := by omega
  have hkind : IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3 = ExtendType.ExtendType_UXTX := rfl
  rw [Step.KitLoadReg.regOff, hkind, uxtx_regValue3]
  simp only [IsaWitness.Std.Forms.AddSubShift.rd64, hRm, ↓reduceIte,
    Vector.getElem?_eq_getElem hlt, Option.getD_some]

theorem site_24 (e : Ent) (hok : e.Ok) (s0 t : State) (hInv : Inv e s0 24 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 24) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 24 (seeReset t) := by
  have hl1Al := hok.l1Al; have hl1Lo := hok.l1Lo
  refine siteLdR64_of hCL hS4 hInv B hbt 8#5 9#5 (by decide) (by decide)
    0 e.l1Slot e.l2 ?_ hl1Lo hl1Al (by simp [Ent.loads]) hok.l1R
  rw [regOff_uxtx0 9#5 (by decide)]
  have h8 : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 8#5 (seeReset t).regs = (e.gAt 24)[8] := by
    simp only [IsaWitness.Forms.Impl.Forms.AddSubShift.rd64,
      show (seeReset t).regs.gpr = t.regs.gpr from rfl, hInv.gpr]; rfl
  have h9 : (seeReset t).regs.gpr[(9#5 : BitVec 5).toNat]'(by decide) = (e.gAt 24)[9] := by
    rw [show (seeReset t).regs.gpr = t.regs.gpr from rfl, hInv.gpr]; rfl
  rw [h8, h9, gAt_8_24, gAt_9_24]

theorem site_25 (e : Ent) (hok : e.Ok) (s0 t : State) (hInv : Inv e s0 25 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 25) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 25 (seeReset t) := by
  have hl2Al := hok.l2Al; have hl2Lo := hok.l2Lo
  refine siteLdR64_of hCL hS4 hInv B hbt 8#5 10#5 (by decide) (by decide)
    3 e.l2Slot e.pg ?_ hl2Lo hl2Al (by simp [Ent.loads]) hok.l2R
  rw [regOff_uxtx3 10#5 (by decide)]
  have h8 : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 8#5 (seeReset t).regs = (e.gAt 25)[8] := by
    simp only [IsaWitness.Forms.Impl.Forms.AddSubShift.rd64,
      show (seeReset t).regs.gpr = t.regs.gpr from rfl, hInv.gpr]; rfl
  have h10 : (seeReset t).regs.gpr[(10#5 : BitVec 5).toNat]'(by decide) = (e.gAt 25)[10] := by
    rw [show (seeReset t).regs.gpr = t.regs.gpr from rfl, hInv.gpr]; rfl
  rw [h8, h10, gAt_8_25, gAt_10_25]

/-! ## The 3 Unsigned-Offset Heap Store Sites (`33, 34, 36`) -/

theorem site_33 (e : Ent) (hok : e.Ok) (s0 t : State) (hInv : Inv e s0 33 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 33) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 33 (seeReset t) := by
  have hpgAl := hok.pgAl; have hpgLo := hok.pgLo
  have hva : KitStore.storeVAB 0#5 24#64 (seeReset t).regs = e.pg + 24#64 := by
    unfold KitStore.storeVAB
    rw [base_gpr hInv 0#5 0 rfl (by omega), gAt_0_26_39 e 33 (by omega) (by omega)]
  refine Step.siteStoreUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) (words 33) _ 64 0#5
    24#64 B.H hbt hInv.rdd (fun h => absurd h (by decide)) (fun i hi => ?_) ?_
    (by rw [dbytes64]; decide) ?_
  · rw [hva]
    exact hInv.wr (e.pg + 24#64, 8) (by simp [Ent.stores]) i (by rw [dbytes64] at hi; exact hi)
  · rw [hva, dbytes64]; unfold IsaWitness.Std.Mem.Store.isAligned; simp only [beq_iff_eq]; bv_omega
  · rw [hva, dbytes64]; bv_omega

theorem site_34 (e : Ent) (hok : e.Ok) (s0 t : State) (hInv : Inv e s0 34 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 34) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 34 (seeReset t) := by
  have haAl := hok.aAl; have haLo := hok.aLo
  have hva : KitStore.storeVAB 1#5 0#64 (seeReset t).regs = e.a := by
    unfold KitStore.storeVAB
    rw [base_gpr hInv 1#5 1 rfl (by omega), gAt_1_23_40 e 34 (by omega) (by omega), BitVec.add_zero]
  refine Step.siteStoreUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) (words 34) _ 64 1#5
    0#64 B.H hbt hInv.rdd (fun h => absurd h (by decide)) (fun i hi => ?_) ?_
    (by rw [dbytes64]; decide) ?_
  · rw [hva]
    exact hInv.wr (e.a, 8) (by simp [Ent.stores]) i (by rw [dbytes64] at hi; exact hi)
  · rw [hva, dbytes64]; unfold IsaWitness.Std.Mem.Store.isAligned; simp only [beq_iff_eq]; omega
  · rw [hva, dbytes64]; omega

theorem site_36 (e : Ent) (hok : e.Ok) (s0 t : State) (hInv : Inv e s0 36 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 36) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 36 (seeReset t) := by
  have hpgAl := hok.pgAl; have hpgLo := hok.pgLo
  have hva : KitStore.storeVAB 0#5 16#64 (seeReset t).regs = e.pg + 16#64 := by
    unfold KitStore.storeVAB
    rw [base_gpr hInv 0#5 0 rfl (by omega), gAt_0_26_39 e 36 (by omega) (by omega)]
  refine Step.siteStoreUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) (words 36) _ 32 0#5
    16#64 B.H hbt hInv.rdd (fun h => absurd h (by decide)) (fun i hi => ?_) ?_
    (by rw [dbytes32]; decide) ?_
  · rw [hva]
    exact hInv.wr (e.pg + 16#64, 4) (by simp [Ent.stores]) i (by rw [dbytes32] at hi; exact hi)
  · rw [hva, dbytes32]; unfold IsaWitness.Std.Mem.Store.isAligned; simp only [beq_iff_eq]; bv_omega
  · rw [hva, dbytes32]; bv_omega

/-! ## The 4 Epilogue `ldp` Restore Sites (`41, 42, 43, 44`) -/

omit hCL hS4 in
theorem rd_frame_slot {e : Ent} (hok : e.Ok) {s0 t : State} {k : Nat}
    (hInv : Inv e s0 k t) (hk1 : 4 ≤ k) (hk2 : k ≤ 44)
    (off : Nat) (hoff : off + 16 ≤ 64) (lo hi : BitVec 64)
    (h4 : ∀ i < 16, e.viewAt 4 (e.spF + BitVec.ofNat 64 off + BitVec.ofNat 64 i) =
      some (le (hi ++ lo) i)) :
    (∀ i < 16, el0ReadByte? (seeReset t) (e.spF + BitVec.ofNat 64 off + BitVec.ofNat 64 i) =
      some (le (hi ++ lo) i)) ∧
    rdv 8 (seeReset t) (e.spF + BitVec.ofNat 64 off) = lo ∧
    rdv 8 (seeReset t) (e.spF + BitVec.ofNat 64 off + 8#64) = hi := by
  have hspLo := hok.spLo
  have hbytes : ∀ i < 16, el0ReadByte? (seeReset t) (e.spF + BitVec.ofNat 64 off + BitVec.ofNat 64 i) =
      some (le (hi ++ lo) i) := by
    intro i hi16
    have hadd : e.spF + BitVec.ofNat 64 off + BitVec.ofNat 64 i = e.spF + BitVec.ofNat 64 (off + i) := by
      bv_omega
    have hu : KitMem.Untagged (e.spF + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
      unfold KitMem.Untagged Ent.spF; bv_omega
    rw [hInv.view _ hu, hadd, viewAt_frame_eq4 hok (by omega) k hk1 hk2, ← hadd]
    exact h4 i hi16
  refine ⟨hbytes, ?_, ?_⟩
  · exact rdv_eq (n := 8) (v := lo) fun j hj => by
      rw [hbytes j (by omega), le_app_lo hi lo j hj]
  · exact rdv_eq (n := 8) (v := hi) fun j hj => by
      have ha : e.spF + BitVec.ofNat 64 off + 8#64 + BitVec.ofNat 64 j =
          e.spF + BitVec.ofNat 64 off + BitVec.ofNat 64 (8 + j) := by bv_omega
      rw [ha, hbytes (8 + j) (by omega), le_app_hi hi lo j hj]

omit hCL hS4 in
private theorem base31_mid {e : Ent} {s0 t : State} {k : Nat}
    (hInv : Inv e s0 k t) (hk1 : 1 ≤ k) (hk2 : k ≤ 44) :
    KitLdpPost.baseVal 31#5 (seeReset t).regs = e.spF :=
  sp_mid hInv hk1 hk2

theorem site_41 (e : Ent) (hok : e.Ok) (s0 t : State) (hInv : Inv e s0 41 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 41) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 41 (seeReset t) := by
  have hspLo := hok.spLo
  obtain ⟨hbytes, hlo, hhi⟩ := rd_frame_slot hok hInv (by omega) (by omega) 48 (by omega)
    e.g0[20] e.g0[19] (fun i hi => viewAt_4_slot3 e hi)
  show siteLdpB (words 41) DecRef.x41
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs + 48#64))
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs + 48#64 + 8#64)) (seeReset t)
  rw [base31_mid hInv (by omega) (by omega), hlo, hhi]
  have hoff : KitLdpPost.baseVal DecRef.x41.Rn (seeReset t).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset DecRef.x41 = e.spF + 48#64 := by
    rw [show DecRef.x41.Rn = 31#5 from rfl, base31_mid hInv (by omega) (by omega),
      show IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset DecRef.x41 = 48#64 by decide]
  refine siteLdpB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) DecRef.x41 e.g0[20] e.g0[19]
    (words 41) B.H hbt (fun _ => spA_mid hok hInv (by omega) (by omega))
    ⟨hInv.rdd, fun i hi => by rw [hoff, pair16_le]; exact hbytes i hi,
     fun i hi => by rw [hoff]; exact hInv.nl (e.spF + 48#64, 16) (by simp [Ent.loads]) i hi,
     by rw [hoff]; unfold Ent.spF; bv_omega⟩

theorem site_42 (e : Ent) (hok : e.Ok) (s0 t : State) (hInv : Inv e s0 42 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 42) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 42 (seeReset t) := by
  have hspLo := hok.spLo
  obtain ⟨hbytes, hlo, hhi⟩ := rd_frame_slot hok hInv (by omega) (by omega) 32 (by omega)
    e.g0[22] e.g0[21] (fun i hi => viewAt_4_slot2 e hi)
  show siteLdpB (words 42) DecRef.x42
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs + 32#64))
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs + 32#64 + 8#64)) (seeReset t)
  rw [base31_mid hInv (by omega) (by omega), hlo, hhi]
  have hoff : KitLdpPost.baseVal DecRef.x42.Rn (seeReset t).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset DecRef.x42 = e.spF + 32#64 := by
    rw [show DecRef.x42.Rn = 31#5 from rfl, base31_mid hInv (by omega) (by omega),
      show IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset DecRef.x42 = 32#64 by decide]
  refine siteLdpB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) DecRef.x42 e.g0[22] e.g0[21]
    (words 42) B.H hbt (fun _ => spA_mid hok hInv (by omega) (by omega))
    ⟨hInv.rdd, fun i hi => by rw [hoff, pair16_le]; exact hbytes i hi,
     fun i hi => by rw [hoff]; exact hInv.nl (e.spF + 32#64, 16) (by simp [Ent.loads]) i hi,
     by rw [hoff]; unfold Ent.spF; bv_omega⟩

theorem site_43 (e : Ent) (hok : e.Ok) (s0 t : State) (hInv : Inv e s0 43 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 43) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 43 (seeReset t) := by
  have hspLo := hok.spLo
  obtain ⟨hbytes, hlo, hhi⟩ := rd_frame_slot hok hInv (by omega) (by omega) 16 (by omega)
    e.g0[24] e.g0[23] (fun i hi => viewAt_4_slot1 e hi)
  show siteLdpB (words 43) DecRef.x43
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs + 16#64))
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs + 16#64 + 8#64)) (seeReset t)
  rw [base31_mid hInv (by omega) (by omega), hlo, hhi]
  have hoff : KitLdpPost.baseVal DecRef.x43.Rn (seeReset t).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset DecRef.x43 = e.spF + 16#64 := by
    rw [show DecRef.x43.Rn = 31#5 from rfl, base31_mid hInv (by omega) (by omega),
      show IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset DecRef.x43 = 16#64 by decide]
  refine siteLdpB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) DecRef.x43 e.g0[24] e.g0[23]
    (words 43) B.H hbt (fun _ => spA_mid hok hInv (by omega) (by omega))
    ⟨hInv.rdd, fun i hi => by rw [hoff, pair16_le]; exact hbytes i hi,
     fun i hi => by rw [hoff]; exact hInv.nl (e.spF + 16#64, 16) (by simp [Ent.loads]) i hi,
     by rw [hoff]; unfold Ent.spF; bv_omega⟩

theorem site_44 (e : Ent) (hok : e.Ok) (s0 t : State) (hInv : Inv e s0 44 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 44) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 44 (seeReset t) := by
  have hspLo := hok.spLo
  obtain ⟨hbytes, hlo, hhi⟩ := rd_frame_slot hok hInv (by omega) (by omega) 0 (by omega)
    e.g0[29] e.g0[30] (fun i hi => by simpa using viewAt_4_slot0 e hi)
  show siteLdpPost (words 44) DecRef.x44
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs))
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs + 8#64)) (seeReset t)
  rw [base31_mid hInv (by omega) (by omega)]
  have hlo' : rdv 8 (seeReset t) e.spF = e.g0[29] := by simpa using hlo
  have hhi' : rdv 8 (seeReset t) (e.spF + 8#64) = e.g0[30] := by simpa using hhi
  rw [hlo', hhi']
  have hb : KitLdpPost.baseVal DecRef.x44.Rn (seeReset t).regs = e.spF :=
    base31_mid hInv (by omega) (by omega)
  refine siteLdpPost_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) DecRef.x44 e.g0[29] e.g0[30]
    (words 44) B.H hbt (fun _ => spA_mid hok hInv (by omega) (by omega))
    ⟨hInv.rdd, fun i hi => by rw [hb, pair16_le]; simpa using hbytes i hi,
     fun i hi => by rw [hb]; exact hInv.nl (e.spF, 16) (by simp [Ent.loads]) i hi,
     by rw [hb]; unfold Ent.spF; bv_omega⟩

/-! ## Unified `site_all` for all 46 steps -/

/-- Every trace step `k < fastLen` (`46`) satisfies `Site k (seeReset t)` under `Inv e s0 k t`,
`Start`, and `BTYPE = 0`. -/
theorem site_all (e : Ent) (hok : e.Ok) (hro : e.RetOk) (s0 t : State) :
    ∀ k < fastLen, Inv e s0 k t →
      ∀ {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State},
        Start real invF t c acc (words k) sF → (seeReset t).regs.PSTATE.BTYPE = 0#2 →
        Site k (seeReset t)
  | 0,  _, hInv, _, _, _, B, hbt => site_0  hCL hS4 e hok s0 t hInv B hbt
  | 1,  _, hInv, _, _, _, B, hbt => site_1  hCL hS4 e hok s0 t hInv B hbt
  | 2,  _, hInv, _, _, _, B, hbt => site_2  hCL hS4 e hok s0 t hInv B hbt
  | 3,  _, hInv, _, _, _, B, hbt => site_3  hCL hS4 e hok s0 t hInv B hbt
  | 4,  _, _,    _, _, _, B, hbt => site_reg hCL hS4 4 rfl t B hbt
  | 5,  _, hInv, _, _, _, B, hbt => site_5  hCL hS4 e hok s0 t hInv B hbt
  | 6,  _, _,    _, _, _, B, hbt => site_reg hCL hS4 6 rfl t B hbt
  | 7,  _, _,    _, _, _, B, hbt => site_bcond hCL hS4 7 rfl t B hbt
  | 8,  _, _,    _, _, _, B, hbt => site_reg hCL hS4 8 rfl t B hbt
  | 9,  _, _,    _, _, _, B, hbt => site_reg hCL hS4 9 rfl t B hbt
  | 10, _, hInv, _, _, _, B, hbt => site_10 hCL hS4 e hok s0 t hInv B hbt
  | 11, _, _,    _, _, _, B, hbt => site_reg hCL hS4 11 rfl t B hbt
  | 12, _, _,    _, _, _, B, hbt => site_reg hCL hS4 12 rfl t B hbt
  | 13, _, _,    _, _, _, B, hbt => site_bcond hCL hS4 13 rfl t B hbt
  | 14, _, _,    _, _, _, B, hbt => site_reg hCL hS4 14 rfl t B hbt
  | 15, _, _,    _, _, _, B, hbt => site_reg hCL hS4 15 rfl t B hbt
  | 16, _, _,    _, _, _, B, hbt => site_cbz hCL hS4 16 rfl t B hbt
  | 17, _, _,    _, _, _, B, hbt => site_17 hCL hS4 t B hbt
  | 18, _, _,    _, _, _, B, hbt => site_reg hCL hS4 18 rfl t B hbt
  | 19, _, _,    _, _, _, B, hbt => site_reg hCL hS4 19 rfl t B hbt
  | 20, _, _,    _, _, _, B, hbt => site_reg hCL hS4 20 rfl t B hbt
  | 21, _, hInv, _, _, _, B, hbt => site_21 hCL hS4 e hok s0 t hInv B hbt
  | 22, _, _,    _, _, _, B, hbt => site_reg hCL hS4 22 rfl t B hbt
  | 23, _, _,    _, _, _, B, hbt => site_reg hCL hS4 23 rfl t B hbt
  | 24, _, hInv, _, _, _, B, hbt => site_24 hCL hS4 e hok s0 t hInv B hbt
  | 25, _, hInv, _, _, _, B, hbt => site_25 hCL hS4 e hok s0 t hInv B hbt
  | 26, _, _,    _, _, _, B, hbt => site_cbz hCL hS4 26 rfl t B hbt
  | 27, _, hInv, _, _, _, B, hbt => site_27 hCL hS4 e hok s0 t hInv B hbt
  | 28, _, hInv, _, _, _, B, hbt => site_28 hCL hS4 e s0 t hInv B hbt
  | 29, _, _,    _, _, _, B, hbt => site_reg hCL hS4 29 rfl t B hbt
  | 30, _, _,    _, _, _, B, hbt => site_bcond hCL hS4 30 rfl t B hbt
  | 31, _, hInv, _, _, _, B, hbt => site_31 hCL hS4 e hok s0 t hInv B hbt
  | 32, _, hInv, _, _, _, B, hbt => site_32 hCL hS4 e hok s0 t hInv B hbt
  | 33, _, hInv, _, _, _, B, hbt => site_33 hCL hS4 e hok s0 t hInv B hbt
  | 34, _, hInv, _, _, _, B, hbt => site_34 hCL hS4 e hok s0 t hInv B hbt
  | 35, _, _,    _, _, _, B, hbt => site_reg hCL hS4 35 rfl t B hbt
  | 36, _, hInv, _, _, _, B, hbt => site_36 hCL hS4 e hok s0 t hInv B hbt
  | 37, _, _,    _, _, _, B, hbt => site_bcond hCL hS4 37 rfl t B hbt
  | 38, _, hInv, _, _, _, B, hbt => site_38 hCL hS4 e hok s0 t hInv B hbt
  | 39, _, _,    _, _, _, B, hbt => site_reg hCL hS4 39 rfl t B hbt
  | 40, _, _,    _, _, _, B, hbt => site_cbz hCL hS4 40 rfl t B hbt
  | 41, _, hInv, _, _, _, B, hbt => site_41 hCL hS4 e hok s0 t hInv B hbt
  | 42, _, hInv, _, _, _, B, hbt => site_42 hCL hS4 e hok s0 t hInv B hbt
  | 43, _, hInv, _, _, _, B, hbt => site_43 hCL hS4 e hok s0 t hInv B hbt
  | 44, _, hInv, _, _, _, B, hbt => site_44 hCL hS4 e hok s0 t hInv B hbt
  | 45, _, hInv, _, _, _, B, hbt => site_45 hCL hS4 e hro s0 t hInv B hbt
  | k + 46, hk, _, _, _, _, _, _ => by unfold fastLen at hk; omega

end SiteB
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
