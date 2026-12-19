/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.Trajectory
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.Site
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.Words
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HS
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.SitesC3

/-!
# `DecRefV2.SiteA`: site proofs for register, branch, `bl`, `mrs`, `ret`, and prologue `stp` (D2617 K1)

Proves `Site k (seeReset t)` from `Inv e s0 k t` + `Start` + `BTYPE = 0` for all 31 non-load,
non-heap-store steps (`0..4, 6..9, 11..20, 22..23, 26, 28..30, 35, 37..40, 45`).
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
open Push (invF spA_of)
set_option linter.unusedSectionVars false
set_option autoImplicit false

section SiteA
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

/-! ## SP Helpers -/

omit hCL hS4 hP hClean hDraws in
theorem sp_entry {e : Ent} {s0 s : State} (hInv : Inv e s0 0 s) :
    (seeReset s).regs.SP_EL0 = e.sp := hInv.sp

omit hCL hS4 hP hClean hDraws in
theorem sp_mid {e : Ent} {s0 s : State} {k : Nat} (hInv : Inv e s0 k s)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 44) :
    (seeReset s).regs.SP_EL0 = e.spF := by
  show s.regs.SP_EL0 = _
  rw [hInv.sp]
  unfold Ent.spAt
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hk1, hk2⟩)]

omit hCL hS4 hP hClean hDraws in
theorem spA_entry {e : Ent} (hok : e.Ok) {s0 s : State} (hInv : Inv e s0 0 s) :
    ((seeReset s).regs.SP_EL0 != ArmFull.Functions.Align_bits (seeReset s).regs.SP_EL0 16) = false := by
  rw [sp_entry hInv]
  exact spA_of _ hok.spAl

omit hCL hS4 hP hClean hDraws in
theorem spA_mid {e : Ent} (hok : e.Ok) {s0 s : State} {k : Nat} (hInv : Inv e s0 k s)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 44) :
    ((seeReset s).regs.SP_EL0 != ArmFull.Functions.Align_bits (seeReset s).regs.SP_EL0 16) = false := by
  rw [sp_mid hInv hk1 hk2]
  have := hok.spAl; have := hok.spLo
  exact spA_of _ (by unfold Ent.spF; bv_omega)

/-! ## Prologue `stp` Sites (`0..3`) -/

omit hP hClean hDraws in
theorem site_0 (e : Ent) (hok : e.Ok) (s0 t : State) (hInv : Inv e s0 0 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 0) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 0 (seeReset t) := by
  have := hok.spAl; have := hok.spLo
  have hoff : KitLdpPost.baseVal DecRef.x0.Rn (seeReset t).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset DecRef.x0 = e.spF := by
    rw [show DecRef.x0.Rn = 31#5 from rfl]
    change (seeReset t).regs.SP_EL0 + _ = e.spF
    rw [sp_entry hInv, show IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset DecRef.x0 = -64#64 by decide]
    unfold Ent.spF; bv_omega
  refine Step.siteStpPre_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) (words 0) DecRef.x0
    B.H hbt hInv.rdd (fun _ => spA_entry hok hInv) ?_ ?_ ?_
  · intro i hi; rw [hoff]; exact hInv.wr (e.spF, 16) (by simp [Ent.stores]) i hi
  · rw [hoff]; unfold Ent.spF IsaWitness.Std.Mem.Store.isAligned; simp; bv_omega
  · rw [hoff]; unfold Ent.spF; bv_omega

omit hP hClean hDraws in
private theorem site_stpOff_sp (e : Ent) (hok : e.Ok) (s0 t : State) (k off : Nat)
    (x : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.Fields)
    (hInv : Inv e s0 k t) (hk1 : 1 ≤ k) (hk2 : k ≤ 3)
    (hRn : x.Rn = 31#5) (hoffEq : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x = BitVec.ofNat 64 off)
    (hmem : (e.spF + BitVec.ofNat 64 off, 16) ∈ e.stores)
    (hoff16 : off % 16 = 0) (hoffHi : off + 16 ≤ 64)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words k) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    siteStpOff (words k) x (seeReset t) := by
  have := hok.spAl; have := hok.spLo
  have hoff : KitLdpPost.baseVal x.Rn (seeReset t).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x = e.spF + BitVec.ofNat 64 off := by
    rw [hRn, hoffEq]
    change (seeReset t).regs.SP_EL0 + BitVec.ofNat 64 off = _
    rw [sp_mid hInv hk1 (by omega)]
  refine Step.siteStpOff_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) (words k) x
    B.H hbt hInv.rdd (fun _ => spA_mid hok hInv hk1 (by omega)) ?_ ?_ ?_
  · intro i hi; rw [hoff]; exact hInv.wr _ hmem i hi
  · rw [hoff]; unfold Ent.spF IsaWitness.Std.Mem.Store.isAligned; simp; bv_omega
  · rw [hoff]; unfold Ent.spF; bv_omega

omit hP hClean hDraws in
theorem site_1 (e : Ent) (hok : e.Ok) (s0 t : State) (hInv : Inv e s0 1 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 1) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 1 (seeReset t) :=
  site_stpOff_sp hCL hS4 e hok s0 t 1 16 DecRef.x1 hInv
    (by decide) (by decide) rfl (by decide) (by simp [Ent.stores]) (by decide) (by decide) B hbt

omit hP hClean hDraws in
theorem site_2 (e : Ent) (hok : e.Ok) (s0 t : State) (hInv : Inv e s0 2 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 2) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 2 (seeReset t) :=
  site_stpOff_sp hCL hS4 e hok s0 t 2 32 DecRef.x2 hInv
    (by decide) (by decide) rfl (by decide) (by simp [Ent.stores]) (by decide) (by decide) B hbt

omit hP hClean hDraws in
theorem site_3 (e : Ent) (hok : e.Ok) (s0 t : State) (hInv : Inv e s0 3 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 3) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 3 (seeReset t) :=
  site_stpOff_sp hCL hS4 e hok s0 t 3 48 DecRef.x3 hInv
    (by decide) (by decide) rfl (by decide) (by simp [Ent.stores]) (by decide) (by decide) B hbt

/-! ## Register, Branch, `bl`, `mrs`, and `ret` Sites -/

omit hP hClean hDraws in
theorem site_reg (k : Nat) (hk : Site k = fun u => siteReg (words k) u) (t : State)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words k) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site k (seeReset t) := by
  rw [hk]; exact LineCert.siteReg_of (inv := invF) hS4 (words k) B.H hbt

omit hP hClean hDraws in
theorem site_28 (e : Ent) (s0 t : State) (hInv : Inv e s0 28 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 28) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 28 (seeReset t) :=
  ⟨LineCert.siteReg_of (inv := invF) hS4 (words 28) B.H hbt, hInv.fgt⟩

omit hP hClean hDraws in
theorem site_bcond (k : Nat) (hk : Site k = Step.siteBcond (words k)) (t : State)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words k) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site k (seeReset t) := by
  rw [hk]; exact Step.siteBcond_of (inv := invF) (hCL := hCL) (hS4 := hS4) (words k) B.H hbt

omit hP hClean hDraws in
theorem site_cbz (k : Nat) (hk : Site k = Step.siteCbz (words k)) (t : State)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words k) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site k (seeReset t) := by
  rw [hk]; exact Step.siteCbz_of (inv := invF) (hCL := hCL) (hS4 := hS4) (words k) B.H hbt

omit hP hClean hDraws in
theorem site_17 (t : State) {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 17) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 17 (seeReset t) :=
  Step.siteBl_of (inv := invF) (hCL := hCL) (hS4 := hS4) (words 17) B.H hbt

omit hCL hS4 hP hClean hDraws in
private theorem stepG_keep_30 (e : Ent) (g : Vector (BitVec 64) 31) :
    ∀ m, 18 ≤ m → m ≤ 37 → (e.stepG m g)[30] = g[30]
  | 18, _, _ => by simp [Ent.stepG]
  | 19, _, _ => by simp [Ent.stepG]
  | 20, _, _ => by simp [Ent.stepG]
  | 21, _, _ => by simp [Ent.stepG]
  | 22, _, _ => by simp [Ent.stepG]
  | 23, _, _ => by simp [Ent.stepG]
  | 24, _, _ => by simp [Ent.stepG]
  | 25, _, _ => by simp [Ent.stepG]
  | 27, _, _ => by simp [Ent.stepG]
  | 28, _, _ => by simp [Ent.stepG]
  | 31, _, _ => by simp [Ent.stepG]
  | 32, _, _ => by simp [Ent.stepG]
  | 35, _, _ => by simp [Ent.stepG]
  | 26, _, _ | 29, _, _ | 30, _, _ | 33, _, _ | 34, _, _ | 36, _, _ | 37, _, _ => rfl
  | 0, h1, _ | 1, h1, _ | 2, h1, _ | 3, h1, _ | 4, h1, _ | 5, h1, _
  | 6, h1, _ | 7, h1, _ | 8, h1, _ | 9, h1, _ | 10, h1, _ | 11, h1, _
  | 12, h1, _ | 13, h1, _ | 14, h1, _ | 15, h1, _ | 16, h1, _ | 17, h1, _ => by omega
  | m + 38, _, h2 => by omega

omit hCL hS4 hP hClean hDraws in
private theorem gAt_38_x30 (e : Ent) :
    (e.gAt 38)[30] = e.b + decEntry + BitVec.ofNat 64 (4 * 67) := by
  have hkeep : ∀ k, 18 ≤ k → k ≤ 38 → (e.gAt k)[30] = (e.gAt 18)[30] := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m < 18
      · have : m + 1 = 18 := by omega
        rw [this]
      · exact (stepG_keep_30 e (e.gAt m) m (by omega) (by omega)).trans (ih (by omega) (by omega))
  rw [hkeep 38 (by decide) (by decide)]
  change (e.stepG 17 (e.gAt 17))[30] = _
  simp [Ent.stepG]

omit hP hClean hDraws in
theorem site_38 (e : Ent) (hok : e.Ok) (s0 t : State) (hInv : Inv e s0 38 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 38) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 38 (seeReset t) := by
  rw [site_38_eq]
  refine Step.siteRet_of (inv := invF) (hCL := hCL) (hS4 := hS4) (words 38) B.H hbt ?_
  show (t.regs.gpr[30]).toNat < 2 ^ 55
  rw [hInv.gpr, gAt_38_x30 e, dec_toNat hok (4 * 67) (by decide)]
  have := hok.bLo; have := decEntry_bound; have : decLen = 320 := rfl; omega

omit hCL hS4 hP hClean hDraws in
private theorem stepG_45_eq (e : Ent) (g : Vector (BitVec 64) 31) : e.stepG 45 g = g := rfl

omit hP hClean hDraws in
theorem site_45 (e : Ent) (hro : e.RetOk) (s0 t : State) (hInv : Inv e s0 45 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 45) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 45 (seeReset t) := by
  rw [site_45_eq]
  refine Step.siteRet_of (inv := invF) (hCL := hCL) (hS4 := hS4) (words 45) B.H hbt ?_
  show (t.regs.gpr[30]).toNat < 2 ^ 55
  have h45 : e.gAt 46 = e.gAt 45 := (Ent.gAt.eq_2 e 45).trans (stepG_45_eq e (e.gAt 45))
  rw [hInv.gpr, ← h45, e.gAt_46_abi 30 (by decide) (by decide)]
  have := hro.2.1; omega

end SiteA
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
