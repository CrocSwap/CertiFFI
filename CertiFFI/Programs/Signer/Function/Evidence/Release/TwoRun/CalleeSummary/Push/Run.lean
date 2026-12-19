/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HM0
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HM1
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HM2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HM3
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HM4
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HM5
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Quiet
/-!
# `Release.TwoRun.CalleeSummary.Push.Run`: the push trace's per-step obligations (D2309 C1)

For `TraceRun.trace_user_run` at `n = fastLen = 19`, `pcs = e.pcAt`, `M = Inv e s0`:
* `havL` / `havR`: each step's word avoids the rebuild locations (with `btLocs` before the last);
* `hqAll`: `QuietPend` after every step (`Step.quiet_keep`);
* `hMall`: the trace invariant and the PC across steps `0 … 17` (`hM0` … `hM17`).
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
set_option linter.unusedSectionVars false
set_option autoImplicit false


section HM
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

/-- Steps `0 … 17` avoid the rebuild locations and `btLocs`. -/
theorem havL (k : Nat) (hk : k + 1 < fastLen) : FormAvoidsOkPL @scallPT userPcall invF
    (CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (words k) := by
  match k, hk with
  | 0, _ => exact hav_0
  | 1, _ => exact hav_1
  | 2, _ => exact hav_2
  | 3, _ => exact hav_3
  | 4, _ => exact hav_4
  | 5, _ => exact hav_5
  | 6, _ => exact hav_6
  | 7, _ => exact hav_7
  | 8, _ => exact hav_13
  | 9, _ => exact hav_14
  | 10, _ => exact hav_15
  | 11, _ => exact hav_18
  | 12, _ => exact hav_19
  | 13, _ => exact hav_20
  | 14, _ => exact hav_21
  | 15, _ => exact hav_22
  | 16, _ => exact hav_23
  | 17, _ => exact hav_24
  | k + 18, hk => simp only [fastLen] at hk; omega

/-- Every step avoids the rebuild locations. -/
theorem havR (k : Nat) (hk : k < fastLen) : FormAvoidsOkPL @scallPT userPcall invF
    CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid (words k) := by
  rcases Nat.lt_or_ge (k + 1) fastLen with h | h
  · exact SvebM1b.formAvoidsOkPL_append_left (havL I hI hCL hS4 hP hClean hDraws k h)
  · obtain rfl : k = 18 := by simp only [fastLen] at hk h; omega
    exact hav_25

/-- **`QuietPend` after every step.** -/
theorem hqAll (e : Ent) (s0 : State) (k : Nat) (s t : State) (hk : k < fastLen)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) k s)
    (hcyc : UserCycle real invF s t) :
    IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend t.regs := by
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI invF words Site k s hT.2.1
  exact Step.quiet_keep B (havR I hI hCL hS4 hP hClean hDraws k hk) hcyc hT.2.2

/-- **The trace invariant across steps `0 … 17`**, with the PC. -/
theorem hMall (e : Ent) (hok : e.Ok) (s0 : State) (k : Nat) (s t : State)
    (hk : k + 1 < fastLen) (hpc : s.regs._PC = e.pcAt k)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) k s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = e.pcAt (k + 1) ∧ Inv e s0 (k + 1) t := by
  match k, hk with
  | 0, _ =>
    obtain ⟨h1, h2⟩ := hM0 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc]; exact e.pcAt_shift (by decide) (by decide) (by decide +kernel), h2⟩
  | 1, _ =>
    obtain ⟨h1, h2⟩ := hM1 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc]; exact e.pcAt_shift (by decide) (by decide) (by decide +kernel), h2⟩
  | 2, _ =>
    obtain ⟨h1, h2⟩ := hM2 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc]; exact e.pcAt_shift (by decide) (by decide) (by decide +kernel), h2⟩
  | 3, _ =>
    obtain ⟨h1, h2⟩ := hM3 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc]; exact e.pcAt_shift (by decide) (by decide) (by decide +kernel), h2⟩
  | 4, _ =>
    obtain ⟨h1, h2⟩ := hM4 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc]; exact e.pcAt_shift (by decide) (by decide) (by decide +kernel), h2⟩
  | 5, _ =>
    obtain ⟨h1, h2⟩ := hM5 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc]; exact e.pcAt_shift (by decide) (by decide) (by decide +kernel), h2⟩
  | 6, _ =>
    obtain ⟨h1, h2⟩ := hM6 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc]; exact e.pcAt_shift (by decide) (by decide) (by decide +kernel), h2⟩
  | 7, _ =>
    obtain ⟨h1, h2⟩ := hM7 I hI hCL hS4 hP hClean hDraws e hok s0 s t (by rw [hpc]; rfl) hT hcyc
    exact ⟨by rw [h1, e.pcAt_lt (by decide)]; rfl, h2⟩
  | 8, _ =>
    obtain ⟨h1, h2⟩ := hM8 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc]; exact e.pcAt_shift (by decide) (by decide) (by decide +kernel), h2⟩
  | 9, _ =>
    obtain ⟨h1, h2⟩ := hM9 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc]; exact e.pcAt_shift (by decide) (by decide) (by decide +kernel), h2⟩
  | 10, _ =>
    obtain ⟨h1, h2⟩ := hM10 I hI hCL hS4 hP hClean hDraws e hok s0 s t (by rw [hpc]; rfl) hT hcyc
    exact ⟨by rw [h1, e.pcAt_lt (by decide)]; rfl, h2⟩
  | 11, _ =>
    obtain ⟨h1, h2⟩ := hM11 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc]; exact e.pcAt_shift (by decide) (by decide) (by decide +kernel), h2⟩
  | 12, _ =>
    obtain ⟨h1, h2⟩ := hM12 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc]; exact e.pcAt_shift (by decide) (by decide) (by decide +kernel), h2⟩
  | 13, _ =>
    obtain ⟨h1, h2⟩ := hM13 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc]; exact e.pcAt_shift (by decide) (by decide) (by decide +kernel), h2⟩
  | 14, _ =>
    obtain ⟨h1, h2⟩ := hM14 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc]; exact e.pcAt_shift (by decide) (by decide) (by decide +kernel), h2⟩
  | 15, _ =>
    obtain ⟨h1, h2⟩ := hM15 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc]; exact e.pcAt_shift (by decide) (by decide) (by decide +kernel), h2⟩
  | 16, _ =>
    obtain ⟨h1, h2⟩ := hM16 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc]; exact e.pcAt_shift (by decide) (by decide) (by decide +kernel), h2⟩
  | 17, _ =>
    obtain ⟨h1, h2⟩ := hM17 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc]; exact e.pcAt_shift (by decide) (by decide) (by decide +kernel), h2⟩
  | k + 18, hk => simp only [fastLen] at hk; omega

end HM
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
