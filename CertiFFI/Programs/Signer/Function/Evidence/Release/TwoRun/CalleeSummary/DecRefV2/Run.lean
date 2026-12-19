/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.StepsMf
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.TraceRunP
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FrameNext
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.NextAtW
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.RetBT
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Keeps
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.NextCode
public import CertiFFI.Card.Rules.Release.Export.SvebBtypeEnd
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import CertiFFI.Card.Rules.Release.Export.S3RebuildFromFrame

/-!
# `DecRefV2.Run`: 46-step trace run for `lean_dec_ref_cold` + `mi_free` (D2617 K2)

Combines `StepsDec` (`0..17`, `39..45`), `StepsMf` (`18..27`, `29..38`), and `MrsStep` (`28`)
into `hMall`, `hqAll`, `hN_all`, `hR_all`, `lastR`, and `decRefRunR`.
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
open CertiFFI.Card.Rules.Release.Export.CardNoRetry CertiFFI.Card.Rules.Release.Export.CardNoRetryG
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Std.Cycle.InstrFrame CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open Push (invF)
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-! ## 1. Sequential PC-advance & word-side helpers -/

private theorem pcAt_succ_dec (e : Ent) (k : Nat) (hk : k + 1 < fastLen)
    (h1 : idx k < 100) (h2 : idx (k + 1) = idx k + 1) :
    e.pcAt k + 4#64 = e.pcAt (k + 1) := by
  simp only [fastLen] at hk
  have h1' : idx (k + 1) < 100 := by
    have : k < 17 ∨ (39 ≤ k ∧ k < 45) := by
      have : k ≠ 17 ∧ k ≠ 18 ∧ k ≠ 19 ∧ k ≠ 20 ∧ k ≠ 21 ∧ k ≠ 22 ∧ k ≠ 23 ∧ k ≠ 24 ∧ k ≠ 25 ∧
        k ≠ 26 ∧ k ≠ 27 ∧ k ≠ 28 ∧ k ≠ 29 ∧ k ≠ 30 ∧ k ≠ 31 ∧ k ≠ 32 ∧ k ≠ 33 ∧ k ≠ 34 ∧ k ≠ 35 ∧
        k ≠ 36 ∧ k ≠ 37 ∧ k ≠ 38 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (intro heq; subst heq; simp [idx] at h1 h2)
      omega
    rcases this with h | ⟨h, h'⟩
    · have : idx k < 66 := by
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
          k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      omega
    · have : idx k < 69 := by
        have : k = 39 ∨ k = 40 ∨ k = 41 ∨ k = 42 ∨ k = 43 ∨ k = 44 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      omega
  rw [pcAt_dec e k (by simp [fastLen]; omega) h1, pcAt_dec e (k + 1) (by simp [fastLen]; omega) h1', h2]
  bv_omega

private theorem pcAt_succ_mf (e : Ent) (k : Nat) (hk : k + 1 < fastLen)
    (h1 : ¬ idx k < 100) (h2 : idx (k + 1) = idx k + 1) :
    e.pcAt k + 4#64 = e.pcAt (k + 1) := by
  simp only [fastLen] at hk
  have h1' : ¬ idx (k + 1) < 100 := by omega
  rw [pcAt_mf e k (by simp [fastLen]; omega) h1, pcAt_mf e (k + 1) (by simp [fastLen]; omega) h1', h2]
  have : idx k ≥ 100 := by omega
  have hsub : idx k + 1 - 100 = (idx k - 100) + 1 := by omega
  rw [hsub]
  bv_omega

private theorem nonRaiser_all (k : Nat) (hk : k < fastLen) :
    NonRaiserWord (words k) = true := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
    k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
    k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨
    k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 ∨ k = 35 ∨ k = 36 ∨ k = 37 ∨ k = 38 ∨ k = 39 ∨
    k = 40 ∨ k = 41 ∨ k = 42 ∨ k = 43 ∨ k = 44 ∨ k = 45 := by simp only [fastLen] at hk; omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem eret_ne_all (k : Nat) (hk : k < fastLen) :
    (words k).extractLsb' 12 20 ≠ eretTop := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
    k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
    k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨
    k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 ∨ k = 35 ∨ k = 36 ∨ k = 37 ∨ k = 38 ∨ k = 39 ∨
    k = 40 ∨ k = 41 ∨ k = 42 ∨ k = 43 ∨ k = 44 ∨ k = 45 := by simp only [fastLen] at hk; omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-! ## 2. Trace predicates `MP`, `MH`, `FinR` -/

/-- Per-step invariant paired with the trace PC. -/
def MP (e : Ent) (s0 : State) (k : Nat) (s : State) : Prop :=
  s.regs._PC = e.pcAt k ∧ Inv e s0 k s

/-- `MP` plus what the hops keep from the entry `s0`. -/
def MH (e : Ent) (s0 : State) (k : Nat) (s : State) : Prop :=
  MP e s0 k s ∧ Step.Keeps (seeReset s0) (seeReset s)

/-- What a 46-cycle Local fast-path run from `s0` returns with. -/
def FinR {real : Type} [SailReal real] (e : Ent) (s0 t : State) : Prop :=
  t.regs._PC = e.g0[30] ∧ Inv e s0 fastLen t ∧ QuietPend t.regs ∧ t.regs.PSTATE.BTYPE = 0#2 ∧
    Resumes real invF s0 t

/-! ## 3. Unified `hMall`, `hqAll`, `hN_all`, `hR_all`, `lastR`, `decRefRunR` -/

private theorem havR [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Step.StepFacts]
    (k : Nat) (hk : k < fastLen) (h28 : k ≠ 28) :
    FormAvoidsOkPL @scallPT userPcall invF rebuildAvoid (words k) := by
  by_cases h38 : k = 38
  · subst h38; exact hav_38
  · by_cases h45 : k = 45
    · subst h45; exact hav_45
    · exact SvebM1b.formAvoidsOkPL_append_left (hav_nonRet k hk h28 h38 h45)

section Run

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

private theorem hMall0 (e : Ent) (hok : e.Ok) (s0 : State) (k : Nat) (hk : k < 12)
    (s t : State) (hpc : s.regs._PC = e.pcAt k) (hInv : Inv e s0 k s)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hc : UserCycle real invF s t) :
    t.regs._PC = e.pcAt (k + 1) ∧ Inv e s0 (k + 1) t := by
  have hk' : k + 1 < fastLen := by simp only [fastLen]; omega
  have seqD (h1 : idx k < 100) (h2 : idx (k + 1) = idx k + 1)
      (h : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (k + 1) t) :
      t.regs._PC = e.pcAt (k + 1) ∧ Inv e s0 (k + 1) t :=
    ⟨h.1.trans (hpc ▸ pcAt_succ_dec e k hk' h1 h2), h.2⟩
  have hkcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
  rcases hkcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seqD (by decide) rfl (hM_0  I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqD (by decide) rfl (hM_1  I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqD (by decide) rfl (hM_2  I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqD (by decide) rfl (hM_3  I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqD (by decide) rfl (hM_4  I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqD (by decide) rfl (hM_5  I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqD (by decide) rfl (hM_6  I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact hM_7 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc hpc
  · exact seqD (by decide) rfl (hM_8  I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqD (by decide) rfl (hM_9  I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqD (by decide) rfl (hM_10 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqD (by decide) rfl (hM_11 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)

private theorem hMall1 (e : Ent) (hok : e.Ok) (s0 : State) (k : Nat) (h0 : 12 ≤ k) (hk : k < 24)
    (s t : State) (hpc : s.regs._PC = e.pcAt k) (hInv : Inv e s0 k s)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hc : UserCycle real invF s t) :
    t.regs._PC = e.pcAt (k + 1) ∧ Inv e s0 (k + 1) t := by
  have hk' : k + 1 < fastLen := by simp only [fastLen]; omega
  have seqD (h1 : idx k < 100) (h2 : idx (k + 1) = idx k + 1)
      (h : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (k + 1) t) :
      t.regs._PC = e.pcAt (k + 1) ∧ Inv e s0 (k + 1) t :=
    ⟨h.1.trans (hpc ▸ pcAt_succ_dec e k hk' h1 h2), h.2⟩
  have seqM (h1 : ¬ idx k < 100) (h2 : idx (k + 1) = idx k + 1)
      (h : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (k + 1) t) :
      t.regs._PC = e.pcAt (k + 1) ∧ Inv e s0 (k + 1) t :=
    ⟨h.1.trans (hpc ▸ pcAt_succ_mf e k hk' h1 h2), h.2⟩
  have hkcases : k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 := by omega
  rcases hkcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seqD (by decide) rfl (hM_12 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqD (by decide) rfl (hM_13 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc hpc)
  · exact seqD (by decide) rfl (hM_14 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqD (by decide) rfl (hM_15 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact hM_16 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc hpc
  · exact hM_17 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc hpc
  · exact seqM (by decide) rfl (hM_18 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc hpc)
  · exact seqM (by decide) rfl (hM_19 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqM (by decide) rfl (hM_20 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqM (by decide) rfl (hM_21 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqM (by decide) rfl (hM_22 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqM (by decide) rfl (hM_23 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)

private theorem hMall2 (e : Ent) (hok : e.Ok) (s0 : State) (k : Nat) (h0 : 24 ≤ k) (hk : k < 35)
    (s t : State) (hpc : s.regs._PC = e.pcAt k) (hInv : Inv e s0 k s)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hc : UserCycle real invF s t) :
    t.regs._PC = e.pcAt (k + 1) ∧ Inv e s0 (k + 1) t := by
  have hk' : k + 1 < fastLen := by simp only [fastLen]; omega
  have seqM (h1 : ¬ idx k < 100) (h2 : idx (k + 1) = idx k + 1)
      (h : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (k + 1) t) :
      t.regs._PC = e.pcAt (k + 1) ∧ Inv e s0 (k + 1) t :=
    ⟨h.1.trans (hpc ▸ pcAt_succ_mf e k hk' h1 h2), h.2⟩
  have hkcases : k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 := by omega
  rcases hkcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seqM (by decide) rfl (hM_24 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqM (by decide) rfl (hM_25 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqM (by decide) rfl (hM_26 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc hpc)
  · exact seqM (by decide) rfl (hM_27 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqM (by decide) rfl (hM_28 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqM (by decide) rfl (hM_29 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqM (by decide) rfl (hM_30 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc hpc)
  · exact seqM (by decide) rfl (hM_31 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqM (by decide) rfl (hM_32 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqM (by decide) rfl (hM_33 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqM (by decide) rfl (hM_34 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)

private theorem hMall3 (e : Ent) (hok : e.Ok) (s0 : State) (k : Nat) (h0 : 35 ≤ k)
    (hk : k + 1 < fastLen) (s t : State) (hpc : s.regs._PC = e.pcAt k) (hInv : Inv e s0 k s)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hc : UserCycle real invF s t) :
    t.regs._PC = e.pcAt (k + 1) ∧ Inv e s0 (k + 1) t := by
  have hk45 : k < 45 := by simp only [fastLen] at hk; omega
  have seqD (h1 : idx k < 100) (h2 : idx (k + 1) = idx k + 1)
      (h : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (k + 1) t) :
      t.regs._PC = e.pcAt (k + 1) ∧ Inv e s0 (k + 1) t :=
    ⟨h.1.trans (hpc ▸ pcAt_succ_dec e k hk h1 h2), h.2⟩
  have seqM (h1 : ¬ idx k < 100) (h2 : idx (k + 1) = idx k + 1)
      (h : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (k + 1) t) :
      t.regs._PC = e.pcAt (k + 1) ∧ Inv e s0 (k + 1) t :=
    ⟨h.1.trans (hpc ▸ pcAt_succ_mf e k hk h1 h2), h.2⟩
  have hkcases : k = 35 ∨ k = 36 ∨ k = 37 ∨ k = 38 ∨ k = 39 ∨ k = 40 ∨ k = 41 ∨ k = 42 ∨ k = 43 ∨ k = 44 := by omega
  rcases hkcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seqM (by decide) rfl (hM_35 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqM (by decide) rfl (hM_36 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqM (by decide) rfl (hM_37 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc hpc)
  · exact hM_38 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc
  · exact seqD (by decide) rfl (hM_39 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact hM_40 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc hpc
  · exact seqD (by decide) rfl (hM_41 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqD (by decide) rfl (hM_42 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqD (by decide) rfl (hM_43 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)
  · exact seqD (by decide) rfl (hM_44 I hI hCL hS4 hP hClean hDraws e hok s0 s t hInv hR hc)

/-- Unified invariant step for all `k + 1 < 46`. -/
theorem hMall (e : Ent) (hok : e.Ok) (s0 : State) (k : Nat) (hk : k + 1 < fastLen)
    (s t : State) (hpc : s.regs._PC = e.pcAt k) (hInv : Inv e s0 k s)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hc : UserCycle real invF s t) :
    t.regs._PC = e.pcAt (k + 1) ∧ Inv e s0 (k + 1) t := by
  by_cases h12 : k < 12
  · exact hMall0 I hI hCL hS4 hP hClean hDraws e hok s0 k h12 s t hpc hInv hR hc
  · by_cases h24 : k < 24
    · exact hMall1 I hI hCL hS4 hP hClean hDraws e hok s0 k (by omega) h24 s t hpc hInv hR hc
    · by_cases h35 : k < 35
      · exact hMall2 I hI hCL hS4 hP hClean hDraws e hok s0 k (by omega) h35 s t hpc hInv hR hc
      · exact hMall3 I hI hCL hS4 hP hClean hDraws e hok s0 k (by omega) hk s t hpc hInv hR hc

/-- Quietness carry across any step `k < 46`. -/
theorem hqAll (k : Nat) (hk : k < fastLen) (s t : State)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hq : QuietPend s.regs) (hc : UserCycle real invF s t) :
    QuietPend t.regs := by
  by_cases h28 : k = 28
  · subst h28; exact hq_28 I hI hCL hS4 hP hClean hDraws hR hc hq
  · obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI invF words Site k s hR
    exact Step.quiet_keep B (havR k hk h28) hc hq

/-- Next-word facts at `k + 1` after any step `k + 1 < 46`. -/
theorem hN_all (e : Ent) (hok : e.Ok) (s0 : State) (k : Nat) (hk : k + 1 < fastLen)
    (s t : State) (hpc : s.regs._PC = e.pcAt k) (hInv : Inv e s0 k s)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hc : UserCycle real invF s t) :
    ∃ e0 e1 e2 e3 : BitVec 8, CodeFetchView.codeWord e0 e1 e2 e3 = words (k + 1) ∧
      NextWordFacts invF (seeReset t) e0 e1 e2 e3 := by
  have hk0 : k < fastLen := by simp only [fastLen] at hk ⊢; omega
  obtain ⟨hpc', hInv'⟩ := hMall I hI hCL hS4 hP hClean hDraws e hok s0 k hk s t hpc hInv hR hc
  obtain ⟨e0, e1, e2, e3, hw, hcode, hdesc, hlow', hal'⟩ := pcAt_code hok hInv' (k + 1) hk
  obtain ⟨_, _, _, _, _, _, _, hlowS, _⟩ := pcAt_code hok hInv k hk0
  have hst : WordStatic (CodeFetchView.codeWord e0 e1 e2 e3) := hw ▸ static_all (k + 1) hk
  have hpcS' : (seeReset s).regs._PC = e.pcAt k := hpc
  have hpcT' : (seeReset t).regs._PC = e.pcAt (k + 1) := hpc'
  have hrange : (seeReset t).regs._PC.getLsbD 55 = (seeReset s).regs._PC.getLsbD 55 := by
    rw [hpcT', hpcS', hlow', hlowS]
  have hal : t.regs._PC.toNat % 4 = 0 := hpc' ▸ hal'
  have hcode' : CodeFetchView.CodeAtPC (seeReset t) (seeReset t).regs._PC e0 e1 e2 e3 :=
    hpcT' ▸ hcode
  have hdesc' : Step.FetchBacked (seeReset t) (seeReset t).regs._PC := hpcT' ▸ hdesc
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI invF words Site k s hR
  refine ⟨e0, e1, e2, e3, hw, ?_⟩
  by_cases h28 : k = 28
  · subst h28
    have hraw := mrs_frame_28 I hI hCL hS4 hP hClean hDraws hR hc
    obtain ⟨_, sX, h1, h2⟩ := Step.hops_of_frame B hraw hc
    have hcfg : ∀ q, cfgAt (seeReset t) q = cfgAt (seeReset s) q := fun q => (h2.2 q).trans (h1.2 q)
    have hdescS : ∀ c0, cfgAt (seeReset s) (seeReset s).regs._PC = some c0 →
        ∀ a ∈ (translate c0 (memOf (seeReset t)) fetchAccess (seeReset t).regs._PC).reads,
        ∀ i < 8, ((seeReset t).mem.get? (a + i)).isSome ∧ isMMIO (a + i) = false := fun c0 hc0 =>
      hdesc' c0 ((hcfg _).trans ((SvebViewKeep.cfgAt_sameHalf (seeReset s) (seeReset t).regs._PC (seeReset s).regs._PC hrange).trans hc0))
    exact Step.nextWordFacts_of_frame I hI invF words Site (fun _ _ h => h) 28 s t hR
      hraw hc hal hst hrange hcode' hdescS
  · obtain ⟨sX, h1, h2⟩ := Step.cycle_hops B (havR k hk0 h28) hc
    have hcfg : ∀ q, cfgAt (seeReset t) q = cfgAt (seeReset s) q := fun q => (h2.2 q).trans (h1.2 q)
    have hdescS : ∀ c0, cfgAt (seeReset s) (seeReset s).regs._PC = some c0 →
        ∀ a ∈ (translate c0 (memOf (seeReset t)) fetchAccess (seeReset t).regs._PC).reads,
        ∀ i < 8, ((seeReset t).mem.get? (a + i)).isSome ∧ isMMIO (a + i) = false := fun c0 hc0 =>
      hdesc' c0 ((hcfg _).trans ((SvebViewKeep.cfgAt_sameHalf (seeReset s) (seeReset t).regs._PC (seeReset s).regs._PC hrange).trans hc0))
    exact Step.nextWordFacts_atW I hI invF words Site (fun _ _ h => h) k s t hR
      (havR k hk0 h28) hc hal hst hrange hcode' hdescS

/-- `DataMemoryBacked (seeReset t)` after step 28 (`mrs x9, tpidr_el0`). -/
private theorem dataBacked_28 {s t : State}
    (hR : Ready I hI (real := real) invF words Site 28 (seeReset s))
    (hc : UserCycle real invF s t) :
    DataMemoryBacked (seeReset t) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
    IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI invF words Site 28 s hR
  have hraw := mrs_frame_28 I hI hCL hS4 hP hClean hDraws hR hc
  have hAg : Agree rebuildLocs (seeReset s).regs (seeReset t).regs :=
    CycleKeepsUser.agree_comp hraw (CycleKeepsUser.agree_seeReset see_rebuildLocs t)
  obtain ⟨hK, -⟩ := S3RebuildFromFrame.kept B hraw hc
  have hle : ∀ k : AccessType, runVal (BigEndian k) (seeReset t) = some false :=
    S3RebuildMem.littleEndian_of_agree hAg
      ⟨B.H.ready.el0, B.H.ready.aarch64, B.H.ready.noAArch32Above, B.H.ready.aa64el0⟩
      ⟨hK.ready.el0, hK.ready.aarch64, hK.ready.noAArch32Above, hK.ready.aa64el0⟩
      B.H.hdataBacked.littleEndian
  obtain ⟨hrun, hout, hnoexc, _⟩ := hc
  cases hout with
  | exc cls h => exact absurd h (hnoexc cls)
  | instr w' sFetch sX sExec sMid d cs hform _ hexec hmid hend _ =>
    obtain ⟨sF', drawn, hreach⟩ := hexec
    have hFH := IsaWitness.Std.Cycle.InstrFrame.fetchHyp_of_s3 B.H
    have hBX : DataMemoryBacked sX :=
      (IsaWitness.Std.SveV1.sveFetchFrame hFH hreach B.H.memCfg).2.1
    have hW : ExecW sX sMid := by
      rcases hmid with h | ⟨h, hel⟩
      · exact (instrOk_phases B.H B.hcs B.hWR B.hRS hrun hreach hform h).1
      · exact (instrTaken_phases B.H B.hcs B.hWR B.hRS hrun hreach hform h hel).1
    have aX : Agree ArchFacts.translationControlLocs (seeReset s).regs sX.regs :=
      reachExec_agree (fun l hl => rebuildLocs_reach l (tc_sub l hl))
        IsaWitness.Export.S4.s4_fetchInstr hFH hreach
    have hcfg : ∀ va, cfgAt (seeReset t) va = cfgAt sX va := fun va =>
      (cfgAt_of_agree hAg va).trans
        (IsaWitness.Export.C2.cfgAtControlLocal (seeReset s) sX va aX).symm
    have hTI : TakenInv sX (seeReset t) :=
      takenInv_congr' hend.memPreserved hend.tagsPreserved hW.2.2.2.2.2
    exact S3RebuildMem.dataBacked_of_taken hBX hcfg hTI hle

/-- Rebuilds `Ready (k + 1)` across any step `k + 1 < 46` (including step 28 `mrs` and step 38 `ret`). -/
theorem hR_all (e : Ent) (hok : e.Ok) (hro : e.RetOk) (s0 : State) (k : Nat) (hk : k + 1 < fastLen)
    (s t : State) (hpc : s.regs._PC = e.pcAt k) (hInv : Inv e s0 k s)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hc : UserCycle real invF s t) :
    Ready I hI (real := real) invF words Site (k + 1) (seeReset t) := by
  have hk0 : k < fastLen := by simp only [fastLen] at hk ⊢; omega
  have hne45 : k ≠ 45 := by simp only [fastLen] at hk; omega
  obtain ⟨_, hInv'⟩ := hMall I hI hCL hS4 hP hClean hDraws e hok s0 k hk s t hpc hInv hR hc
  obtain ⟨e0, e1, e2, e3, hw', N⟩ := hN_all I hI hCL hS4 hP hClean hDraws e hok s0 k hk s t hpc hInv hR hc
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI invF words Site k s hR
  by_cases h28 : k = 28
  · subst h28
    have hraw := mrs_frame_28 I hI hCL hS4 hP hClean hDraws hR hc
    have hdb := dataBacked_28 I hI hCL hS4 hP hClean hDraws hR hc
    obtain ⟨c', acc', sF', B'⟩ := S3RebuildFromFrame.rebuild B hraw hc hdb N
    obtain ⟨c0, acc0, H, hcs, hWR, hRS, hf, _, hsite, -, -, -, -, -, -, hbn0, -⟩ := hR
    have hend := kit_hend_of (w := words 28) H hcs hWR hRS hc.1
    have hbt0 := (Step.mrsTpidr_frame I hI hS4 H (words 28) (by decide +kernel) 9#5 (by decide +kernel)
        (fun s0 hr s' hs' => hsite.1 _ s0 hr s' hs') hsite.2 hc hf (by decide) (by decide +kernel)
        hend).2.trans hbn0
    have hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2 := hbt0
    exact ready_of_start I hI invF words Site 29 t B' hw' N
      (site_all hCL hS4 e hok hro s0 t 29 hk hInv' (hw' ▸ B') hbt) (next_btypeNext hc) hbt
  · obtain ⟨c', acc', sF', B'⟩ := S3RebuildMem.s3RebuildFull B (havR k hk0 h28) hc N
    have hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2 := by
      by_cases h38 : k = 38
      · subst h38
        obtain ⟨c0, acc0, H, hcs, hWR, hRS, hf, _, hsite, -⟩ := hR
        have hend := kit_hend_of (w := words 38) H hcs hWR hRS hc.1
        have hbt0 := Step.ret_btype_K I hI hCL hS4 hP hClean hDraws H hc (words 38) hf
          (by decide +kernel) Push.xRet (by decide +kernel) hsite.1 (hti_of_s3 hS4 H (words 38))
          (by decide +kernel) hend
        exact hbt0
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbn0, -⟩ := hR
        exact (next_btype_s3 B (hav_nonRet k hk0 h28 h38 hne45)
          (eret_ne_all k hk0) hc).trans hbn0
    exact ready_of_start I hI invF words Site (k + 1) t B' hw' N
      (site_all hCL hS4 e hok hro s0 t (k + 1) hk hInv' (hw' ▸ B') hbt) (next_btypeNext hc) hbt

/-- `MH` step for `k + 1 < 46`. -/
theorem hMH (e : Ent) (hok : e.Ok) (s0 : State) (k : Nat) (s t : State) (hk : k + 1 < fastLen)
    (hpc : s.regs._PC = e.pcAt k)
    (hT : TInv I hI (real := real) invF words Site (MH e s0) k s)
    (hc : UserCycle real invF s t) :
    t.regs._PC = e.pcAt (k + 1) ∧ MH e s0 (k + 1) t := by
  have hk0 : k < fastLen := by simp only [fastLen] at hk ⊢; omega
  have h := hMall I hI hCL hS4 hP hClean hDraws e hok s0 k hk s t hpc hT.1.1.2 hT.2.1 hc
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI invF words Site k s hT.2.1
  have hK : Step.Keeps (seeReset s0) (seeReset t) := by
    by_cases h28 : k = 28
    · subst h28
      obtain ⟨_, sX, h1, h2⟩ :=
        Step.hops_of_frame B (mrs_frame_28 I hI hCL hS4 hP hClean hDraws hT.2.1 hc) hc
      exact hT.1.2.trans ((Step.Keeps.of_hop h1).trans (Step.Keeps.of_hop h2))
    · obtain ⟨sX, h1, h2⟩ := Step.cycle_hops B (havR k hk0 h28) hc
      exact hT.1.2.trans ((Step.Keeps.of_hop h1).trans (Step.Keeps.of_hop h2))
  exact ⟨h.1, ⟨h.1, h.2⟩, hK⟩

/-- The final step `45` (`ret` from `lean_dec_ref_cold`). -/
theorem lastR (e : Ent) (hok : e.Ok) (hro : e.RetOk) (s0 : State) (h00 : Inv e s0 0 s0)
    (s t : State) (hT : TInv I hI (real := real) invF words Site (MH e s0) 45 s)
    (hc : UserCycle real invF s t) : FinR (real := real) e s0 t := by
  obtain ⟨hpc, hInv⟩ := hM_45 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT.1.1.2 hT.2.1 hc
  have hpc' : t.regs._PC = e.g0[30] := hpc
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, -, hsite, -⟩ := hT.2.1
  have hend := kit_hend_of (w := words 45) H hcs hWR hRS hc.1
  have hbt := Step.ret_btype_K I hI hCL hS4 hP hClean hDraws H hc (words 45) hf
    (by decide +kernel) Push.xRet (by decide +kernel) hsite.1 (hti_of_s3 hS4 H (words 45))
    (by decide +kernel) hend
  have hInvF : Inv e s0 fastLen t := (show (46 : Nat) = fastLen from rfl) ▸ hInv
  refine ⟨hpc', hInvF, hqAll I hI hCL hS4 hP hClean hDraws 45 (by decide) s t hT.2.1 hT.2.2 hc,
    hbt, next_btypeNext hc, fun e0 e1 e2 e3 hst hca hfb => ?_⟩
  have hg30 : s0.regs.gpr[30]'(by decide) = e.g0[30]'(by decide) :=
    congrArg (fun v : Vector (BitVec 64) 31 => v[30]'(by decide)) h00.gpr
  rw [hg30] at hca hfb
  obtain ⟨c, acc', sF, B⟩ := start_of_ready I hI invF words Site 45 s hT.2.1
  obtain ⟨sX, h1, h2⟩ := Step.cycle_hops B hav_45 hc
  have hK : Step.Keeps (seeReset s0) (seeReset t) :=
    hT.1.2.trans ((Step.Keeps.of_hop h1).trans (Step.Keeps.of_hop h2))
  have hci : Step.CodeImg (seeReset t) (e.g0[30]'(by decide)) 4 (Step.img4 e0 e1 e2 e3) :=
    Step.CodeImg.keepK hK (fun i hi => by
      have hu : KitMem.Untagged (e.g0[30]'(by decide) + BitVec.ofNat 64 i) := by
        unfold KitMem.Untagged; have := hro.2.1; bv_omega
      rw [hInv.view _ hu, h00.view _ hu, e.viewAt_out 46 (hro.2.2 i hi)]
      rfl) (Step.codeImg4 hca hfb)
  have hcfg : ∀ x, cfgAt (seeReset t) x = cfgAt (seeReset s) x := fun x => (h2.2 x).trans (h1.2 x)
  have hpcT : (seeReset t).regs._PC = e.g0[30]'(by decide) + BitVec.ofNat 64 0 := by
    rw [show (seeReset t).regs._PC = t.regs._PC from rfl, hpc',
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨_, _, _, _, _, _, _, hlowS, _⟩ := pcAt_code hok hT.1.1.2 45 (by decide)
  have hpcS : (seeReset s).regs._PC = e.pcAt 45 := hT.1.1.1
  have hrange : (seeReset t).regs._PC.getLsbD 55 = (seeReset s).regs._PC.getLsbD 55 := by
    rw [hpcT, hpcS, hlowS]
    have hlt : (e.g0[30]'(by decide) + BitVec.ofNat 64 0).toNat < 2 ^ 55 := by have := hro.2.1; bv_omega
    rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow hlt
  obtain ⟨hcode, hdesc⟩ := Step.next_code hci hcfg (k := 0) (by decide) hpcT hrange
  have hal : t.regs._PC.toNat % 4 = 0 := by rw [hpc']; exact hro.1
  have N := Step.nextWordFacts_atW I hI invF words Site (fun _ _ h => h) 45 s t hT.2.1 hav_45 hc hal
    hst hrange hcode hdesc
  exact ⟨S3RebuildMem.s3RebuildFull B hav_45 hc N, N⟩

/-- **46-step Local fast-path run** of `lean_dec_ref_cold` + `mi_free` (`d69f2a75`):
some 46-cycle run returns (`FinR`), every 46-cycle run returns (`FinR`), and every shorter run
ends at `e.pcAt m`. -/
theorem decRefRunR
    [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (e : Ent) (hok : e.Ok) (hro : e.RetOk) (s : State)
    (hpc : s.regs._PC = e.pcAt 0)
    (h0 : TInv I hI (real := real) invF words Site (MP e s) 0 s) :
    (∃ t, RunG (UserCycle real invF) fastLen s t ∧ FinR (real := real) e s t) ∧
      (∀ t, RunG (UserCycle real invF) fastLen s t → FinR (real := real) e s t) ∧
      (∀ m, m < fastLen → ∀ t, RunG (UserCycle real invF) m s t → t.regs._PC = e.pcAt m) := by
  have h0' : TInv I hI (real := real) invF words Site (MH e s) 0 s :=
    ⟨⟨h0.1, Step.Keeps.refl _⟩, h0.2⟩
  have hbody : TraceBody (UserCycle real invF) e.pcAt fastLen
      (TInv I hI (real := real) invF words Site (MH e s)) :=
    fun k u t hk hpcU hT hc =>
      let hm := hMH I hI hCL hS4 hP hClean hDraws e hok s k u t hk hpcU hT hc
      ⟨hm.1, hm.2,
       hR_all I hI hCL hS4 hP hClean hDraws e hok hro s k hk u t hpcU hT.1.1.2 hT.2.1 hc,
       hqAll I hI hCL hS4 hP hClean hDraws k (by simp only [fastLen] at hk ⊢; omega) u t hT.2.1 hT.2.2 hc⟩
  have hprog : TraceProg (UserCycle real invF) e.pcAt fastLen
      (TInv I hI (real := real) invF words Site (MH e s)) :=
    fun k u hk _ hT =>
      ready_prog I hI invF words Site k
        (harmAll I hI hS4 hcanon k hk) (nonRaiser_all k hk) u hT.2.1 hT.2.2
  have hlast : TraceLast (UserCycle real invF) e.pcAt fastLen
      (TInv I hI (real := real) invF words Site (MH e s)) (FinR (real := real) e s) :=
    fun u t _ hT hc => lastR I hI hCL hS4 hP hClean hDraws e hok hro s h0.1.2 u t hT hc
  refine ⟨trace_run (UserCycle real invF) e.pcAt fastLen
            (TInv I hI (real := real) invF words Site (MH e s)) (FinR (real := real) e s)
            (by decide) hbody hlast hprog s hpc h0',
          trace_all (UserCycle real invF) e.pcAt fastLen
            (TInv I hI (real := real) invF words Site (MH e s)) (FinR (real := real) e s)
            (by decide) hbody hlast s hpc h0',
          fun m hm t hr => ?_⟩
  have h := trace_prefix (UserCycle real invF) e.pcAt fastLen
    (TInv I hI (real := real) invF words Site (MH e s)) hbody hr 0 (by simp only [fastLen] at hm ⊢; omega) hpc h0'
  rw [Nat.zero_add] at h
  exact h.1

end Run

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
