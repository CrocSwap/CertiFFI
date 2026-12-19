/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HS3
public import CertiFFI.Card.Rules.Release.Export.LineCert.NextAt
public import CertiFFI.Card.Rules.Release.Export.SvebViewKeep
/-!
# `Release.TwoRun.CalleeSummary.Push.HN`: the push trace's next-word facts (D2309 C1)

`MP e s0 k s`: the trace invariant with the PC (`s.PC = e.pcAt k`), the `M` of
`TraceRun.trace_user_run` for push. `hN_at`: after step `k` (`k + 1 < 19`), the word at the next
PC is `words (k + 1)` and `NextWordFacts` holds at `seeReset t` (`LineCert.nextWordFacts_at`),
from the code image `Inv.code`, the entry configuration (`Inv.cfg`, `cfgAt_sameHalf`) and closed
per-word facts (`WordStatic`, the bytes' word, the PC's alignment and VA half).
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
open IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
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

/-- The push trace invariant with the PC. -/
def MP (e : Ent) (s0 : State) (k : Nat) (s : State) : Prop := s.regs._PC = e.pcAt k ∧ Inv e s0 k s

/-- **The next word's facts after step `k`.** -/
theorem hN_at (e : Ent) (hok : e.Ok) (s0 : State) (k : Nat) (s t : State)
    (hk : k + 1 < fastLen) (hT : TInv I hI (real := real) invF words Site (MP e s0) k s)
    (hc : UserCycle real invF s t) (hst : LineCert.WordStatic (words (k + 1)))
    (hw : CodeFetchView.codeWord (img (4 * idx (k + 1))) (img (4 * idx (k + 1) + 1))
      (img (4 * idx (k + 1) + 2)) (img (4 * idx (k + 1) + 3)) = words (k + 1))
    (hcl : 4 * idx (k + 1) + 3 < codeLen)
    (hal : (e.pc0 + BitVec.ofNat 64 (4 * idx (k + 1))).toNat % 4 = 0)
    (hlo1 : (e.pc0 + BitVec.ofNat 64 (4 * idx (k + 1))).getLsbD 55 = false)
    (hlo0 : (e.pc0 + BitVec.ofNat 64 (4 * idx k)).getLsbD 55 = false) :
    ∃ e0 e1 e2 e3 : BitVec 8, CodeFetchView.codeWord e0 e1 e2 e3 = words (k + 1) ∧
      NextWordFacts invF (seeReset t) e0 e1 e2 e3 := by
  obtain ⟨⟨hpc, hInv⟩, hR, hq⟩ := hT
  obtain ⟨hpc', hInv'⟩ := hMall I hI hCL hS4 hP hClean hDraws e hok s0 k s t hk hpc
    ⟨hInv, hR, hq⟩ hc
  have hpct : t.regs._PC = e.pc0 + BitVec.ofNat 64 (4 * idx (k + 1)) := by
    rw [hpc', e.pcAt_lt hk]
  have hpcs : s.regs._PC = e.pc0 + BitVec.ofNat 64 (4 * idx k) := by
    rw [hpc, e.pcAt_lt (by omega)]
  refine ⟨_, _, _, _, hw, LineCert.nextWordFacts_at I hI invF words Site (fun _ _ h => h) k s t hR
    (havL I hI hCL hS4 hP hClean hDraws k hk) hc (by rw [hpct]; exact hal) hst hw ?_ ?_ ?_⟩
  · show t.regs._PC.getLsbD 55 = s.regs._PC.getLsbD 55
    rw [hpct, hpcs, hlo1, hlo0]
  · show CodeFetchView.CodeAtPC (seeReset t) t.regs._PC _ _ _ _
    rw [hpct]
    exact hInv'.code.codeAt hcl
  · intro c hc' a ha i hi
    have hcfg : Translate.cfgAt (seeReset t) (e.pc0 + BitVec.ofNat 64 (4 * idx (k + 1))) =
        some c := by
      rw [SvebViewKeep.cfgAt_sameHalf (seeReset t) _ (e.pc0 + BitVec.ofNat 64 (4 * idx k))
        (by rw [hlo1, hlo0]), hInv'.cfg, ← hInv.cfg, ← hpcs]
      exact hc'
    have ha' : a ∈ (Translate.translate c (Translate.memOf (seeReset t))
        IsaWitness.Std.UserView.fetchAccess (e.pc0 + BitVec.ofNat 64 (4 * idx (k + 1)))).reads := by
      rw [← hpct]
      exact ha
    exact hInv'.code.backed (by omega) c hcfg a ha' i hi

end HM
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
