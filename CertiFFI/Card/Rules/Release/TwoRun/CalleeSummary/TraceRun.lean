/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.TraceRunDefs
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild
public import CertiFFI.Card.Rules.Release.Export.LineCert.Progress
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Trace
/-!
# `Release.TwoRun.CalleeSummary.TraceRun`: user-cycle runs along a fixed PC trace (D2309 C)

`LineCert.line_run` for a trace `pcs 0, …, pcs (n - 1)` of arbitrary PCs (branches, calls into
summarized callees and backward branches included), with `words k` the word at `pcs k`.

* `ready_prog`: from `Ready k (seeReset s)` and `QuietPend`, some user cycle (`LineCert.progress`'s
  per-state body, with the arm `harm` and the non-raiser fact `hnr` of `words k`).
* `trace_user_run`: the invariant `TInv M k s` = `M k s`, `Ready k (seeReset s)` and `QuietPend`.
  Body steps from the caller's register/heap half (`hM`), `Ready (k + 1)` from
  `LineCert.rebuild_of_next`, `QuietPend` kept (`hq`); the last step gives `Fin`. Gives the run
  (`trace_run`) and that every run of length `n` ends in `Fin` (`trace_all`).
-/
open IsaWitness.Release.Export.CardCycle (FormRunOkAt)
open IsaWitness.Release.Export.CardNoRetry (NonRaiserWord)
open IsaWitness.Release.Export.CardNoRetryG (progress_of_codeG)
open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs eretTop)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b IsaWitness.Release.Export.CardCycle
open IsaWitness.Release.Export.CardNoRetry IsaWitness.Release.Export.CardNoRetryG
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open CertiFFI.Card.Rules.Release.Export.LineCert CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open IsaWitness.Std.Release

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export
set_option autoImplicit false
set_option linter.unusedSectionVars false

section TraceRun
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
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
  (words : Nat → BitVec 32) (Site : Nat → State → Prop)

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
variable [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]

/-- **Progress at a ready state.** -/
theorem ready_prog (k : Nat)
    (harm : ∀ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc → Site k u →
      FormRunOkAt real inv u (words k))
    (hnr : NonRaiserWord (words k) = true) (s : State)
    (hready : Ready I hI (real := real) inv words Site k (seeReset s)) (hq : QuietPend s.regs) :
    ∃ t, UserCycle real inv s t := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, -, -, hsite, -, -, -, -, hw, hal, -⟩ := hready
  have hIn : IsaWitness.Std.Translate.InScope (seeReset s) (seeReset s).regs._PC acc c0 := by
    cases H.tr <;> assumption
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset s) :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, hal, H.ready.cfg.debugOff.mdscr.1,
      ⟨acc, c0, H.hacc, hIn⟩⟩
  exact progress_of_codeG I hI H hcs hWR hRS hq (words k) hw sc
    (harm _ c0 acc H hsite) hnr

/-- **The trace run at `UserCycle`.** -/
theorem trace_user_run (pcs : Nat → BitVec 64) (n : Nat) (hn : 0 < n)
    (M : Nat → State → Prop) (Fin : State → Prop)
    (harm : ∀ k, k < n → ∀ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc → Site k u →
      FormRunOkAt real inv u (words k))
    (hnr : ∀ k, k < n → NonRaiserWord (words k) = true)
    (hav : ∀ k : Nat, k + 1 < n →
      FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ btLocs) (words k))
    (hw : ∀ k : Nat, k + 1 < n → (words k).extractLsb' 12 20 ≠ eretTop)
    (hN : ∀ (k : Nat) (s t : State), k + 1 < n →
      TInv I hI (real := real) inv words Site M k s → UserCycle real inv s t →
      ∃ e0 e1 e2 e3 : BitVec 8, codeWord e0 e1 e2 e3 = words (k + 1) ∧
        NextWordFacts inv (seeReset t) e0 e1 e2 e3)
    (hS : ∀ (k : Nat) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      k + 1 < n → TInv I hI (real := real) inv words Site M k s →
      UserCycle real inv s t → Start real inv t c acc (words (k + 1)) sF →
      (seeReset t).regs.PSTATE.BTYPE = 0#2 → Site (k + 1) (seeReset t))
    (hM : ∀ k s t, k + 1 < n → s.regs._PC = pcs k →
      TInv I hI (real := real) inv words Site M k s → UserCycle real inv s t →
      t.regs._PC = pcs (k + 1) ∧ M (k + 1) t)
    (hq : ∀ k s t, k < n → s.regs._PC = pcs k →
      TInv I hI (real := real) inv words Site M k s → UserCycle real inv s t →
      QuietPend t.regs)
    (hlast : ∀ s t, s.regs._PC = pcs (n - 1) →
      TInv I hI (real := real) inv words Site M (n - 1) s → UserCycle real inv s t → Fin t)
    (s : State) (hpc : s.regs._PC = pcs 0) (h0 : TInv I hI (real := real) inv words Site M 0 s) :
    (∃ t, RunG (UserCycle real inv) n s t ∧ Fin t) ∧
      ∀ t, RunG (UserCycle real inv) n s t → Fin t := by
  have hR := rebuild_of_next I hI inv words Site n (TInv I hI (real := real) inv words Site M)
    (fun _ _ h => h.2.1) hav hw hN hS
  have hbody : TraceBody (UserCycle real inv) pcs n (TInv I hI (real := real) inv words Site M) :=
    fun k s t hk hpc hT hc =>
      ⟨(hM k s t hk hpc hT hc).1, (hM k s t hk hpc hT hc).2, hR k s t hk hT hc,
        hq k s t (by omega) hpc hT hc⟩
  have hprog : TraceProg (UserCycle real inv) pcs n (TInv I hI (real := real) inv words Site M) :=
    fun k s hk _ hT => ready_prog I hI inv words Site k (harm k hk) (hnr k hk) s hT.2.1 hT.2.2
  exact ⟨trace_run _ pcs n _ Fin hn hbody hlast hprog s hpc h0,
    trace_all _ pcs n _ Fin hn hbody hlast s hpc h0⟩

end TraceRun
end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
