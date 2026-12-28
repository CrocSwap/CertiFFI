/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.TraceRun
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FrameHop
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FrameQuiet
/-! Trace composition from concrete cycle frames. In particular, the word's whole call kind
need not have a common frame if the executed instruction has one. -/
open IsaWitness.Release.Export.CardCycle (FormRunOkAt)
open IsaWitness.Release.Export.CardNoRetry (NonRaiserWord)
open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildLocs)
open IsaWitness.Release.Export.SvebM1b (next_btypeNext)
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

theorem trace_framed_run (pcs : Nat → BitVec 64) (n : Nat) (hn : 0 < n)
    (M : Nat → State → Prop) (Fin : State → Prop)
    (harm : ∀ k, k < n → ∀ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc → Site k u →
      FormRunOkAt real inv u (words k))
    (hnr : ∀ k, k < n → NonRaiserWord (words k) = true)
    (hframe : ∀ k s t, k < n →
      TInv I hI (real := real) inv words Site M k s → UserCycle real inv s t →
      Agree rebuildLocs (seeReset s).regs t.regs ∧
        (k + 1 < n → (seeReset t).regs.PSTATE.BTYPE = 0#2))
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
    (hlast : ∀ s t, s.regs._PC = pcs (n - 1) →
      TInv I hI (real := real) inv words Site M (n - 1) s → UserCycle real inv s t → Fin t)
    (s : State) (hpc : s.regs._PC = pcs 0) (h0 : TInv I hI (real := real) inv words Site M 0 s) :
    (∃ t, RunG (UserCycle real inv) n s t ∧ Fin t) ∧
      ∀ t, RunG (UserCycle real inv) n s t → Fin t := by
  have hR : ∀ k s t, k + 1 < n → TInv I hI (real := real) inv words Site M k s →
      UserCycle real inv s t → Ready I hI (real := real) inv words Site (k + 1) (seeReset t) ∧
        QuietPend t.regs := by
    intro k s t hk hT hc
    obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI inv words Site k s hT.2.1
    obtain ⟨raw, bt⟩ := hframe k s t (by omega) hT hc
    obtain ⟨e0, e1, e2, e3, hw, N⟩ := hN k s t hk hT hc
    obtain ⟨db, -⟩ := Step.hops_of_frame B raw hc
    obtain ⟨c', acc', sF', B'⟩ := S3RebuildFromFrame.rebuild B raw hc db N
    exact ⟨ready_of_start I hI inv words Site (k + 1) t B' hw N
      (hS k s t c' acc' sF' hk hT hc (hw ▸ B') (bt hk)) (next_btypeNext hc) (bt hk),
      Step.quiet_of_frame B raw hc hT.2.2⟩
  have hbody : TraceBody (UserCycle real inv) pcs n (TInv I hI (real := real) inv words Site M) :=
    fun k s t hk hpc hT hc =>
      ⟨(hM k s t hk hpc hT hc).1, (hM k s t hk hpc hT hc).2, hR k s t hk hT hc⟩
  have hprog : TraceProg (UserCycle real inv) pcs n (TInv I hI (real := real) inv words Site M) :=
    fun k s hk _ hT => ready_prog I hI inv words Site k (harm k hk) (hnr k hk) s hT.2.1 hT.2.2
  exact ⟨trace_run _ pcs n _ Fin hn hbody hlast hprog s hpc h0,
    trace_all _ pcs n _ Fin hn hbody hlast s hpc h0⟩

end TraceRun
end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
