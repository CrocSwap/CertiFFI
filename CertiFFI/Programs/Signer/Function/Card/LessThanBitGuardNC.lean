/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitJoinNC
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EnvJoin
/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBitGuardNC

Contract W4 support (D2158 guard (i'), reviewer-2 MED-1 / burn-3 C1): from a card LINE state
(`LinuxQuiet ∧ BodyXV`, rseq-isolated record, `Fc ⊆ F`), NO step has a `PredT`-good synchronous
decomposition: every env chain to a `PredT`-good endpoint ends in a body state (`card_hEnv`),
whose entries are interrupts (`irq_of_bodyV`). The one-step form of `card_v1TNC`'s `hNC`.
-/
public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.CardCycle CertiFFI.Card.Rules.Release.Export.CardNoRetry
open CertiFFI.Card.Rules.Release.Export.CardNoRetryG
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open CertiFFI.Card.OS.Standard.V1Join

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
set_option linter.unusedSectionVars false
set_option autoImplicit false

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
  [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
  [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)

include hCL hS4 hP hClean hDraws in
/-- **One-step guard from a line state.** -/
theorem line_noStepSyncP {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {D : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa)} {tidOf : Nat → Nat}
    {main : Nat} {F : VA → Prop} (base : BitVec 64) (hfull : inv = Words.invNoLs64)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) {k : OSWitness.Linux.LinuxK} {s : State}
    {k' : OSWitness.Linux.LinuxK} {s' : State}
    (hq : LinuxQuiet (tidOf main) F k (userSide s))
    (hB : BodyXV I hI inv (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3
      base g0 s)
    (hiso : RseqCsIsolated (tidOf main) k) (hFc : ∀ va, InFc base g0.x0 g0.x1 va → F va) :
    ¬ CertiFFI.Programs.Signer.Function.Deploy.StepSyncP (OSWitness.Linux.linuxOS vvar vdso fa) real D
      (tidOf main)
      (CertiFFI.Programs.Signer.Function.Deploy.PredT (OSWitness.Linux.linuxOS vvar vdso fa) F base g0.x0 g0.x1)
      k s k' s' := by
  subst hfull
  rintro ⟨kp, p, t, hc, hPr, he, hsync, -⟩
  have hBp := (card_hEnv I hI _ hCL hS4 hP hClean hDraws base rfl a0 a1 a2 a3 b0 b1 b2 b3 g0
    ⟨hq, hB⟩ hc hFc (fun hel => ⟨(hPr hel).1, (hPr hel).2.1, (hPr hel).2.2,
      (quiet_envChain hc hq hiso).1⟩)).2
  obtain ⟨⟨m, hm, hpc, hInv, -⟩, hh⟩ := hBp
  exact (irq_of_bodyV I hI _ hS4 a0 a1 a2 a3 b0 b1 b2 b3 base g0 p t ⟨⟨m, hm, hpc, hInv⟩, hh⟩
    he).2 hsync

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
