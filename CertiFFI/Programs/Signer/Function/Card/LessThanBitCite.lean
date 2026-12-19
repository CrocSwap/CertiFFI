/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitCiteBody
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitCiteDefs
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ResumeJoin
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ResumeUser
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EnvJoin
public import CertiFFI.Card.CardFrame
public import CertiFFI.Card.OS.Standard.V1CallStep
/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBitCite

The citable lessThanBit card at the v1 Linux deployment (l6-prove): `card_v1T` with its two open
inputs discharged, `hRes` by `card_hRes` (user half: tworun `hRes_user`; body invariant carried:
sve-byte `card_hInvK`) and `hEnv` by sve-byte `card_hEnv`. Its only premise is the deployment
premise `TrustV` (plus the model facts every card takes: `hCL hS4 hP hClean hDraws`).
-/
@[expose] public section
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

open OSWitness.Linux (linuxOS) in
include hCL hS4 hP hClean hDraws in
/-- **The lessThanBit card, citable form**: `CardLtbV1` with X0 = the card's `flow` and the trivial
frame and own-writes relations, from `card_v1T` with `card_hRes` and `card_hEnv`. Premise: `TrustV`.
The inventory is `Words.invNoLs64` (the card fetches no LS64 form: `Words.form_noLs64`). Pre-seal
calls are NOT covered (fresh review HIGH-1). With `Fr`, `Ow := True` the frame and own-writes parts
are VACUOUS: this instance is not a frame result (reviewer-2). **NOT CITABLE for any frame claim**
(burn-3 23:00Z); the claim head is `card_v1C'` (`LessThanBitFrame`, `CardLtbV1F … ⊥ 0`). -/
theorem card_v1C {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {D : DeploymentConstraints (linuxOS vvar vdso fa)} {tidOf : Nat → Nat} {main : Nat}
    {F : VA → Prop} (base lb : BitVec 64) (img : CertiFFI.Card.Rules.Std.UserView.Abi.Image)
    (hfull : inv = Words.invNoLs64)
    (sealOff : Nat)
    (hTV : TrustV vvar vdso fa real D tidOf main F base lb img sealOff) :
    CardLtbV1 I hI inv vvar vdso fa D tidOf main F base lb img sealOff flow
      (fun _ _ _ _ => True) (fun _ _ _ => True) := by
  intro x hx'
  obtain ⟨k0, ys, ks, hV, -, h⟩ := card_v1T I hI inv hCL hS4 hP hClean hDraws base lb
    img hfull
    (card_hRes I hI inv base
      (fun a0 a1 a2 a3 b0 b1 b2 b3 g0 k p t s' k' hB he hev hv hFc hR =>
        hRes_user I hI inv hS4 base a0 a1 a2 a3 b0 b1 b2 b3 g0 k p t s' k' hB he hev hv hFc hR)
      (card_hInvK I hI inv hCL hS4 hP hClean hDraws base hfull))
    (card_hEnv I hI inv hCL hS4 hP hClean hDraws base hfull) (fun _ _ _ _ => True)
    (fun _ _ _ _ _ => trivial) (by intros; trivial) (by intros; trivial) (by intros; trivial)
    sealOff (trustVP_of_trustV hTV) x hx'
  refine ⟨k0, ys, ks, hV, ?_⟩
  intro i0 s0 kE a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret hs0 hkE hel0 hU hSeal hFc i hwin hi hnb hns
  obtain ⟨hst, -⟩ := h i0 s0 kE a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret hs0 hkE hel0 hU hSeal hFc i
    hwin hi hnb (fun j h1 h2 s k hs hk hst => hns j h1 h2 s k hs hk
      (hst.imp (fun hr => ⟨hr.1, hr.2.1.2, trivial⟩) id))
  refine ⟨fun s k hsi hki => ?_, fun j s s' k k' kp p => ?_⟩
  · rcases hst s k hsi hki with ⟨hq, hB⟩ | ⟨hpc, hF⟩ | hel
    · exact .inl ⟨hq, hB⟩
    · exact .inr (.inl ⟨hpc, hF.1.2, trivial⟩)
    · exact .inr (.inr hel)
  · exact fun _ _ _ _ _ _ _ _ _ _ _ => trivial

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
