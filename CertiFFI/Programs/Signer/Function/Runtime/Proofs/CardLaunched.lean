/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SignerLaunched
public import CertiFFI.Generic.Card.LessThanBitFrame
/-!
# CertiFFI.Programs.Signer.Runtime.CardLaunched

`card_v1C_launched`: `card_v1C'` (the frame card) with `TrustV` cited at the launch record
(`lb := r.base`) together with
`SignerLaunched` gives, for every admitted run, a v1 view such that, if the run is launched at
`r.base` (launch PC = `r.base + e_entry`), its launch state holds the signer image AND the card
statement holds of the same view (burn-3 MED: the per-entry facts are scoped to the runs
`SignerLaunched` pins to image 07fea54d at `r.base`).
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Release.Export.SvebM1b
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.CardCycle IsaWitness.Release.Export.CardNoRetry
open IsaWitness.Release.Export.CardNoRetryG
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open OSWitness.Standard.V1Join


open CertiFFI.Generic.Card.LessThanBit
open OSWitness.Standard.Call
open OSWitness.Linux (linuxOS)

namespace CertiFFI.Programs.Signer.Runtime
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
/-- **The lessThanBit card at the launched signer.** `TrustV` at the launch record (`lb :=
r.base`) and `SignerLaunched`: for every admitted run there is a v1 view such that, if the run's
launch PC is the signer entry at `r.base`, its launch state holds the signer image and the card
statement WITH its frame (`CardLtbV1Body` at `CardFrame space F ⊥ 0` / `CardOwnWrites ⊥ sp0 0`,
as `card_v1C'`) holds of the view. Side condition `hFlow`: `F` lies in the low half. -/
theorem card_v1C_launched (r : LaunchRecord) {D : DeploymentConstraints r.os}
    {F : VA → Prop} (base : BitVec 64) (img : IsaWitness.Std.UserView.Abi.Image)
    (hfull : inv = Words.invNoLs64) (sealOff : Nat)
    (hFlow : ∀ va, F va → va.getLsbD 55 = false)
    (hTV : TrustV r.vvar r.vdso r.fa real D r.tidOf r.main F base r.base img sealOff)
    (hSL : SignerLaunched r real D) :
    ∀ x, D.Executes x → ∃ k0 ys ks,
      OSWitness.Standard.SeqViewV1Data r.os real D r.tidOf r.main x k0 ys ks ∧
      ∀ s0, prevState x r.main ys 0 = some s0 →
        (callProj r.os (.running k0 s0)).pc = r.base + BitVec.ofNat 64 SignerImage.entryOff →
        ImageAtLaunch r k0 s0 ∧
          CardLtbV1Body I hI inv r.vvar r.vdso r.fa D r.tidOf r.main F base r.base img sealOff
            flow
            (CertiFFI.Generic.Card.CardFrame (linuxOS r.vvar r.vdso r.fa).space F
              (fun _ => False) 0)
            (fun u0 => CertiFFI.Generic.Card.CardOwnWrites (fun _ => False) (abiView u0).sp 0)
            x k0 ys ks := by
  intro x hx
  obtain ⟨k0, ys, ks, hV, hB⟩ :=
    card_v1C' I hI inv hCL hS4 hP hClean hDraws base r.base img hfull sealOff hFlow hTV x hx
  exact ⟨k0, ys, ks, hV, fun s0 h0 hpc => ⟨hSL x hx k0 ys ks hV s0 h0 hpc, hB⟩⟩

end CertiFFI.Programs.Signer.Runtime
