/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitFrame
public import CertiFFI.Programs.Signer.Function.SpecProof.Proofs
/-!
# CertiFFI.Programs.Signer.Spec.CardLessThanBit

`ltbSpec_v1S`: the citable lessThanBit card in the spec's terms. `card_v1C` (Generic) concludes the
statement `CardLtbV1 … flow …` (X0 = the card's own `flow` of the limbs); `ltbSpec_v1S` concludes
`CardLtbV1 … specRes …`, X0 = the source function's value
`(Secp256k1.Words.lessThanBit ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩).toBitVec`, through `flow_eq` (the
card's `flow` is the spec's `lessThanBitFlow`, `rfl`) and `Words.lessThanBitFlow_eq`
(`cardLtbV1_spec`, for any frame).

Placement (C-generic, C-thin): a Generic module may not import Programs, and a Programs lane may
import another lane only through an Interface module; Generic is importable from anywhere. So the
composition sits in the Spec lane, next to `Proofs`, and states `flow_eq` again (as `rfl`) rather
than importing it from the Function lane. Premises are `card_v1C`'s, unchanged: `TrustV` and the
five model facts.
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.CardCycle CertiFFI.Card.Rules.Release.Export.CardNoRetry
open CertiFFI.Card.Rules.Release.Export.CardNoRetryG
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open CertiFFI.Card.OS.Standard.V1Join


namespace CertiFFI.Programs.Signer.Function.SpecProof.CardLessThanBit
open CertiFFI.Programs.Signer.Spec
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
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

/-- The card's `flow` is the spec's compiled data flow, which returns the source's value. -/
private theorem flow_spec (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    CertiFFI.Programs.Signer.Function.Card.LessThanBit.flow a0 a1 a2 a3 b0 b1 b2 b3 =
      (Secp256k1.Words.lessThanBit ⟨⟨a0⟩, ⟨a1⟩, ⟨a2⟩, ⟨a3⟩⟩ ⟨⟨b0⟩, ⟨b1⟩, ⟨b2⟩, ⟨b3⟩⟩).toBitVec :=
  (rfl : Secp256k1.Words.lessThanBitFlow a0 a1 a2 a3 b0 b1 b2 b3 = _).symm.trans
    (Secp256k1.Words.lessThanBitFlow_eq ⟨a0⟩ ⟨a1⟩ ⟨a2⟩ ⟨a3⟩ ⟨b0⟩ ⟨b1⟩ ⟨b2⟩ ⟨b3⟩)

/-- The spec's result on the limbs: the source function `Secp256k1.Words.lessThanBit`. -/
def specRes (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) : BitVec 64 :=
  (Secp256k1.Words.lessThanBit ⟨⟨a0⟩, ⟨a1⟩, ⟨a2⟩, ⟨a3⟩⟩ ⟨⟨b0⟩, ⟨b1⟩, ⟨b2⟩, ⟨b3⟩⟩).toBitVec

private theorem flow_eq_specRes : CertiFFI.Programs.Signer.Function.Card.LessThanBit.flow = specRes := by
  funext a0 a1 a2 a3 b0 b1 b2 b3; exact flow_spec a0 a1 a2 a3 b0 b1 b2 b3

open OSWitness.Linux (linuxOS) in
/-- `CardLtbV1` with X0 = the card's `flow` is `CardLtbV1` with X0 = the spec's `lessThanBit`, for
any frame `Fr` and own-writes `Ow` (so it carries over to `CardLtbV1F`). -/
private theorem cardLtbV1_spec {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {D : DeploymentConstraints (linuxOS vvar vdso fa)} {tidOf : Nat → Nat} {main : Nat}
    {F : VA → Prop} {base lb : BitVec 64} {img : CertiFFI.Card.Rules.Std.UserView.Abi.Image} {sealOff : Nat}
    {Fr : (linuxOS vvar vdso fa).K → UserSide → (linuxOS vvar vdso fa).K → UserSide → Prop}
    {Ow : UserSide → UserSide → UserSide → Prop}
    (h : CardLtbV1 I hI inv vvar vdso fa D tidOf main F base lb img sealOff
      CertiFFI.Programs.Signer.Function.Card.LessThanBit.flow Fr Ow) :
    CardLtbV1 I hI inv vvar vdso fa D tidOf main F base lb img sealOff specRes Fr Ow := by
  rwa [flow_eq_specRes] at h

open OSWitness.Linux (linuxOS) in
include hCL hS4 hP hClean hDraws in
/-- **The lessThanBit card in spec terms**: `CardLtbV1` with X0 = `Secp256k1.Words.lessThanBit` on
the limbs (`specRes`), with `card_v1C`'s frame and own-writes (vacuous for now). Post-seal entries
only (`Sealed`). Premises: `TrustV` and the five model facts, as `card_v1C`. -/
private theorem ltbSpec_v1S {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {D : DeploymentConstraints (linuxOS vvar vdso fa)} {tidOf : Nat → Nat} {main : Nat}
    {F : VA → Prop} (base lb : BitVec 64) (img : CertiFFI.Card.Rules.Std.UserView.Abi.Image)
    (hfull : inv = Words.invNoLs64) (sealOff : Nat)
    (hTV : TrustV vvar vdso fa real D tidOf main F base lb img sealOff) :
    CardLtbV1 I hI inv vvar vdso fa D tidOf main F base lb img sealOff specRes (fun _ _ _ _ => True)
      (fun _ _ _ => True) :=
  cardLtbV1_spec I hI inv (card_v1C I hI inv hCL hS4 hP hClean hDraws base lb img hfull sealOff hTV)

open OSWitness.Linux (linuxOS) in
include hCL hS4 hP hClean hDraws in
/-- **The lessThanBit card in spec terms, with its frame**: `CardLtbV1F` with X0 =
`Secp256k1.Words.lessThanBit` on the limbs (`specRes`), no writable region (`fun _ => False`) and
stack depth 0, from `card_v1C'`. Side condition `hFlow`: the frame region `F` is in the low half.
Premises: `TrustV` and the five model facts, as `card_v1C'`. -/
private theorem ltbSpec_v1S' {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {D : DeploymentConstraints (linuxOS vvar vdso fa)} {tidOf : Nat → Nat} {main : Nat}
    {F : VA → Prop} (base lb : BitVec 64) (img : CertiFFI.Card.Rules.Std.UserView.Abi.Image)
    (hfull : inv = Words.invNoLs64) (sealOff : Nat)
    (hFlow : ∀ va, F va → va.getLsbD 55 = false)
    (hTV : TrustV vvar vdso fa real D tidOf main F base lb img sealOff) :
    CardLtbV1F I hI inv vvar vdso fa D tidOf main F base lb img sealOff specRes (fun _ => False)
      0 :=
  cardLtbV1_spec I hI inv
    (card_v1C' I hI inv hCL hS4 hP hClean hDraws base lb img hfull sealOff hFlow hTV)

end CertiFFI.Programs.Signer.Function.SpecProof.CardLessThanBit
