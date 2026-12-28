/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitClose
public import CertiFFI.Programs.Signer.Function.Deploy.ContractClaims
/-!
# CertiFFI.Programs.Signer.Function.Card.ContractCard

Contract phase C1b (claim first): the card-level contract claims as OPEN statements, at the closed
model instance of `LessThanBitClose` (`I0`, `inv := Words.invNoLs64`, `real := Rat`).

* `cardLaunchedClosed`: the launched headline `CardLtbV1Launched` (D2118 sibling form) at that
  instance, with the citable `flow` / trivial-frame relations of `card_v1C'_launched`.
* `card_v1C'_launched_nc_claim` (claim 3): the same headline from the NON-CALL `TrustVLNC` (Doug
  D2: the card's window takes no synchronous entry, so the guard is met by the card itself).
* `card_v1C_contract_claim` (claim 4): the program composition: `Contract` ∧ the program's facts
  and behaviour → the launched headline at the program's card (claims 2 and 3).

The launch pin is per program (reviewer-2 (b), interim until OSW names the launched executable;
intended form `∀ P, LaunchedAs P x → ImageAtLaunchP …`, OPEN).
-/
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open)
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Debug_Off_Pmu arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_ArchFacts_Fetch_FetchControl arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchWord arch_ArchFacts_Translate arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_L2_TopFull arch_ArchFacts_Translate_PropsWalk arch_ArchFacts_Translate_WpDet arch_S3Fetch arch_S3Interrupt arch_S3ProfileOff missingSysValid modelFacts_Add_PairReads modelFacts_ForArch modelFacts_Kit_Memory_Security modelFacts_Model_EndOfDecode modelFacts_Model_LocFrame_Restore s3V2Top_Facts s3V2Top_Leaves step_S3ExecChain step_S3ExecSet step_S3MemHelpers step_S3SyncEnd step_S3Undef step_StepFacts step_UserEndFrame)
@[expose] public noncomputable section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.ContractCard
open IsaWitness.Std IsaWitness.Std.UserView OSWitness.Machine OSWitness.Contract
open OSWitness.Standard OSWitness.Deploy
open OSWitness.Linux (linuxOS)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Deploy
section Inst
open IsaWitness.Release.Export.SveV1Closed
attribute [local instance] missingSysValid
attribute [local instance] modelFacts_ForArch
attribute [local instance] modelFacts_Kit_Memory_Security
attribute [local instance] arch_ArchFacts_Translate
attribute [local instance] arch_ArchFacts_Translate_PropsWalk
attribute [local instance] arch_ArchFacts_Fetch_FetchWord
attribute [local instance] step_S3ExecSet
attribute [local instance] step_S3ExecChain
attribute [local instance] step_S3MemHelpers
attribute [local instance] arch_S3Fetch
attribute [local instance] modelFacts_Add_PairReads
attribute [local instance] arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] arch_ArchFacts_Translate_WpDet
attribute [local instance] arch_ArchFacts_Translate_L2_Loop
attribute [local instance] arch_ArchFacts_Translate_L2_Pre
attribute [local instance] arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] arch_ArchFacts_Translate_L2_Igp
attribute [local instance] arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] arch_ArchFacts_Translate_L2_Tail
attribute [local instance] arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] arch_ArchFacts_Fetch_FetchControl
attribute [local instance] s3V2Top_Facts
attribute [local instance] s3V2Top_Leaves
attribute [local instance] arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] modelFacts_Model_EndOfDecode
attribute [local instance] arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] step_UserEndFrame
attribute [local instance] modelFacts_Model_LocFrame_Restore
attribute [local instance] step_S3Undef
attribute [local instance] arch_S3ProfileOff
attribute [local instance] arch_S3Interrupt
attribute [local instance] step_S3SyncEnd
attribute [local instance] step_StepFacts
attribute [local instance] arch_ArchFacts_Debug_Config
attribute [local instance] arch_ArchFacts_Exception_AbortHandoff_Part1
attribute [local instance] arch_ArchFacts_Exception_EntryCatchRuns
attribute [local instance] arch_ArchFacts_Exception_EntryIesbObserved
attribute [local instance] arch_ArchFacts_Exception_EntryInterruptRoutes
attribute [local instance] arch_ArchFacts_Exception_IntHookEl0
attribute [local instance] arch_Fetch_Receipt_Lo32_Open

/-- The launched headline at the closed instance (the conclusion of
`LessThanBitClose.card_v1C'_launched_closed`). -/
def cardLaunchedClosed (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tidOf : Nat → Nat) (main : Nat)
    (F : VA → Prop) (base lb : BitVec 64) (img : IsaWitness.Std.UserView.Abi.Image)
    (sealOff : Nat) (entryPC : VA) (AtLaunch : (linuxOS vvar vdso fa).K → State → Prop) : Prop :=
  CardLtbV1Launched (real := Rat) IsaWitness.Release.Export.SveV1Closed.I0
    IsaWitness.Release.Export.SveV1Closed.hI0 Words.invNoLs64 vvar vdso fa D tidOf main F base lb
    img sealOff flow (fun _ => False) 0 entryPC AtLaunch

/-- **OPEN (claim 3).** The launched headline from the non-call `TrustVLNC`. -/
def card_v1C'_launched_nc_claim : Prop :=
  ∀ (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tidOf : Nat → Nat) (main : Nat)
    (F : VA → Prop) (base lb : BitVec 64) (img : IsaWitness.Std.UserView.Abi.Image)
    (sealOff : Nat) (entryPC : VA) (AtLaunch : (linuxOS vvar vdso fa).K → State → Prop),
    ∀ (_hFlow : CertiFFI.Card.LowHalfFootprint F)
      (_hTV : TrustVLNC vvar vdso fa Rat D tidOf main F base lb img sealOff entryPC AtLaunch),
    cardLaunchedClosed vvar vdso fa D tidOf main F base lb img sealOff entryPC AtLaunch

/-- **OPEN (claim 4).** The contract, a launcher, and a program's facts and behaviour give the
launched headline at the program's card. Cited only with `L` and `P` concrete (reviewer-2 (a)). -/
def card_v1C_contract_claim : Prop :=
  ∀ (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tidOf : Nat → Nat) (main : Nat)
    (L : Launcher) (b : VA) (P : CertiFFI.Abi.ProgramFacts) (F : VA → Prop),
    ∀ (_hOk : P.Ok) (_hL : LaunchOK b P) (_hF : FootprintOK vvar F)
      (_hB : ProgBehaviour vvar vdso fa Rat D tidOf main L b P F)
      (_hC : Contract vvar vdso fa Rat D tidOf main L
        (fun x k0 ys => LaunchPin vvar vdso fa main (b + BitVec.ofNat 64 P.entryOff)
          (ImageAtLaunchP vvar vdso fa b P) x k0 ys [])),
    cardLaunchedClosed vvar vdso fa D tidOf main F (b + BitVec.ofNat 64 P.card.entry) b
      (cardImage P) P.sealOff (b + BitVec.ofNat 64 P.entryOff) (ImageAtLaunchP vvar vdso fa b P)

end Inst
end CertiFFI.Programs.Signer.Function.Card.ContractCard
