/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.PremiseM2
public import CertiFFI.Generic.Card.LessThanBitFrame
public import IsaWitness.ModelIface.Step.Export.C2
public import IsaWitness.ModelIface.Arch.Export.S4
public import IsaWitness.ModelIface.Step.Export.CallNoSee
public import IsaWitness.ModelIface.Step.Export.ModelCallsNoSee
public import IsaWitness.Release.Export.CanonDraws
public import IsaWitness.Release.Export.SveV1Closed
public import Sail.AbstractRealRat
public import OSWitness.Standard.V1Cfg
public import OSWitness.Deploy.V1
/-!
# CertiFFI.Programs.Signer.Runtime.CardClosed

The CONCRETE lessThanBit claims (Doug D2042/D2045/D2066), closed over every model premise:
`I := SveV1Closed.I0`, the SveV1Closed instances, `inv := invNoLs64`, `real := Rat` (the card
issues no FP; the `SailReal` instance does not affect it), the five section premises by their
IsaWitness theorems (as `ct0_runs_discharged`), `D :=` the fixed v1 deployment `signerD` (OSW
`v1Deploy` at `chip := gb10Chip F₀`, `agree := gb10Chip_agree`, `maintains := v1Maintains`; built
against osw/surge-vacuity de3800a, D2052/D2055), and `F := SignerFootprint r`.

* `card_v1C'_signer`: the component (`card_v1C'`, `CardLtbV1F … ⊥ 0`) at that instance.
* `card_v1C_launched_closed`: the launched headline (`CardLtbV1Launched` at
  `entryPC := r.base + e_entry`, `AtLaunch := ImageAtLaunch r`).

Remaining hypothesis: `TrustV` / `TrustVL` (rows D-TRUSTV / D-TRUSTVL). CONDITIONAL: the
witness AT this instance (`lb = r.base`, `base = r.base + 0x1a5240`, `F = SignerFootprint r`) is
pending (a witness state with the signer offsets; reviewer-2 D2049); the generic head
`card_v1C'_launched` is witnessed by `trustVL_nonvacuous` (`TrustVLWitness`).
`SignerFootprint` excludes the rseq `kernelFields`, which contain its `zeroFields` (`rseq_cs`).
-/
@[expose] public noncomputable section
open IsaWitness.Std UserView OSWitness.Machine OSWitness.Contract OSWitness.Deploy
open CertiFFI.Generic.Card CertiFFI.Generic.Card.LessThanBit
open OSWitness.Linux (linuxOS)

namespace CertiFFI.Programs.Signer.Runtime
set_option autoImplicit false

/-- **The signer card footprint** (boss 00:20Z): the user (low-half) bytes the environment keeps
during a card window, i.e. every low-half byte except the vvar pages (kernel timekeeping writes
them) and the kernel-written fields of the main thread's `struct rseq`. Evidence that no other
environment write touches it during the window: D-TRUSTV (ViewKept/LinuxQuiet; lazy-free pages
need no `MADV_FREE` by the signer). -/
def SignerFootprint (r : LaunchRecord) (va : VA) : Prop :=
  va.getLsbD 55 = false ∧ ¬ InRange r.vvar OSWitness.Linux.vvarLen va ∧
    ¬ InBuffers (OSWitness.Linux.linuxRseq r.rseqArea).kernelFields va

/-- The footprint is in the low half (citation condition of the frame card). -/
theorem signerFootprint_lowHalf (r : LaunchRecord) : LowHalfFootprint (SignerFootprint r) :=
  fun _ h => h.1

/-- **The fixed v1 deployment** of the signer (OSW `v1Deploy`, D2052/D2055 form): GB10 chip at
the measured EL0 ID view `F₀`, its agreement theorem, `v1Maintains`. `path`, `fp`, `F₀`,
`Executes` are the deployment's parameters. -/
abbrev signerD (r : LaunchRecord) (path : List UInt8) (fp : State → List Buffer)
    (F₀ : ArmFull.Feature → Bool) (E : RealRun → Prop) : DeploymentConstraints r.os :=
  OSWitness.Deploy.V1.v1Deploy r.os path fp (OSWitness.Standard.V1Cfg.gb10Chip F₀)
    (OSWitness.Standard.V1Cfg.gb10Chip_agree F₀ _)
    (fun _ _ _ hR hQ hC hE => OSWitness.Standard.V1Cfg.v1Maintains hR hQ hC hE) E

section Closed
open IsaWitness.Release.Export.SveV1Closed
open IsaWitness.Release.Export
attribute [local instance] missingSysValid modelFacts_ForArch modelFacts_Kit_Memory_Security
attribute [local instance] arch_ArchFacts_Translate arch_ArchFacts_Translate_PropsWalk
attribute [local instance] arch_ArchFacts_Fetch_FetchWord step_S3ExecSet step_S3ExecChain
attribute [local instance] step_S3MemHelpers arch_S3Fetch modelFacts_Add_PairReads
attribute [local instance] arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_WpDet
attribute [local instance] arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre
attribute [local instance] arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp
attribute [local instance] arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail
attribute [local instance] arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchControl
attribute [local instance] s3V2Top_Facts s3V2Top_Leaves arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] arch_ArchFacts_Exception_RestoreComposeMono modelFacts_Model_EndOfDecode
attribute [local instance] arch_ArchFacts_Debug_Off_Pmu step_UserEndFrame
attribute [local instance] modelFacts_Model_LocFrame_Restore step_S3Undef arch_S3ProfileOff
attribute [local instance] arch_S3Interrupt step_S3SyncEnd step_StepFacts
attribute [local instance] arch_ArchFacts_Debug_Config arch_ArchFacts_Exception_AbortHandoff_Part1
attribute [local instance] arch_ArchFacts_Exception_EntryCatchRuns
attribute [local instance] arch_ArchFacts_Exception_EntryIesbObserved
attribute [local instance] arch_ArchFacts_Exception_EntryInterruptRoutes
attribute [local instance] arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open

/-- **The component, concrete**: `card_v1C'` at the closed instance, `D := signerD`,
`F := SignerFootprint r`, the signer's card base `r.base + 0x1a5240` and seal offset `0x12e91c`.
Premise: `TrustV` (D-TRUSTV). -/
theorem card_v1C'_signer (r : LaunchRecord) (path : List UInt8) (fp : State → List Buffer)
    (F₀ : ArmFull.Feature → Bool) (E : RealRun → Prop) (img : Abi.Image)
    (hTV : TrustV r.vvar r.vdso r.fa Rat (signerD r path fp F₀ E) r.tidOf r.main
      (SignerFootprint r) (r.base + 0x1a5240#64) r.base img 0x12e91c) :
    CardLtbV1F I0 hI0 Words.invNoLs64 (real := Rat) r.vvar r.vdso r.fa
      (signerD r path fp F₀ E) r.tidOf r.main (SignerFootprint r) (r.base + 0x1a5240#64) r.base
      img 0x12e91c flow (fun _ => False) 0 :=
  card_v1C' I0 hI0 Words.invNoLs64 IsaWitness.Export.C2.cfgAtControlLocal
    IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (CanonDraws.canon_seeClean I0 hI0)
    (CanonDraws.canon_drawsSafe I0 hI0 Rat)
    (r.base + 0x1a5240#64) r.base img rfl 0x12e91c (signerFootprint_lowHalf r) hTV

/-- **The launched headline, concrete** (D2042): the Card head `CardLtbV1Launched` at the closed
instance, `D := signerD`, `F := SignerFootprint r`, launched at `r.base + e_entry` with the
signer image. Premise: `TrustVL` (D-TRUSTVL). CONDITIONAL (see module). -/
theorem card_v1C_launched_closed (r : LaunchRecord) (path : List UInt8)
    (fp : State → List Buffer) (F₀ : ArmFull.Feature → Bool) (E : RealRun → Prop)
    (img : Abi.Image)
    (hTV : TrustVL r.vvar r.vdso r.fa Rat (signerD r path fp F₀ E) r.tidOf r.main
      (SignerFootprint r) (r.base + 0x1a5240#64) r.base img 0x12e91c
      (r.base + BitVec.ofNat 64 SignerImage.entryOff) (ImageAtLaunch r)) :
    CardLtbV1Launched I0 hI0 Words.invNoLs64 (real := Rat) r.vvar r.vdso r.fa
      (signerD r path fp F₀ E) r.tidOf r.main (SignerFootprint r) (r.base + 0x1a5240#64) r.base
      img 0x12e91c flow (fun _ => False) 0 (r.base + BitVec.ofNat 64 SignerImage.entryOff)
      (ImageAtLaunch r) :=
  card_v1C'_launched I0 hI0 Words.invNoLs64 IsaWitness.Export.C2.cfgAtControlLocal
    IsaWitness.Export.S4.s4_fetchInstr
    ⟨IsaWitness.Export.CallNoSee.primNoSee_call
      IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
    (CanonDraws.canon_seeClean I0 hI0)
    (CanonDraws.canon_drawsSafe I0 hI0 Rat)
    (r.base + 0x1a5240#64) r.base img rfl 0x12e91c (signerFootprint_lowHalf r) hTV

end Closed
end CertiFFI.Programs.Signer.Runtime
