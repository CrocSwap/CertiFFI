/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Evidence.Join
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Start
public import CertiFFI.Programs.Signer.Function.Runtime.Link.ExercisePath
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferFramed
open IsaWitness.Release.Export.S3RebuildCfg (cfgCarry_of_hyp rLocs_sub rebuildLocs)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Translate_PropsWalk modelFacts_ForArch step_StepFacts)
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open CertiFFI.Card.Interrupt.Entry (HostCfg)
open ProgramWitness ArchWitness OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Card.OS.Standard.Call IsaWitness.Std OSWitness.Linux.SealK
open CertiFFI.Programs.Signer.Function.Card.LessThanBit LinkConsumers
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open CertiFFI.Card.Rules.Release.Export
open S3Rebuild S3RebuildCfg CycleKeepsUserSplitPL CycleKeepsUserSplitPT IsaWitness.Release.Export.SveV1Closed
set_option autoImplicit false
attribute [local instance] step_StepFacts modelFacts_ForArch arch_ArchFacts_Translate_PropsWalk
open ArmFull ArmFull.Functions CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CycleKeepsUser CycleKeepsUserOk

theorem system {s : State} {base pa pb : VA} {w : BitVec 32}
    (ready : Ready s base w)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s))
    (normal : ∀ p, p = pa ∨ p = pb → ∀ i < 32,
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (p + 8 + BitVec.ofNat 64 i))
    (agree : Agree rebuildLocs (seeReset state).regs (seeReset s).regs)
    (enc : s.regs.«__ThisInstrEnc» ≠ .__T16) :
    CardEntryS base pa pb s := by
  obtain ⟨c,acc,f,B⟩ := ready.start
  have H := B.H
  have hK := B.hK
  have hC := cfgCarry_of_hyp H
  have ch : IsaWitness.Release.Export.Assumptions.ChipPremises (seeReset s) :=
    ⟨hK.ready.aa64el0, hK.ready.noAArch32Above, hK.ready.implementationParameters,
      hK.ready.securityEncoding,hK.ready.census,hC.intCfg,hC.nonSecure,hC.gcsEnRes0,
      hC.ls64Dep,hC.noMteStoreOnly,hC.mte4PAuth2,⟨hC.esm,hC.pien⟩⟩
  have os : OsMaintainedPremises (seeReset s) :=
    ⟨hK.ready.cfg.software,hK.ready.cfg.debugOff,hK.ready.cfg.catchQuiet,
      hK.ready.cfg.cycleReady,hC.syncCfg,H.memCfg,hC.pmuUserOff,H.noStep,H.hdataBacked⟩
  have run : IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset s) :=
    ⟨H.ready.el0,H.ready.aarch64,H.ready.seeClean,H.ready.noTx,H.hnoReset,H.hnoIllegal⟩
  have feat (a : Feature) : featureAt s.regs a = featureAt state.regs a :=
    (IsaWitness.Std.Cycle.InstrFrame.featureAt_of_agree agree
      (rLocs_sub (.field .FeatureImpl) (by decide +kernel)) a).symm
  have hostNow : HostCfg (seeReset s) := by
    obtain ⟨_,hc⟩ := Option.isSome_iff_exists.mp (dataBacked.cfg 0)
    rw [resetState] at agree
    obtain ⟨reg,hcr,scr⟩ := IsaWitness.Release.Export.CardJoinKit.host_of_rebuildAgree hc agree
    have origin := host (bt := .seal) memory
    refine ⟨reg.trans origin.1,?_,?_⟩
    · change _get_HCR_EL2_Type_TGE ((seeReset s).regs.bank_BitVec_64 .HCR_EL2) = _
      rw [hcr]; exact origin.2.1
    · change _get_SCR_EL3_Type_IRQ ((seeReset s).regs.bank_BitVec_64 .SCR_EL3) = _
      rw [scr]; exact origin.2.2
  refine ⟨sep, fun i hi _ => normal pa (.inl rfl) i hi,fun i hi _ => normal pb (.inr rfl) i hi,
    EntryTransfer.walks_of_ram H.hdataBacked base,hostNow,ch,os,run,B.hcs,hK.emuOff,B.hP,
    EntryTransfer.cfg_of_entry ch os run,ready.next,?_,?_,EntryTransfer.tlb_off H.hdataBacked,enc⟩
  · simp only [feat]; decide +kernel
  · simp only [feat]; decide +kernel

end CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
end
