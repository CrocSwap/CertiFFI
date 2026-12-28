/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealEnvironment
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformAlignment

open IsaWitness.Release.Export.OsMaintainedSeeReset (agree_rebuild_seeReset)
open IsaWitness.Release.Export.S3RebuildCfg (noAlignCheck_of_agree)
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Translate modelFacts_Model_LocFrame_Restore step_S3MemHelpers step_StepFacts)
public section
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Card.Interrupt.Entry (HostCfg)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.Rules.Release.Export.OsMaintainedSeeReset
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.SveV1Closed
open OSWitness.Machine OSWitness.Deploy OSWitness.Contract OSWitness.Standard OSWitness.Linux
open IsaWitness.Std IsaWitness.Std.Release IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model ArmFull.Functions
set_option autoImplicit false

/-- Three inputs to SEE reset from the same Linux resume and chip configuration.
No assertion about BTypeNext or the actual placement of the thread follows. -/
theorem resumeInputs {s : State} {k : LinuxK} {tid : Nat}
    (inv : linuxResumeInv s k tid) (chip : ChipConfAt s) :
    IsaWitness.Std.LdstKit.BigEnd.bigEndPre s.regs ∧ Debug.UserCtx s ∧ NonSecureCycle s.regs := by
  have cpu := chip.chip
  exact ⟨⟨inv.1.1, inv.1.2.1, cpu.noAArch32Above, cpu.aa64el0⟩,
    ⟨inv.1.1, inv.1.2.1, cpu.noAArch32Above, cpu.securityEncoding, cpu.aa64el0,
      cpu.census.pmuCounters⟩, cpu.nonSecure⟩

/-- B33.os at a genuine resume only. Deployment placement, quiet observers
and model initialization remain independent inputs. -/
theorem os_resume_chip {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {s : State} {k : LinuxK} {tid cpu : Nat}
    (d : DeploymentConstraints (linuxOS vvar vdso fa))
    (inv : linuxResumeInv s k tid) (chip : ChipConfAt s)
    (quiet : d.observers.Quiet s) (placed : cpu ∈ d.placement.cpus)
    (here : d.chip.onCore cpu s) (off : ModelEmulatorOff s) :
    OsMaintainedPremises (seeReset s) := by
  obtain ⟨be, user, ns⟩ := resumeInputs inv chip
  exact os_resume (k := k) (tid := tid) d inv quiet placed here off be user ns

attribute [local instance] modelFacts_Model_LocFrame_Restore arch_ArchFacts_Translate
  step_S3MemHelpers step_StepFacts

/-- A necessary condition of the Linux contract at an EL20 endpoint.
This uses the contract's noAlignCheck field, so it cannot justify that field. -/
theorem resumeAlignment {s : State} {k : LinuxK} {tid : Nat}
    (inv : linuxResumeInv s k tid) (chip : ChipConfAt s) (host : HostCfg (seeReset s)) :
    _get_SCTLR_EL2_Type_A (Register.SCTLR_EL2.get s.regs) ≠ 1#1 := by
  have be := (resumeInputs inv chip).1
  have h := noAlignCheck_of_agree (agree_rebuild_seeReset s) be.1 be.2.2.1
    ⟨0, inv.2.2.2.2.cfg 0⟩ inv.2.2.2.1.noAlignCheck
  rw [EntryPlatform.alignmentAt host be.1 be.2.2.1] at h
  intro setA
  have bad : _get_SCTLR_EL2_Type_A (Register.SCTLR_EL2.get (seeReset s).regs) = 1#1 := setA
  rw [bad] at h
  contradiction

end CertiFFI.Programs.Signer.Runtime.T3
