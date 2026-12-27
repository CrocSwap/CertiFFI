/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.KernelSeal
public import CertiFFI.Card.Rules.Release.Export.OsMaintainedSeeReset
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.PendFacts
public import CertiFFI.Card.Execution.Memory.Translation.AsyncMaintained
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.DebugOffRegs

open IsaWitness.Release.Export.SveV1Closed (modelFacts_Add_PairReads modelFacts_ForArch step_S3ExecSet step_StepFacts)
open IsaWitness.Release.Export.SvebEnvRebuild (SamePend)
public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Deploy
open CertiFFI.Card.Rules.Release.Export.OsMaintainedSeeReset
open CertiFFI.Card.Rules.Release.Export.SveV1Closed
open OSWitness.Machine OSWitness.Deploy OSWitness.Contract OSWitness.Standard OSWitness.Linux
open IsaWitness.Std IsaWitness.Std.Release IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Release.Export.SvebEnvRebuild (SamePend)

attribute [local instance] step_StepFacts step_S3ExecSet modelFacts_ForArch modelFacts_Add_PairReads
variable {vvar vdso : OSWitness.Machine.VA}
  {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {D : DeploymentConstraints (linuxOS vvar vdso fa)}
  {tid : (linuxOS vvar vdso fa).Tid} {k kp : (linuxOS vvar vdso fa).K} {s p : State}

/-- Changes to residency or stored bytes need not preserve the entire
kernel record. They do preserve all six fields of the deployment seal. -/
theorem seal_env_fields {L : Launcher} (chain : EnvChain (linuxOS vvar vdso fa) D tid k s kp p) :
    SamePend s.regs p.regs ∧ kp.mlockedAll = k.mlockedAll ∧ kp.stackReserve = k.stackReserve ∧
    (SealedK L tid k → SealedK L tid kp) := by
  induction chain with
  | done h => exact ⟨.of_eq h.1.symm, rfl, rfl, id⟩
  | env h he hq _ _ ih =>
    refine ⟨(IsaWitness.Release.Export.SvebEnvRebuild.SamePend.of_eq (hq.trans h.1.symm)).trans ih.1, ?_⟩
    obtain ⟨_, lock, stack, hseal⟩ := ih
    rcases D.envNamed _ _ _ _ _ he with
      ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨⟨_, _, hk, _⟩, _⟩ | ⟨⟨_, _, hk, _⟩, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ |
      ⟨⟨_, _, _, _, _, _, hk⟩, _⟩
    all_goals
      rw [hk] at lock stack hseal
      exact ⟨lock, stack, fun hs => hseal
        ⟨hs.filter, hs.nnp, hs.dump, hs.single, hs.handlers, hs.locked⟩⟩
  | arrive h arrives _ ih =>
    obtain ⟨i, rfl⟩ := arrives
    exact ⟨((IsaWitness.Release.Export.SvebEnvRebuild.SamePend.of_eq h.1.symm).trans ⟨some i, rfl⟩).trans ih.1, ih.2⟩

theorem seal_env {L : Launcher} (chain : EnvChain (linuxOS vvar vdso fa) D tid k s kp p)
    : SamePend s.regs p.regs ∧ (SealedK L tid k → SealedK L tid kp) := by
  have h := seal_env_fields (L := L) chain
  exact ⟨h.1, h.2.2.2⟩

/-- B33 at a genuine resume. The on-core witness and resume invariant
refer to the same state, kernel and thread as the deployment. -/
theorem os_resume (d : DeploymentConstraints (linuxOS vvar vdso fa))
    (inv : (linuxOS vvar vdso fa).resumeInv s k tid)
    (quiet : d.observers.Quiet s) {cpu : Nat} (placed : cpu ∈ d.placement.cpus)
    (here : d.chip.onCore cpu s) (off : ModelEmulatorOff s)
    (be : IsaWitness.Std.LdstKit.BigEnd.bigEndPre s.regs)
    (user : Debug.UserCtx s) (ns : NonSecureCycle s.regs) :
    OsMaintainedPremises (seeReset s) :=
  osMaintained_seeReset (d.maintains s k tid inv quiet ⟨cpu, placed, here⟩ off) be user ns

/-- B2 to B3. An environment chain keeps the registers except the pending interrupt and may change
memory. Demand backing at the new endpoint rather than reusing old RAM. -/
theorem os_env (chain : EnvChain (linuxOS vvar vdso fa) D tid k s kp p)
    (os : OsMaintainedPremises (seeReset s)) (kept : CycleReadyKept (seeReset s))
    (ns : NonSecureCycle (seeReset s).regs)
    (ram : DataMemoryBacked (seeReset p)) : OsMaintainedPremises (seeReset p) := by
  exact PendFacts.os_of_pend (seal_env (L := sealLauncher) chain).1.seeReset os kept ns ram

end CertiFFI.Programs.Signer.Runtime.T3
