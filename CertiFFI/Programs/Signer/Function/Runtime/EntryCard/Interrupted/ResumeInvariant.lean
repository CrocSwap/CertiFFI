/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Handled
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUser

/-! The kernel's resume invariant, from the machine profile, the user mapping and the keys. -/

open IsaWitness.Release.Export.S3RebuildCfg (noAlignCheck_of_agree rebuildLocs)
open IsaWitness.Release.Export.CycleKeepsUser (agree_seeReset)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts (agree_symm)
open CertiFFI.Card.Interrupt CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

theorem resumeInv_of_profile {entry t : IsaWitness.Std.State} (prof : MachineProfile entry t)
    (map : userMap t = userMap state) (keys : pacKeysOf t = pacKeysOf state) :
    linuxResumeInv t kernel 0 := by
  have u := prof.early.ready
  have back : Agree rebuildLocs (resetSeeV42 t).regs t.regs := fun l hl =>
    agree_symm (l := l) (fun x hx => by
      rw [List.mem_singleton] at hx; subst hx
      exact agree_seeReset (by decide +kernel) t x hl) l (.head _)
  have cfg : ∀ v, cfgAt t v = cfgAt (resetSeeV42 t) v := fun v =>
    (IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t v).symm
  have old := prof.backing
  refine ⟨⟨u.el0, u.aarch64, prof.early.noStep⟩, fun v e h => mapWithin v e (map ▸ h), keys,
    ⟨u.cfg.software.edscrNonDebug, u.cfg.software.mair, u.cfg.software.e0pd1,
      noAlignCheck_of_agree back u.el0 u.noAArch32Above ⟨0, old.cfg 0⟩
        prof.memory.noAlignCheck⟩, ?_⟩
  exact {
    cfg := fun va => by rw [cfg]; exact old.cfg va
    walkBacked := fun va c hc => old.walkBacked va c ((cfg va).symm.trans hc)
    pageBacked := fun va c hc => old.pageBacked va c ((cfg va).symm.trans hc)
    tablesProtected := fun va c hc a hf hw alt halt pa attrs nG gp hok va' c' hc' =>
      old.tablesProtected va c ((cfg va).symm.trans hc) a hf hw alt halt pa attrs nG gp hok va' c'
        ((cfg va').symm.trans hc')
    littleEndian := IsaWitness.Release.Export.S3RebuildMem.littleEndian_of_agree back
      ⟨u.el0, u.aarch64, u.noAArch32Above, u.aa64el0⟩ ⟨u.el0, u.aarch64, u.noAArch32Above, u.aa64el0⟩
      old.littleEndian }

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
