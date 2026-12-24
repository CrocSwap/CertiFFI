/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Handled
public import IsaWitness.Release.Export.TwoRunSeeReset
public import CertiFFI.Card.Interrupt.FetchAt
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUser

/-! The fetch that is under way when the interrupt arrives. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Std.UserView IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts (agree_symm)
open IsaWitness.Release.Export.TwoRunSeeReset (ifetchAcc_seeReset cfgAt_seeReset)
open CertiFFI.Card.Interrupt CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.step_S3MemHelpers
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

/-- Where the interrupt is taken, the interrupted instruction's fetch has no open choice, if it had
none before the interrupt arrived. -/
theorem fetch_arrived {P : VA → Prop} {k : LinuxK} {r : CertiFFI.Programs.Signer.Runtime.LaunchRecord}
    {entry s : IsaWitness.Std.State}
    (cfg : entryConfig r P (MachineProfile entry) k s) (el : s.regs.PSTATE.EL = 0#2)
    (aligned : s.regs._PC.toNat % 4 = 0) (code : ∀ i < 4, P (s.regs._PC + BitVec.ofNat 64 i))
    (clean : OSWitness.Deploy.NoResidual.AtFetch s) :
    OSWitness.Deploy.NoResidual.AtFetch (arrive s) := by
  have drift : CertiFFI.Card.Entry.Interrupted.Drift s (arrive s) :=
    CertiFFI.Card.Entry.Interrupted.Drift.pending s _
  have cq := (drift.keeps (r := r) (P := P) (k := k) (entry := entry)).1 cfg
  have elq : (arrive s).regs.PSTATE.EL = 0#2 := el
  unfold entryConfig EntryY.Config at cq
  rw [ite_eq_left elq] at cq
  have old := cleanOfAtFetch clean
  have cfgs : ∀ v, cfgAt (resetSeeV42 (arrive s)) v = cfgAt (resetSeeV42 s) v := fun v =>
    ((IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset (arrive s) v).trans (drift.cfg v)).trans
      (IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset s v).symm
  obtain ⟨c, acc, H, _⟩ := cq.1.2.fetch cq.2 aligned code fun c hc => old c ((cfgs _).symm.trans hc)
  refine ⟨c, acc, ?_, (ifetchAcc_seeReset (arrive s)).symm.trans H.hacc, H.noResidual⟩
  apply (cfgAt_seeReset (arrive s) (arrive s).regs._PC).symm.trans
  cases H.tr with
  | mapped h _ _ => exact h.cfg
  | fault _ _ h _ _ => exact h.cfg

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
