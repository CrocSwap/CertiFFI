/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Arrived
public import CertiFFI.Programs.Signer.Function.Card.EntryInterrupted
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUser

/-! The premise `Round` of `EntryInterrupted`, filled. -/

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

/-- One interruption between instructions, for every start state `s` and return state `t` that fit.
`entry` is the FIRST entry state, also in later rounds. The hypotheses on `t` are the return. -/
theorem filled {P : VA → Prop} {Ready : IsaWitness.Std.State → Prop}
    {entry s t : IsaWitness.Std.State}
    (D : OSWitness.Deploy.DeploymentConstraints (linuxOS record.vvar record.vdso record.fa))
    (cfg : entryConfig record P (MachineProfile entry) kernel s)
    (el : s.regs.PSTATE.EL = 0#2) (bt : s.regs.PSTATE.BTYPE = 0#2)
    (unmasked : s.regs.PSTATE.I = 0#1)
    (aligned : s.regs._PC.toNat % 4 = 0) (code : ∀ i < 4, P (s.regs._PC + BitVec.ofNat 64 i))
    (clean : OSWitness.Deploy.NoResidual.AtFetch s)
    (map : userMap s = userMap state)
    (zero : ∀ i < 8, userMem s (ProcessChecks.base + 8 + BitVec.ofNat 64 i) = some 0)
    (view : userSide t = userSide s) (keys : pacKeysOf t = pacKeysOf state)
    (cfg' : entryConfig record P (MachineProfile entry) kernel t)
    (elt : t.regs.PSTATE.EL = 0#2) (eret : ∃ u, Resume Rat u t) (again : Ready t) :
    ∃ e, CertiFFI.Programs.Signer.Runtime.EntryCard.Round record D P
      (entryControls (MachineProfile entry)) Ready kernel s t (arrival s) (handled s t) e := by
  obtain ⟨fetch, e, _, _, atomic⟩ :=
    round D cfg el bt unmasked aligned code clean map zero view keys cfg' elt eret
  exact ⟨e, {
    start := rfl
    pends := ⟨_, rfl⟩
    arrived := arrived D cfg
    next := rfl
    fetch := fetch
    handled := atomic
    stop := rfl
    again := again }⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
