/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveObserver
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.SveV1.C.Body
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.SveV1.C.Mid
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.End
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Fetch
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Retire
public import IsaWitness.Release.Export.UserSveMatched
public import IsaWitness.Release.Export.UserSvePoll
import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SeeProjection
import CertiFFI.Card.Execution.Proof.ProjOfExec
import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.EntryProjection
import IsaWitness.ModelIface.Step.Export.UserSvcObserver
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.ModelIface.Step.Export.S3Prefix
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved

public section
open CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std.Cycle IsaWitness.Std.UserView Exception.SvcDecode
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
attribute [local instance] stepSupplier

variable {s t f x : State} {c : Translate.Cfg} {acc : AccessDescriptor}
  {w : BitVec 32} {d : __InstrEnc × BitVec 32} {req : InterruptReq}

open Translate
open IsaWitness.ModelIface.Arch.S3Fetch

theorem reachedAligned (H : FetchHyp s c acc) (reach : ReachExec s f x d w) :
    s.regs._PC.toNat % 4 = 0 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨m, rf, fetch, _⟩ := reach
  obtain ⟨phase, user, _, _, regs, _⟩ := s4Chain H rf
  have pc : m.regs._PC = s.regs._PC := by rw [regs]; rfl
  obtain ⟨t, err, _⟩ :=
    Facts.fetchAlign_entry_post m phase.1.user (Facts.haltedAt_of_off phase.1.off)
      phase.1.off.mdscr.1 phase.1.off.speIdle user.cfg.catchQuiet
      (by rw [pc]; exact bad) (by rw [regs]; exact H.syncCfg) phase.2 (by rw [regs]; rfl)
  rw [pc, fetch] at err
  cases err

theorem observedPhysical (H : FetchHyp s c acc) (obs : cycleA64Word s = some w) :
    fetchWord? s s.regs._PC = some w ∧
    ∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u) ∧
      pa + 4 < 2 ^ 56 ∧ (∀ i < 4, isMMIO (pa + i) = false) ∧
      (∀ i < 4, ((applyUpdate c.ee s.mem u).get? (pa + i)).isSome) ∧
      w = readWordLE (applyUpdate c.ee s.mem u) pa := by
  obtain ⟨_, _, _, draw, poll⟩ := IsaWitness.ModelIface.Step.Export.UserSvcObserver.pendingFalse obs
  obtain ⟨_, _, _, reach⟩ := observedReach H obs
  refine ⟨(observedView H draw poll (reachedAligned H reach)).mp obs, ?_⟩
  obtain ⟨m, rf, fetch, _⟩ := reach
  obtain ⟨_, _, _, _, _, _, _, alt, ha, pa, a, g, p, ok, _, eq⟩ :=
    fetchInstrOk Facts.singleAlt IsaWitness.Export.S4.s4_fetchInstr H rf fetch
  cases H.tr with
  | fault k l _ _ hf => rw [hf alt ha] at ok; cases ok
  | mapped scope _ allOk =>
    obtain ⟨_, _, _, _, mapped, mmio, bound, back⟩ := allOk alt ha
    rw [ok] at mapped
    cases mapped
    refine ⟨pa, alt.update, ?_, bound, mmio, back, eq⟩
    rw [← Facts.ifetchAcc_access H.hacc]
    obtain ⟨only, unique⟩ := List.length_eq_one_iff.mp (Facts.singleAlt _ _ _ _ H.noResidual)
    rw [unique] at ha
    obtain rfl := List.mem_singleton.mp ha
    unfold Translate.okResult
    rw [unique]
    rcases alt with ⟨o, u⟩
    simp only at ok
    subst o
    rfl

end CertiFFI.Card.Execution.Std.SveV1
