/- SPDX-License-Identifier: Apache-2.0 -/
module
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

theorem takenNoWord (draw : cycleDraws s = .ok req s)
    (taken : TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t) :
    cycleA64Word s = none := by
  cases obs : cycleA64Word s with
  | none => rfl
  | some w =>
    obtain ⟨_, _, _, hd, hp⟩ := IsaWitness.ModelIface.Step.Export.UserSvcObserver.pendingFalse obs
    rw [draw] at hd
    cases hd
    rw [taken] at hp
    cases hp

theorem observedNone (real : Type) [SailReal real]
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w) :
    cycleA64Word s = none ↔
      ∃ r u, cycleDraws s = .ok r s ∧
        TakePendingInterrupts r s = .error (.User (.Error_ExceptionTaken ())) u ∧
        (__TopLevel (real := real) () : SailM Unit) s = .ok () u := by
  constructor
  · intro absent
    obtain ⟨r, u, draw, poll | taken⟩ := matchedPoll H matched
    · rw [observedOfPoll H draw poll aligned view] at absent
      cases absent
    · exact ⟨r, u, draw, taken, topLevelOfInterrupt H.ready.cfg.debugOff draw taken⟩
  · rintro ⟨_, _, draw, taken, _⟩
    exact takenNoWord draw taken

theorem observedReach (H : FetchHyp s c acc) (obs : cycleA64Word s = some w) :
    ∃ drawn m y, ReachExec s m y drawn w := by
  obtain ⟨_, _, _, draw, poll⟩ := IsaWitness.ModelIface.Step.Export.UserSvcObserver.pendingFalse obs
  obtain ⟨u, drawn, rf⟩ := reachFetch H draw poll
  obtain ⟨m, fetch⟩ := IsaWitness.Cycle.Proof.User.cycleA64Word_fetch H.ready.aarch64
    H.hnoReset rf obs
  have ready := (fetchInstrOk IsaWitness.ModelIface.Arch.S3Fetch.Facts.singleAlt
    IsaWitness.Export.S4.s4_fetchInstr H rf fetch).2.1
  obtain ⟨y, mid, _⟩ := IsaWitness.ModelIface.Step.S3ExecChain.Facts.userMid_step m .__A64 w ready
  exact ⟨drawn, m, y, u, rf, fetch, mid⟩

theorem observedIff (H : FetchHyp s c acc) :
    cycleA64Word s = some w ↔ ∃ drawn m y, ReachExec s m y drawn w :=
  ⟨observedReach H, fun ⟨_, _, _, reach⟩ => reachObserved H reach⟩

theorem observedView (H : FetchHyp s c acc) {s0 s1 : State}
    (draw : cycleDraws s = .ok req s0) (poll : TakePendingInterrupts req s0 = .ok false s1)
    (aligned : s.regs._PC.toNat % 4 = 0) :
    cycleA64Word s = some w ↔ fetchWord? s s.regs._PC = some w := by
  refine ⟨fun obs => ?_, observedOfPoll H draw poll aligned⟩
  obtain ⟨_, _, _, m, rf, fetch, _⟩ := observedReach H obs
  obtain ⟨_, _, _, _, _, _, _, alt, ha, pa, a, g, p, ok, _, eq⟩ :=
    fetchInstrOk IsaWitness.ModelIface.Arch.S3Fetch.Facts.singleAlt
      IsaWitness.Export.S4.s4_fetchInstr H rf fetch
  cases H.tr with
  | fault k l _ _ hf => rw [hf alt ha] at ok; cases ok
  | mapped scope _ allOk =>
    obtain ⟨_, _, _, _, mapped, mmio, _, back⟩ := allOk alt ha
    rw [ok] at mapped
    cases mapped
    rw [eq]
    have fa := IsaWitness.ModelIface.Arch.S3Fetch.Facts.fetchWord_readWordLE
    refine fa s _ c pa alt.update scope.cfg aligned ?_ mmio back
    rw [← IsaWitness.ModelIface.Arch.S3Fetch.Facts.ifetchAcc_access H.hacc]
    obtain ⟨only, unique⟩ := List.length_eq_one_iff.mp
      (IsaWitness.ModelIface.Arch.S3Fetch.Facts.singleAlt _ _ _ _ H.noResidual)
    rw [unique] at ha
    obtain rfl := List.mem_singleton.mp ha
    unfold Translate.okResult
    rw [unique]
    rcases alt with ⟨o, u⟩
    simp only at ok
    subst o
    rfl

end CertiFFI.Card.Execution.Std.SveV1
