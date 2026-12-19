/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserSvePhase
public import CertiFFI.Card.Execution.Release.Export.SveExit
public import CertiFFI.Card.Execution.Release.Export.SveSelected
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Fetch
public import IsaWitness.Cycle.Interface.SveV1.MExit

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Forms.Impl.Forms.Sve (bytePrograms)
set_option autoImplicit false
set_option maxRecDepth 18000

theorem releaseSuffix {x : State} {decode : SailM Unit} {idx : Int}
    (drawn : __InstrEnc × BitVec 32)
    (phase : CycleExecReady x) (cfg : CycleSynchronousEntryConfig x.regs)
    (release : RegisterRelease x idx decode) :
    ∃ t, BttNotReset t.regs ∧ RetireOrTaken decode drawn x t ∧
      (t.regs.PSTATE.EL = EL0 ↔ ∃ z, decode x = .ok () z) := by
  apply exitSuffix drawn release.outcome
  · intro z bad
    cases release.terminal with
    | normal _ eq _ => rw [eq] at bad; cases bad
    | undef _ eq same =>
      rw [eq] at bad
      cases bad
      rw [same]
      exact cfg
    | taken _ eq _ _ => rw [eq] at bad; cases bad
  · intro z bad
    cases release.terminal with
    | normal _ eq _ => rw [eq] at bad; cases bad
    | undef _ eq _ => rw [eq] at bad; cases bad
    | taken _ eq btt upper =>
      rw [eq] at bad
      cases bad
      exact ⟨btt phase.1.btt, upper⟩

theorem registerAtReach {real : Type} [SailReal real]
    {s f x : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {k : DeltaKey}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (reg : RegisterKey k)
    (hit : w &&& k.desc.mask = k.desc.value) :
    SelectedRelease k none w x (__DecodeExecute (real := real) .__A64 w) := by
  have sel := (fetchQuery hit).1
  cases k <;> try contradiction
  case cntb => exact cntbFetchRelease H reach sel matched
  case dup => exact dupFetchRelease H reach sel matched
  case ptrue => exact ptrueFetchRelease H reach sel matched
  case whilelo => exact whileloFetchRelease H reach sel matched

theorem registerCycle {real : Type} [SailReal real]
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {k : DeltaKey}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (reg : RegisterKey k) (hit : w &&& k.desc.mask = k.desc.value) :
    CycleResult real (inventory bytePrograms) k s w := by
  apply selectedCycle H matched aligned view hit
  intro f x drawn reach
  obtain ⟨phase, cfg⟩ := reachedPhase H reach
  have post := registerAtReach (real := real) H matched reach reg hit
  obtain ⟨t, kept, result, _⟩ := releaseSuffix drawn phase cfg post.toRegisterRelease
  exact ⟨t, kept, result⟩

end CertiFFI.Card.Execution.Std.SveV1
