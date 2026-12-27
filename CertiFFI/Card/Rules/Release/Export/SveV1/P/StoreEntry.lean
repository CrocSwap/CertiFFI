/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveCycleFacts
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Handler

open IsaWitness.Std.SveV1 (SelectedRelease selectedAtReach storeDecode storeFinishControlKind)
public section
open IsaWitness.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

variable {real : Type} [SailReal real] {s : State} {w : BitVec 32} {floor : Option Int}

theorem storeBiSelected (sel : select w floor = some (.extra .st1bBi))
    (ready : Ready .st1bBi s) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s) :
    SelectedRelease .st1bBi floor w s (__DecodeExecute (real := real) .__A64 w) := by
  obtain ⟨mask, rank⟩ := selectIff.mp sel
  refine ⟨?_, mask, rank, selectedWord sel ready⟩
  refine (storeDecode (real := real) (w := w) (imm := true)
    matched ram mem inv ready mask ?_).1
  intro valid u backed data state
  rcases storeFinishControlKind w true valid backed state data with
    ⟨z, normal, frame, regs⟩ | ⟨z, va, acc, bad, kind, trace, _⟩ | ⟨v, eq, sp⟩
  · exact .inl ⟨z, normal, frame.1.1.1, by rw [regs]; exact ⟨rfl, rfl, rfl⟩⟩
  · exact .inr (.inl ⟨z, va, acc, bad, kind, trace⟩)
  · exact .inr (.inr ⟨v, congrArg (·.regs) eq, sp⟩)

theorem storeBiFetch {f x : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (sel : select w floor = some (.extra .st1bBi)) (matched : MatchesChipFull gb10 s.regs) :
    SelectedRelease .st1bBi floor w x (__DecodeExecute (real := real) .__A64 w) := by
  obtain ⟨mask, rank⟩ := selectIff.mp sel
  have ready := (reachedReady H reach).1 .st1bBi
  exact ⟨(selectedAtReach H matched reach mask).1, mask, rank, selectedWord sel ready⟩

theorem storeBiHandler {z : State} {ex : exception}
    (sel : select w floor = some (.extra .st1bBi)) (ready : Ready .st1bBi s)
    (matched : MatchesChipFull gb10 s.regs) (ram : DataMemoryBacked s)
    (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .error (.User ex) z) :
    HandlerExit s DeltaKey.st1bBi.desc.see ex z :=
  handlerExit (storeBiSelected (real := real) sel ready matched ram mem inv).terminal inv ran

end CertiFFI.Card.Rules.Std.SveV1
