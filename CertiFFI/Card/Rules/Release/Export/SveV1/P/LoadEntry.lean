/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveCycleFacts
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Handler

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1.RegisterRelease
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

variable {real : Type} [SailReal real] {s : State} {w : BitVec 32} {floor : Option Int}

theorem loadBiSelected (sel : select w floor = some (.extra .ld1bBi))
    (ready : Ready .ld1bBi s) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s) :
    SelectedRelease .ld1bBi floor w s (__DecodeExecute (real := real) .__A64 w) := by
  obtain ⟨mask, rank⟩ := selectIff.mp sel
  refine ⟨?_, mask, rank, selectedWord sel ready⟩
  exact (byteAtStart (real := real) (k := .ld1bBi) (by simp [RegisterKey])
    matched ram mem inv ready mask).1

theorem loadBiFetch {f x : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (sel : select w floor = some (.extra .ld1bBi)) (matched : MatchesChipFull gb10 s.regs) :
    SelectedRelease .ld1bBi floor w x (__DecodeExecute (real := real) .__A64 w) := by
  obtain ⟨mask, rank⟩ := selectIff.mp sel
  have ready := (reachedReady H reach).1 .ld1bBi
  exact ⟨(selectedAtReach H matched reach mask).1, mask, rank, selectedWord sel ready⟩

theorem loadBiHandler {z : State} {ex : exception}
    (sel : select w floor = some (.extra .ld1bBi)) (ready : Ready .ld1bBi s)
    (matched : MatchesChipFull gb10 s.regs) (ram : DataMemoryBacked s)
    (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .error (.User ex) z) :
    HandlerExit s DeltaKey.ld1bBi.desc.see ex z :=
  handlerExit (loadBiSelected (real := real) sel ready matched ram mem inv).terminal inv ran

end CertiFFI.Card.Rules.Std.SveV1
