/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserSveReady
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Selected
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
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
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.S3ExecChain IsaWitness.Std.UserView.LocAlg
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
attribute [local instance] stepSupplier
open IsaWitness.Chip IsaWitness.Chip.GB10

private theorem midMatch {before after : Regs}
    (frame : Footprint.restore userMidFp before after = before)
    (matched : MatchesChipFull gb10 before) : MatchesChipFull gb10 after := by
  rw [← frame] at matched
  simp only [userMidFp, Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy] at matched
  exact matched

theorem reachedRegister {s f x : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (matched : MatchesChipFull gb10 s.regs) :
    (∀ k, Ready k x) ∧ CycleExecReady x ∧ ThisInstrA64 x.regs ∧ MatchesChipFull gb10 x.regs := by
  refine ⟨(reachedReady H reach).1, ?_⟩
  obtain ⟨m, rf, fetch, mid⟩ := reach
  obtain ⟨regs, phase, _, start, _⟩ :=
    fetchInstrOk IsaWitness.ModelIface.Arch.S3Fetch.Facts.singleAlt
      IsaWitness.Export.S4.s4_fetchInstr H rf fetch
  obtain ⟨_, same, ready, _, _, enc, _, frame⟩ := Facts.userMid_step f .__A64 w phase
  rw [mid] at same
  cases same
  refine ⟨ready, enc, midMatch frame ?_⟩
  have before : MatchesChipFull gb10 m.regs := by rw [start]; exact matched
  rw [regs]
  exact before

theorem cntbFetchRelease {real : Type} [SailReal real]
    {s f x : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {floor : Option Int}
    (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (sel : select w floor = some (.extra .cntb)) (matched : MatchesChipFull gb10 s.regs) :
    SelectedRelease .cntb floor w x (__DecodeExecute (real := real) .__A64 w) := by
  obtain ⟨ready, phase, enc, chip⟩ := reachedRegister H reach matched
  exact cntbSelectedRelease sel (ready _) phase enc chip

theorem dupFetchRelease {real : Type} [SailReal real]
    {s f x : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {floor : Option Int}
    (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (sel : select w floor = some (.extra .dup)) (matched : MatchesChipFull gb10 s.regs) :
    SelectedRelease .dup floor w x (__DecodeExecute (real := real) .__A64 w) := by
  obtain ⟨ready, phase, enc, chip⟩ := reachedRegister H reach matched
  exact dupSelectedRelease sel (ready _) phase enc chip

theorem ptrueFetchRelease {real : Type} [SailReal real]
    {s f x : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {floor : Option Int}
    (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (sel : select w floor = some (.extra .ptrue)) (matched : MatchesChipFull gb10 s.regs) :
    SelectedRelease .ptrue floor w x (__DecodeExecute (real := real) .__A64 w) := by
  obtain ⟨ready, phase, enc, chip⟩ := reachedRegister H reach matched
  exact ptrueSelectedRelease sel (ready _) phase enc chip

theorem whileloFetchRelease {real : Type} [SailReal real]
    {s f x : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {floor : Option Int}
    (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (sel : select w floor = some (.extra .whilelo)) (matched : MatchesChipFull gb10 s.regs) :
    SelectedRelease .whilelo floor w x (__DecodeExecute (real := real) .__A64 w) := by
  obtain ⟨ready, phase, enc, chip⟩ := reachedRegister H reach matched
  exact whileloSelectedRelease sel (ready _) phase enc chip

end CertiFFI.Card.Rules.Std.SveV1
