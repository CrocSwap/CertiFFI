/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Replayed.Record
public import CertiFFI.Card.Interrupt.OriginTop
import OSWitness.Standard.V1TraceShape
public section
/-! Every completed EL0 cycle of the Sail model can be written in the format of a hardware trace.
The start state supplies the control settings, table separation and the fetch address. Nothing is
asked about the instruction or its memory accesses.

The trace is built from the Sail run. That a real machine produces it is not proved: `HwISA` of a
real machine stays a premise. -/
namespace CertiFFI.Card.Replayed
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.WalkDisj IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
open OSWitness.Machine OSWitness.Deploy.MemLink OSWitness.Standard OSWitness.Standard.SealStep
open CertiFFI.Card.Interrupt
open IsaWitness.Std (State)
set_option autoImplicit false

/-- The general lemma: no evaluation of the cycle is needed. -/
theorem cycle {s t : State} (h : SailCycleV42 Rat s t) (user : EL0.EL0 s)
    (controls : OriginControls s) (tables : ReadDescDisj s)
    (fetch : FetchNoGIC.FetchOffGIC s) (single : Prop) :
    ∃ c : CycleObs, c.start = s ∧ c.post = t ∧
      t.mem = replayWrites c.trace.log c.trace.mem ∧ Recorded Rat single c := by
  have run := h
  unfold SailCycleV42 at run
  have side := IsaWitness.Release.Export.RecordedCycle.side_of_machineTop run
  obtain ⟨tr, hm, hl, _, _, hw⟩ := IsaWitness.Release.Export.RecordedCycle.Replayed.hwISA run side single
  have same : {s with mem := tr.mem} = s := by rw [hm]; rfl
  obtain ⟨data, inWalk⟩ := machineTopOrigins (pre := s) hw (same.symm ▸ controls)
    (same.symm ▸ tables) (same.symm ▸ fetch)
  rw [same] at data inWalk
  obtain ⟨walk, range⟩ := IsaWitness.Release.Export.RecordedCycle.covered_inRange hw tables
    (machineClassification Rat (EL0.hTop_el0 Rat) hw user.1
      ⟨user.2.1, user.2.2.1, user.2.2.2⟩) data inWalk
  rw [hl] at walk range
  obtain ⟨c, start, post, log, rec⟩ := record h single side walk range
  refine ⟨c, start, post, ?_, rec⟩
  have mem : c.trace.mem = s.mem := congrArg (·.mem) start
  rw [log, mem]
  exact IsaWitness.Release.Export.RecordedCycle.mem_of_machineTop (s := resetSeeV42 s) run

end CertiFFI.Card.Replayed
