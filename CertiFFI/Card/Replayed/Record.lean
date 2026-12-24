/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.RecordedCycle
public import OSWitness.Deploy.MemLink.Interface
public import CertiFFI.Card.FetchOnly.Recorded
public section
namespace CertiFFI.Card.Replayed
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open OSWitness.Machine OSWitness.Deploy.MemLink
open IsaWitness.Std (State)
open ArmFull.Functions
set_option autoImplicit false

/-- A logged cycle whose loads observed the bytes Sail read. It may store. -/
@[expose] def Recorded (real : Type) [Sail.SailReal real] (single : Prop) (c : CycleObs) : Prop :=
  c.trace.singleThreaded = single ∧
  HwISA (__TopLevel (real := real) ()) c.trace (resetSeeV42 c.pre) c.trace.mem ∧
  withMem c.post.mem (__TopLevel (real := real) ()
    {resetSeeV42 c.pre with mem := c.trace.mem}) = .ok () c.post ∧
  Thread.CoveredTTW Thread.armCls c.trace.log ∧ ∀ e ∈ c.trace.log, Thread.InRange e

/-- Write a completed Sail cycle as a trace. `HwISA` is shown only for the trace built here from the
Sail run, not for a real machine. `single` is chosen by the caller and not checked: it fills the
trace field `singleThreaded`, which stays a premise about a real machine. -/
theorem record {real : Type} [Sail.SailReal real] {s t : State} (h : SailCycleV42 real s t)
    (single : Prop)
    (side : Side Thread.armCls s.mem s.mem (t.events.toList.drop s.events.size))
    (walk : Thread.CoveredTTW Thread.armCls (t.events.toList.drop s.events.size))
    (range : ∀ e ∈ t.events.toList.drop s.events.size, Thread.InRange e) :
    ∃ c : CycleObs, c.start = s ∧ c.post = t ∧
      c.trace.log = t.events.toList.drop s.events.size ∧ Recorded real single c := by
  unfold SailCycleV42 at h
  obtain ⟨tr,hm,hl,hs,_,hw⟩ :=
    IsaWitness.Release.Export.RecordedCycle.Replayed.hwISA h side single
  refine ⟨⟨tr,s,t⟩,?_,rfl,hl,hs,?_,?_,?_⟩
  · change {s with mem := tr.mem} = s
    rw [hm]
    rfl
  · change HwISA _ tr (resetSeeV42 s) tr.mem
    rw [hm]
    exact hw
  · change withMem t.mem (IsaWitness.Std.Cycle.machineTop real {resetSeeV42 s with mem := tr.mem}) = _
    rw [hm]
    change withMem t.mem (IsaWitness.Std.Cycle.machineTop real (resetSeeV42 s)) = .ok () t
    rw [h]
    rfl
  · change Thread.CoveredTTW _ tr.log ∧ ∀ e ∈ tr.log, _
    rw [hl]
    exact ⟨walk,range⟩

/-- `RealC2` in the form of `Physical`, for any machine whose cycles are recorded this way. -/
theorem conforms {real : Type} [Sail.SailReal real] {single : Prop} (C : ChipMemConfig)
    (Obs : CycleObs → Prop) (h : ∀ c, Obs c → Recorded real single c) :
    Conformance.ConformsTraceV2 C (fun tr => ∃ c, Obs c ∧ tr = toIface c.trace) := by
  apply IsaWitness.Release.Export.RecordedCycle.Replayed.conforms
  rintro tr ⟨c,hc,rfl⟩
  have r := h c hc
  exact ⟨c.trace,rfl,.ofHwISA r.2.1,r.2.2.2.1,r.2.2.2.2⟩

/-- Fetch-only cycles are a special case. -/
theorem Recorded.ofFetchOnly {real : Type} [Sail.SailReal real] {single : Prop} {c : CycleObs}
    (h : CertiFFI.Card.FetchOnly.Recorded real single c) : Recorded real single c :=
  ⟨h.1,h.2.1,h.2.2.1,
    IsaWitness.Release.Export.RecordedCycle.coveredTTW_of_all (fun e he => (h.2.2.2 e he).2.covered),
    fun e he => (h.2.2.2 e he).1⟩
end CertiFFI.Card.Replayed
