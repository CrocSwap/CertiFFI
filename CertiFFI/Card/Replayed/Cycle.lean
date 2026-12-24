/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Replayed.Record
public import CertiFFI.Card.Interrupt.OriginTop
public import CertiFFI.Card.Replayed.Present.Rules
import CertiFFI.Card.Replayed.Present.Export
import IsaWitness.Std.MemModel.Bridge.Export.Core
import IsaWitness.Std.MemModel.Bridge.InRange.Export
import OSWitness.Standard.V1TraceShape
public section
/-! Every completed EL0 cycle has a recorded hardware trace. The start state
supplies the control settings, table separation and the fetch address. Nothing
is asked about the instruction or its memory accesses. -/
namespace CertiFFI.Card.Replayed
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.WalkDisj IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
open OSWitness.Machine OSWitness.Deploy.MemLink OSWitness.Standard OSWitness.Standard.SealStep
open CertiFFI.Card.Interrupt
open IsaWitness.Std (State)
set_option autoImplicit false

/-- Present bytes are the side condition of a trace that starts in its own memory. -/
theorem side_of_bytesPresent : ∀ (es : List Sail.ConcurrencyInterfaceV1.Event) (m : Mem),
    Present.BytesPresent m es → Side Thread.armCls m m es
  | [], _, _ => True.intro
  | e :: es, m, h => by
    refine ⟨?_, side_of_bytesPresent es _ h.2⟩
    have he := h.1
    cases e with
    | memRead pa n a kd b =>
      cases kd with
      | AK_ifetch u => exact fun _ _ => rfl
      | _ =>
        dsimp only
        split
        · exact fun i hi => ⟨he i hi, he i hi⟩
        · exact fun _ _ => rfl
    | _ => exact True.intro

/-- A completed cycle read only present bytes. -/
theorem side_of_run {s t : State} (h : SailCycleV42 Rat s t) :
    Side Thread.armCls s.mem s.mem (t.events.toList.drop s.events.size) := by
  apply side_of_bytesPresent
  unfold SailCycleV42 at h
  rcases (Present.topLevel (real := Rat) ()).2 (resetSeeV42 s) with ok | ⟨_, _, bad⟩
  · change Present.BytesPresent s.mem
      (newEvents (resetSeeV42 s) (IsaWitness.Std.Cycle.machineTop Rat (resetSeeV42 s))) at ok
    rw [h] at ok
    exact ok
  · change IsaWitness.Std.Cycle.machineTop Rat (resetSeeV42 s) = _ at bad
    rw [h] at bad
    cases bad

/-- The memory after a cycle is the replay of its log. -/
theorem replay_of_run {s t : State} (h : SailCycleV42 Rat s t) :
    t.mem = replayWrites (t.events.toList.drop s.events.size) s.mem := by
  unfold SailCycleV42 at h
  obtain ⟨d, e, m⟩ := topLevel_memReify (real := Rat) () (resetSeeV42 s)
  change (finSt (IsaWitness.Std.Cycle.machineTop Rat (resetSeeV42 s))).events.toList = _ at e
  change (finSt (IsaWitness.Std.Cycle.machineTop Rat (resetSeeV42 s))).mem = _ at m
  rw [h] at e m
  change t.events.toList = s.events.toList ++ d at e
  change t.mem = replayWrites d s.mem at m
  rw [m, e]
  simp

/-- The general lemma: no evaluation of the cycle is needed. -/
theorem cycle {s t : State} (h : SailCycleV42 Rat s t) (user : EL0.EL0 s)
    (controls : OriginControls s) (tables : ReadDescDisj s)
    (fetch : FetchNoGIC.FetchOffGIC s) (single : Prop) :
    ∃ c : CycleObs, c.start = s ∧ c.post = t ∧
      t.mem = replayWrites c.trace.log c.trace.mem ∧ Recorded Rat single c := by
  have run := h
  unfold SailCycleV42 at run
  have side := side_of_run h
  obtain ⟨tr, hm, hl, _, _, hw⟩ :=
    CertiFFI.Card.Rules.Std.MemModel.Bridge.Replayed.hwISA run side single
  have same : {s with mem := tr.mem} = s := by rw [hm]; rfl
  obtain ⟨data, inWalk⟩ := machineTopOrigins (pre := s) hw (same.symm ▸ controls)
    (same.symm ▸ tables) (same.symm ▸ fetch)
  rw [same] at data inWalk
  have cls := machineClassification Rat (EL0.hTop_el0 Rat) hw user.1
    ⟨user.2.1, user.2.2.1, user.2.2.2⟩
  have walk := coveredTTW_of_walkDisj tables cls data inWalk
  have range := InRange.machineTop_hwISA_inRange Rat hw
  rw [hl] at walk range
  obtain ⟨c, start, post, log, rec⟩ := record h single side walk range
  refine ⟨c, start, post, ?_, rec⟩
  have mem : c.trace.mem = s.mem := congrArg (·.mem) start
  rw [log, mem]
  exact replay_of_run h

end CertiFFI.Card.Replayed
