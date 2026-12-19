/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.FetchOnly.Recorded
public section
namespace CertiFFI.Card.FetchOnly
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open OSWitness.Machine OSWitness.Deploy.MemLink
open IsaWitness.Std (State)
open ArmFull.Functions
set_option autoImplicit false

theorem record {real : Type} [Sail.SailReal real] {s t : State} (h : SailCycleV42 real s t) (single : Prop)
    (scope : ∀ e ∈ t.events.toList.drop s.events.size, Thread.InRange e ∧ CertiFFI.Card.Rules.Std.MemModel.Bridge.FetchOnly e) :
    ∃ c : CycleObs, c.start = s ∧ c.post = t ∧
      c.trace.log = t.events.toList.drop s.events.size ∧ Recorded real single c := by
  unfold SailCycleV42 at h
  obtain ⟨tr, hm, hl, hs, hw⟩ := CertiFFI.Card.Rules.Std.MemModel.Bridge.FetchOnly.hwISA h
    (fun e he => (scope e he).2) single
  refine ⟨⟨tr,s,t⟩, ?_,rfl,hl,hs,?_,?_,?_⟩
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
  · change ∀ e ∈ tr.log, _
    rw [hl]
    exact scope

open OSWitness.Contract OSWitness.Deploy
theorem lift {real : Type} [Sail.SailReal real] {single : Prop}
    {O : OSContract} {D : DeploymentConstraints O} {P : CycleProj}
    (chip : ChipMemConfig)
    (h : ∀ x, D.Executes x → ∀ i c, P.obs x i = some c → Recorded real single c) :
    (HwISAC O real D P ∧ CovRange O D P) ∧ C2At O D chip P := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x hx i c hc
    have f := h x hx i c hc
    exact ⟨c.trace.mem, f.2.1, f.2.2.1⟩
  · intro x hx i c hc e he
    obtain ⟨hr,hf⟩ := (h x hx i c hc).2.2.2 e he
    exact ⟨hf.covered,hr⟩
  · apply CertiFFI.Card.Rules.Std.MemModel.Bridge.FetchOnly.conforms
    rintro tr ⟨x,i,c,hx,hc,rfl⟩
    exact ⟨c.trace,rfl,fun e he => ((h x hx i c hc).2.2.2 e he).2⟩
end CertiFFI.Card.FetchOnly
