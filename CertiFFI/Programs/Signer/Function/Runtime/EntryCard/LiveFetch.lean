/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.LiveForm
public import CertiFFI.Card.Interrupt.FetchNoGIC

/-!
# `EntryCard.LiveFetch`: the fetch at every live user step is off the GIC window

The hypotheses are exactly those `liveForm` receives for one user step of
the actual run (`Card.Interrupt.Form`): the reference row evidence, the
configuration at the reference state and at the actual state `s`, the
residual-free-fetch alternative, `Start`, and EL0. The conclusion is at the
state the machine cycle starts from (`resetSeeV42 s`,
`SailCycleV42 real s t = machineTop real (resetSeeV42 s) = .ok () t`) and at
`s` itself. It holds for exactly the steps `liveForm` covers: those with
`RowEvidence`. Whether every user step of a run (callee steps, steps after
returns) has `RowEvidence` is the row coverage of the card that uses it and
is not shown here.
-/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open CertiFFI.Card.Interrupt.FetchNoGIC
open OSWitness.Machine OSWitness.Linux
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

open IsaWitness.Std.Cycle IsaWitness.Std.SveV1 IsaWitness.Std.Release
open ArmFull ArmFull.Functions OSWitness.Standard
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
variable {P : VA → Prop} {k l : LinuxK} {p : RunStep} {w : BitVec 32}
  {entry s : State} {tid : Nat}

/-- The cycle's fetch hypothesis at a live user step, as `liveForm` derives it. -/
theorem liveFetchReady (ev : RowEvidence P p w)
    (pre : EntryY.Config (TagClosed P) tid (entryControls (MachineProfile entry)) k p.pre)
    (cfg : EntryY.Config (TagClosed P) tid (entryControls (MachineProfile entry)) l s)
    (clean : s = p.pre ∨ OSWitness.Deploy.NoResidual.AtFetch s) (start : Start P k p l s)
    (el : s.regs.PSTATE.EL = 0#2) : FetchReadyAt (resetSeeV42 s) := by
  unfold EntryY.Config at pre cfg
  rw [ite_eq_left ev.ref.el] at pre
  rw [ite_eq_left el] at cfg
  obtain ⟨c,acc,fr,got⟩ := ev.fetch
  have pc := start.pc el ev.ref.el
  have aligned : s.regs._PC.toNat % 4 = 0 := pc.symm ▸ ev.ref.aligned
  have code : ∀ j < 4, P (s.regs._PC + BitVec.ofNat 64 j) := by rw [pc]; exact ev.ref.covers
  rcases clean with rfl | h
  · refine ⟨c,acc,fr,pre.1.2.host (resetSeeV42 p.pre).regs._PC c ?_⟩
    cases fr.tr with
    | mapped h _ _ => exact h.cfg
    | fault _ _ h _ _ => exact h.cfg
  · exact cfg.1.2.fetch cfg.2 aligned code (cleanOfAtFetch h)

/-- Every successful fetch alternative at a live user step is off the GIC
window, at the cycle's start state and at the step state. -/
theorem liveFetchOffGIC (ev : RowEvidence P p w)
    (pre : EntryY.Config (TagClosed P) tid (entryControls (MachineProfile entry)) k p.pre)
    (cfg : EntryY.Config (TagClosed P) tid (entryControls (MachineProfile entry)) l s)
    (clean : s = p.pre ∨ OSWitness.Deploy.NoResidual.AtFetch s) (start : Start P k p l s)
    (el : s.regs.PSTATE.EL = 0#2) : FetchOffGIC (resetSeeV42 s) ∧ FetchOffGIC s :=
  have r := FetchOffGIC.ofReady (liveFetchReady ev pre cfg clean start el)
  ⟨r,r.ofReset⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
