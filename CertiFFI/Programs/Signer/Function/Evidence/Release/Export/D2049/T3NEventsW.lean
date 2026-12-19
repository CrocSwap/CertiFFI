/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NEvents

public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.T3NEventsW
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open Sail CertiFFI.Programs.Signer.Function.Evidence.Release.Export.T3NLaunch

/-- Joint witness for the payload, using the first launch instruction. -/
theorem w_payload {real : Type} [SailReal real] [SailReal.Laws real] :
    ∃ s t, Step real s t := by
  obtain ⟨u,_,_,h,_⟩ := launchSteps real
  exact ⟨launch,u,h⟩

theorem w_events {real : Type} [SailReal real] [SailReal.Laws real] :
    ∃ s t, Step real s t ∧ ∃ e, e ∈ t.events.toList.drop s.events.size := by
  obtain ⟨s,t,h⟩ := w_payload (real := real)
  obtain ⟨pa,va,read⟩ := h.payload
  exact ⟨s,t,h,_,read⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.T3NEventsW
