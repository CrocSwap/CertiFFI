/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.ProfileExclusive

/-! # D1180 counterexample: `ErrorOrder` is false on exclusive loads (`speExtendedTail`) -/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects

namespace CertiFFI.Card.Execution.Release.Export.ExclCounterexample
set_option autoImplicit false

/-- **D1180 counterexample (Row 303)**: syntactic `ErrorOrder` fails on `exclLoadSingleProg`
because `speExtendedTail` performs `Call.profile (.speSampleExtendedLoadStore ...)` after
the `setX` register write, whereas `ErrorOrder` requires `Calls []` after `.setRegs`. -/
theorem not_errorOrder_exclLoad (seed acc : AccessDescriptor) (s : State) :
    ¬ ErrorOrder (exclLoadSingleProg false 64 64 0#5 0#5) := by
  intro h
  unfold exclLoadSingleProg Impl.Mem.accExLDSTProg at h
  have h1 := h seed acc (0#64 : BitVec 64)
  rcases h1 with ⟨_, h2⟩ | ⟨hTerm, _⟩
  · rcases h2 () with ⟨_, h3⟩ | ⟨hTerm, _⟩
    · have h4 := h3 (0#64 : BitVec (dbytes 64 * 8))
      unfold setX at h4
      rcases h4 with ⟨hdis, _⟩ | ⟨hcalls, _⟩
      · cases hdis
      · unfold speExtendedTail at hcalls
        cases hcalls with
        | test hc1 _ =>
          cases hc1 with
          | call hm _ => exact nomatch hm s
    · exact hTerm s
  · exact hTerm s

end CertiFFI.Card.Execution.Release.Export.ExclCounterexample
