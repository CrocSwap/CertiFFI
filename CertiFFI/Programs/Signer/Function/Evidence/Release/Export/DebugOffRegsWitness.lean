/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.DebugOffRegs

/-!
# `IsaWitness.Release.Export.DebugOffRegsWitness`: D2049 witness of `debugOff_of_regs`

The hypotheses of `DebugOffRegs.debugOff_of_regs` hold together at a real non-identity pair: the CT0
witness state `stK true` (debug off) and the same state with a memory byte rewritten (same
registers, different memory), at the closed `SveV1Closed` step supplier.
-/

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.DebugOffRegsWitness
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open Sail ArmFull IsaWitness.Std
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK off)
set_option autoImplicit false

/-- **D2049 witness of `DebugOffRegs.debugOff_of_regs`.** -/
theorem debugOff_of_regs_witness :
    IsaWitness.ModelIface.Step.StepFacts ∧ ∃ s t : State, t.regs = s.regs ∧ Debug.Off s :=
  ⟨CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_StepFacts, stK true,
    { stK true with mem := (stK true).mem.insert 0 0xAA }, rfl, off true⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.DebugOffRegsWitness
