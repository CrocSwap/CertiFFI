/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.Class
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Restore
public import IsaWitness.ModelIface.Step.Interface.S3ExecChain
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import IsaWitness.ModelIface.Step.Export.InstructionData.Shims

@[expose] public noncomputable section

namespace CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open Sail Sail.ConcurrencyInterfaceV1 ArmFull

open IsaWitness.Std

set_option autoImplicit false

/-- The call-site precondition: the debug-resource counts are chosen; no transaction is open. -/
def userP (s : State) : Prop :=
  (s.regs.bank_Int .NUM_BREAKPOINTS ≠ -1 ∧ s.regs.bank_Int .NUM_WATCHPOINTS ≠ -1 ∧
    s.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1) ∧
  (featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0)

section Main
end Main
end CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
