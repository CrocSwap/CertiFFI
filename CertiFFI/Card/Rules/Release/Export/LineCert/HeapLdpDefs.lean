/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.SeeRetryInv
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Restore
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Step.Interface.S3ExecChain
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame

@[expose] public section

open IsaWitness.Std

namespace CertiFFI.Card.Rules.Release.Export.LineCert
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- `P` depends only on the EL0 read view on `F`. -/
def MemOnly (F : BitVec 64 → Prop) (P : State → Prop) : Prop :=
  ∀ s t : State, (∀ va, F va → Translate.el0ReadByte? t va = Translate.el0ReadByte? s va) →
    P s → P t

section HeapLdp
end HeapLdp
end CertiFFI.Card.Rules.Release.Export.LineCert
