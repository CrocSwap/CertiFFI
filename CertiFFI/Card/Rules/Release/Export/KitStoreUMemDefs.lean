/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.OpenIgp
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Step.Export.InstructionData.Shims

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model

namespace CertiFFI.Card.Rules.Release.Export.KitStore

open IsaWitness.Forms.Impl

set_option autoImplicit false

/-- The store's address `X[Rn] + off` at registers `r`. -/
abbrev storeVA (Rn : BitVec 5) (off : BitVec 64) (r : Regs) : BitVec 64 :=
  IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn r + off

end CertiFFI.Card.Rules.Release.Export.KitStore
