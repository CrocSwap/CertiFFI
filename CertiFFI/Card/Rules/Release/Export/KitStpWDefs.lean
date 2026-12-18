/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.OpenIgp
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Step.Export.InstructionData.Shims

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model

namespace CertiFFI.Card.Rules.Release.Export.KitStp
open IsaWitness.Std

open IsaWitness.Forms.Impl

set_option autoImplicit false

/-- The pair data: `pairFull` of `W[Rt]`, `W[Rt2]` at the endianness `bigEnd r`. -/
def stpDataW (Rt Rt2 : BitVec 5) (r : Regs) :
    BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 32 * 8) :=
  Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.pairFull 32
    (IsaWitness.Forms.Impl.LdstKit.bigEnd r)
    (IsaWitness.Forms.Impl.LdstKit.storeData 32 Rt r)
    (IsaWitness.Forms.Impl.LdstKit.storeData 32 Rt2 r))

/-- The `StpOffset` program at the fields `x` (32-bit, no overlap): `pairStoreProg` at
`base + imm`. -/
def stpOffWProg (x : Forms.LoadStore.StpOffset.Fields) : Prog :=
  IsaWitness.Forms.Impl.LdstKit.pairStoreProg 32 x.Rn x.Rt x.Rt2
    (Forms.LoadStore.StpOffset.offset x) false false false false (Forms.LoadStore.StpOffset.tc x)

section
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
end

/-- The little-endian pair data: `Wt` in the low 4 bytes, `Wt2` in the high 4. -/
def stpLEW (d1 d2 : BitVec 32) : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 32 * 8) :=
  Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.pairFull 32 false d1 d2)

section
end
section
end
end CertiFFI.Card.Rules.Release.Export.KitStp
