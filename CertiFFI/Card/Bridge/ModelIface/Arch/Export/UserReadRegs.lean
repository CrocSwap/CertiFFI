/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.MemReadCross
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.MemReadPair
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Arch.Export.UserReadRegs

/-! Vocabulary for the Card interface. -/
public section
namespace CertiFFI.Card.Bridge.ModelIface.Arch.Export.UserReadRegs
export _root_.IsaWitness.Std.Mem.Store (regsReadPair_model)
end CertiFFI.Card.Bridge.ModelIface.Arch.Export.UserReadRegs
