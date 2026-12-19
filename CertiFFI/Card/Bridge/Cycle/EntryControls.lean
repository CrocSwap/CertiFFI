/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.ModelEmulator
public import IsaWitness.Cycle.Export.ModelTlbControl

public section
namespace CertiFFI.Card.Bridge.Cycle.EntryControls
namespace ModelEmulator
export _root_.IsaWitness.Cycle.Export.ModelEmulator (atEntry initialized_iff of_agree)
end ModelEmulator
namespace ModelTlbControl
export _root_.IsaWitness.Cycle.Export.ModelTlbControl (initialized_iff of_agree)
end ModelTlbControl
end CertiFFI.Card.Bridge.Cycle.EntryControls
