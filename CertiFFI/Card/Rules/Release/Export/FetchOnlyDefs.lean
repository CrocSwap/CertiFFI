/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.Exec

public section
open IsaWitness.Std
namespace CertiFFI.Card.Rules.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge IsaWitness.Std.MemModel.Bridge.Thread
open IsaWitness.Std.MemModel
set_option autoImplicit false

/-- A fetch or walk log with no classified reads and no writes, including
failed writes. The address bounds remain a separate InRange obligation. -/
@[expose] def FetchOnly : Sail.ConcurrencyInterfaceV1.Event → Prop
  | .memRead _ _ _ kd _ => armCls kd = none
  | .memWrite _ _ _ _ _ _ => False
  | _ => True

end CertiFFI.Card.Rules.Std.MemModel.Bridge
