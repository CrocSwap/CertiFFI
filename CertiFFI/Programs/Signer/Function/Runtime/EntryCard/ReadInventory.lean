/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.ShortReads
public import CertiFFI.Card.Interrupt.Entry.DecodeLimits
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Defs
public import CertiFFI.Card.Interrupt.Entry.ReadInventory

/-! Reads of all exported decoder programs visited on the comparator path.
The TPIDR read has a separate proof and no FormData entry. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Forms
open CertiFFI.Card.Interrupt (shortReads mpamFields)
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem comparatorReads {i : Nat} (hi : i < 35) : readCheck (words i) = true := by
  have check : (List.range 35).all (fun i => readCheck (words i)) = true := by decide +kernel
  exact List.all_eq_true.mp check i (List.mem_range.mpr hi)

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
