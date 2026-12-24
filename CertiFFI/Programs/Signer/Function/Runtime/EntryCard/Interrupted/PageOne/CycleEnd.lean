/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.HandlerRun

/-! The end of the return cycle. -/

@[expose] public noncomputable section
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.Kernel
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std (State)
open IsaWitness.Release.Export.KernelReturn
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 200000

variable (g : Vector (BitVec 64) 31) (sp : BitVec 64)
theorem e_ok (s : State) : ran (end_ g sp s) = true := by krfl
theorem e_mem (s : State) : (after (end_ g sp s)).mem = s.mem := by krfl
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.Kernel
