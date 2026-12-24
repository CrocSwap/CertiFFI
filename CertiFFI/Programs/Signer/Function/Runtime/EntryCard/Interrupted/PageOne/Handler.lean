/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Registers

/-! The registers after the fetch do not depend on the memory, and profiling is off. -/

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

variable (g : Vector (BitVec 64) 31) (sp pc : BitVec 64) (M : Mm)
theorem f_base (M N : Mm) : fetched g sp pc M = fetched g sp pc N := by krfl
/-- The registers after the fetch; they do not depend on the memory. -/
def F : Regs := fetched g sp pc ∅
theorem spe_ok (s : State) :
    (match StatisticalProfilingEnabled () { s with regs := beforeDecode (F g sp pc) } with
    | .ok b _ => !b | _ => false) = true := by krfl
theorem spe_state (s : State) :
    after (StatisticalProfilingEnabled () { s with regs := beforeDecode (F g sp pc) }) =
    { s with regs := beforeDecode (F g sp pc), choiceOcc := (after (StatisticalProfilingEnabled ()
      { s with regs := beforeDecode (F g sp pc) })).choiceOcc } := by krfl
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.Kernel
