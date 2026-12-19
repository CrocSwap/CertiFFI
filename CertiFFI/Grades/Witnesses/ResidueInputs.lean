/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Grades.Interface.CT2

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std
namespace CertiFFI.Grades.Witnesses
set_option autoImplicit false

def emptyABI : ResidueABI :=
  { calleeSaved := [], pubArgRegs := [], declSecretOutRegs := [],
    declSecretOutMem := fun _ => False }

/-- Failing CT2.R2 witness: copies secret byte from `0x2000` into scratch `0x3000`
    and leaves it unscrubbed at halt (emitting a `memWrite` event at `0x3000`). -/
def stepWriteSecret (s t : State) : Prop :=
  let ev : Event := .memWrite 0x3000 1 (some 0x3000) (.AK_ttw ()) (s.mem.get? 0x2000) none
  t = { s with
        regs := { s.regs with _PC := s.regs._PC + 4#64 }
      , mem := match s.mem.get? 0x2000 with | some b => s.mem.insert 0x3000 b | none => s.mem
      , events := s.events.push ev }

end CertiFFI.Grades.Witnesses
