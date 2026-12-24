/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.UserView.Interface.Abi
public import OSWitness.Linux.OS

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Entry
open OSWitness.Machine OSWitness.Contract OSWitness.Linux
set_option autoImplicit false

local notation "VA" => IsaWitness.Std.UserView.Abi.VA

/-- The launch facts of one process that the interrupted-run theorems use. -/
structure Launch where
  vvar : VA
  vdso : VA
  fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction
  main : Nat
  tidOf : Nat → Nat

/-- The OS contract of the record's process. -/
abbrev Launch.os (r : Launch) : OSContract := linuxOS r.vvar r.vdso r.fa

end CertiFFI.Card.Interrupt.Entry
end
