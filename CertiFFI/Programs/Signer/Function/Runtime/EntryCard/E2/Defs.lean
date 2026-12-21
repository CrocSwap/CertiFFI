/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SealX

/-! Signer entry guard for the default nonce function. The data pointer
in X5 is a separate input. This guard does not constrain it. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.E2
open IsaWitness.Std (State)
open OSWitness.Contract OSWitness.Linux
set_option autoImplicit false

/-- The fifth C argument at entry to the wrapper, signer or inner signer. -/
def NonceNull (s : State) : Prop := s.regs.gpr[4] = 0#64

/-- At the seal cut the wrapper has saved the fifth argument in X22. -/
theorem savedNonceNull {g : Seal.Setup} {a : Seal.Input} {r : LaunchRecord}
    {k : LinuxK} {s : State} (h : Seal.X g a r k s) : s.regs.gpr[22] = 0#64 :=
  (h.2.2.1.savedArgs.2 3).trans h.2.2.2.arguments.2.2.2.2.1

/-- The caller owes the register transfer from the same seal cut. -/
theorem nonceNull_of_saved {g : Seal.Setup} {a : Seal.Input} {r : LaunchRecord}
    {k : LinuxK} {s t : State} (h : Seal.X g a r k s)
    (move : t.regs.gpr[4] = s.regs.gpr[22]) : NonceNull t :=
  move.trans (savedNonceNull h)

end CertiFFI.Programs.Signer.Runtime.EntryCard.E2
end
