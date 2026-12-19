/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitnessMemory

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

/-- The entry state: W11 with the card's code page, PC at the card and `SSBS = 1`. -/
def stC : State :=
  { CertiFFI.Card.Tests.State.W11.st with
    regs := { CertiFFI.Card.Tests.State.W11.st.regs with
      _PC := 0x80#64
      PSTATE := { CertiFFI.Card.Tests.State.W11.st.regs.PSTATE with SSBS := 1#1 } }
    mem := CertiFFI.Card.Tests.State.W11.ram.foldl (fun m x => m.insert x (byteC x)) ∅ }

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness
