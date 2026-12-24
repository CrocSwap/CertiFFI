/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.FullResidue

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false
set_option maxRecDepth 40000

variable {r : LaunchRecord} {Config : LinuxK → State → Prop} {k : LinuxK} {s : State}

theorem XL.coverageOfFull {e : LArgs} (x : XL r e k s)
    (form : ∀ {p w}, RowEvidence (SignerFootprint r) p w → FullResidue s (SignerFootprint r) p w →
      (IsaWitness.Std.Translate.el0FetchPA? s p.pre.regs._PC).isSome →
      CertiFFI.Card.Interrupt.Form (SignerFootprint r) Config k p) :
    Coverage r.main (SignerFootprint r) Config k s e.ret :=
  x.coverageOfSites (comparatorOfFull form)

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
