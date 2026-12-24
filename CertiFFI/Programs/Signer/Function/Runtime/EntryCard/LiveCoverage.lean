/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.LiveForm
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.FullCoverage
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Returns
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.Launch

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open CertiFFI.Card.Interrupt IsaWitness.Chip IsaWitness.Std
open ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 40000

variable {r : LaunchRecord} {k : LinuxK} {s : State} {i : Fin 20}

theorem XL.liveCoverage {e : LArgs} (x : XL r e k s)
    (chip : CoreMatches (GB10.core i) s.regs) :
    Coverage r.main (SignerFootprint r) (entryConfig r (SignerFootprint r) (MachineProfile s)) k s e.ret :=
  x.coverageOfFull fun ev row _ => liveForm ev row chip

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
