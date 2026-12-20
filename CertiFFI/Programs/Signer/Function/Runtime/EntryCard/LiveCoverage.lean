/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.LiveForm
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.FullCoverage
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Returns

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open CertiFFI.Card.Interrupt IsaWitness.Chip IsaWitness.Std
open ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 40000

variable {r : LaunchRecord} {k : LinuxK} {s : State} {i : Fin 20}

theorem XL.liveCoverage {e : LArgs} (x : XL r e k s)
    (chip : CoreMatches (GB10.core i) s.regs)
    (stage1 : _get_SCTLR_EL2_Type_M (Register.SCTLR_EL2.get s.regs) = 1#1) :
    Coverage r.main (SignerFootprint r) (entryConfig r (SignerFootprint r) (MachineProfile s)) k s e.ret :=
  x.coverageOfFull fun ev row _ => liveForm ev row chip stage1

theorem XI.liveCoverage {e : IscE Scalar} (x : XI r e k s)
    (chip : CoreMatches (GB10.core i) s.regs)
    (stage1 : _get_SCTLR_EL2_Type_M (Register.SCTLR_EL2.get s.regs) = 1#1) :
    Coverage r.main (SignerFootprint r) (entryConfig r (SignerFootprint r) (MachineProfile s)) k s e.ret :=
  x.coverageOfFull fun ev row _ => liveForm ev row chip stage1

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
