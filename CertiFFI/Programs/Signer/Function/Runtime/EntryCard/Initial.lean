/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.LiveCoverage
public import CertiFFI.Card.Interrupt.ProfileEntry

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open CertiFFI.Card.Interrupt IsaWitness.Chip IsaWitness.Std
open ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 40000

variable {r : LaunchRecord} {k : LinuxK} {s : State} {i : Fin 20}

open OSWitness.Standard
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)

private theorem btiOfCore (chip : CoreMatches (GB10.core i) s.regs) :
    featureAt s.regs .FEAT_BTI = true := by
  have on : ∀ j : Fin 20, (GB10.core j).implemented .FEAT_BTI = some true := by decide +kernel
  exact chip.2.2 _ _ (on i)

def InitialAccess (r : LaunchRecord) (k : LinuxK) (s : State) : Prop :=
  EntryY.AccessOK (TagClosed (SignerFootprint r)) k s

theorem XL.initial {e : LArgs} (x : XL r e k s)
    (chip : CoreMatches (GB10.core i) s.regs) (access : InitialAccess r k s) :
    entryConfig r (SignerFootprint r) (MachineProfile s) k s ∧
      Coverage r.main (SignerFootprint r) (entryConfig r (SignerFootprint r) (MachineProfile s)) k s e.ret := by
  have sys := x.system
  obtain ⟨c,acc,_,scope,_⟩ := sys.cfg0
  obtain ⟨controls,on⟩ := MachineProfile.ofEntry (s := s) sys.chip sys.os sys.run sys.host.1
    sys.host.2.1 sys.host.2.2 sys.feat.1 sys.feat.2 (btiOfCore chip) sys.btypeNext scope
  refine ⟨?_,x.liveCoverage chip on⟩
  unfold entryConfig EntryY.Config
  rw [ite_eq_left x.env.level]
  exact ⟨controls,access⟩

theorem XI.initial {e : IscE Scalar} (x : XI r e k s)
    (chip : CoreMatches (GB10.core i) s.regs) (access : InitialAccess r k s) :
    entryConfig r (SignerFootprint r) (MachineProfile s) k s ∧
      Coverage r.main (SignerFootprint r) (entryConfig r (SignerFootprint r) (MachineProfile s)) k s e.ret := by
  have sys := x.system.1.1
  obtain ⟨c,acc,_,scope,_⟩ := sys.cfg0
  obtain ⟨controls,on⟩ := MachineProfile.ofEntry (s := s) sys.chip sys.os sys.run sys.host.1
    sys.host.2.1 sys.host.2.2 sys.feat.1 sys.feat.2 (btiOfCore chip) sys.btypeNext scope
  refine ⟨?_,x.liveCoverage chip on⟩
  unfold entryConfig EntryY.Config
  rw [ite_eq_left x.env.level]
  exact ⟨controls,access⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
