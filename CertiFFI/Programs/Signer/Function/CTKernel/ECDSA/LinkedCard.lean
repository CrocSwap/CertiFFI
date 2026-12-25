/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryPlacement
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedProgram
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedWitness
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedRead
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.LoadTable
public import CertiFFI.Card.Interrupt.Entry.ChipReady

/-! Supply the program field of the loaded signer card, from the entry
state and the same access premise as the envelope walk. -/
@[expose] public noncomputable section
variable [CertiFFI.Programs.Signer.Function.Card.CTKernel.Load]
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card Walk.OpStep Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard

abbrev scalarBase := Load.layout.textBase + scalarUnit
abbrev shaBase := Load.layout.textBase + shaUnit

theorem innerLocation : innerBase Load.layout = Load.layout.textBase + innerUnit :=
  LoadTable.shiftSub (show BitVec.ofNat 64 witnessLayout.innerOff - Gen.CtEcdsaSignInner.entry = innerUnit
    by decide +kernel)

theorem tableLocation : tablePtr shaBase =
    Load.layout.rodataBase + BitVec.ofNat 64 Load.layout.sha256KOff := LoadTable.shaTable

theorem entryProgram {a : CtSignArgs} {F : ArmFull.Feature → Bool}
    {sk msg : Bytes 32} {nd : Option (Bytes 32)} {r : LaunchRecord} {k : LinuxK} {s : State}
    (es : EcdsaSpec) (ctx : Bytes 200)
    (x : CtSignX Load.layout a witnessImage F sk msg nd r k s)
    (core : OnCore s) (acc : EntryY.AccessOK (ctFullScope Load.layout a) k s) :
    Inner.Program (imageEnv Load.layout a witnessImage) (innerBase Load.layout)
      scalarBase ((entryCall s es ctx sk msg nd).inner (envBase Load.layout)) (table shaBase) := by
  let c := entryCall s es ctx sk msg nd
  have a0 : Envelope.Start (imageEnv Load.layout a witnessImage) c := x.start core.facts acc rfl
  rw [innerLocation]
  exact (witnessCode x.system.disjoint).program (Envelope.innerStart _ a0)
    (Envelope.permissions _ a0)
    (entryTable x c rfl x.user.sp rfl _ shaBase tableLocation witnessBytes)

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
end
