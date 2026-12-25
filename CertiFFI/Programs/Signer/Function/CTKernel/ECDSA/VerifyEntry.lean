/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifySymbols
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedPoints
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedE1

/-! Discharge the verification half of sign_inner at the loaded signing entry. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Math.Limbs4 Scalar.Math EC CertiFFI.Math.WeierstrassJac FE
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 800000


open CertiFFI.Card Walk.OpStep Walk.Region
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open Linked Gen.CtEcdsaSignInnerBlocks

variable [CertiFFI.Programs.Signer.Function.Card.CTKernel.Load]

theorem generator {c : Call} (p : PointsAt c pointBase) :
    GeneratorTable c (Load.layout.textBase + pointUnit) := by
  rw [show Load.layout.textBase + pointUnit = pointBase from LoadTable.shift (by decide +kernel)]
  exact ⟨p.data,p.sep,p.bytes⟩

variable {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
    (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha)
    {a : CtSignArgs} {F : ArmFull.Feature → Bool}
    {sk msg : Bytes 32} {nd : Option (Bytes 32)} {r : LaunchRecord} {k : LinuxK} {s : State}

include hf in
theorem entryVerify (ctx : Bytes 200)
    (x : CtSignX Load.layout a witnessImage F sk msg nd r k s) :
    Verified (imageEnv Load.layout a witnessImage) (innerBase Load.layout)
      ((entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd).inner (envBase Load.layout)) := by
  rw [innerLocation]
  exact verifyKey hp cl ha hs
    (machine (witnessCode x.system.disjoint) (witnessSymbols a) hp hf)
    (generator (entryPoints (Secp.spec hp cl ha hs) ctx x)) rfl

include hf in
theorem entryVerifyCall (ctx : Bytes 200)
    (x : CtSignX Load.layout a witnessImage F sk msg nd r k s)
    (core : OnCore s) (acc : EntryY.AccessOK (ctFullScope Load.layout a) k s) :
    let c := (entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd).inner (envBase Load.layout)
    ∀ sig v, VerifyArgs c sig v → VerifyCall (imageEnv Load.layout a witnessImage)
      (pcAt (innerBase Load.layout) 113) c.s₀ c.es c.a sig v := by
  let c := entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd
  have start : Envelope.Start (imageEnv Load.layout a witnessImage) c := x.start core.facts acc rfl
  have pr := (entryE1 hs ctx x core acc).1
  exact (entryVerify hf hs ctx x).verifyCall pr.image (Envelope.permissions _ start) pr.links

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
