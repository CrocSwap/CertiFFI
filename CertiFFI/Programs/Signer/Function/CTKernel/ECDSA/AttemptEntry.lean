/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptBody
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyEntry

/-! Bind both inner calls to the loaded signing entry and its generator table. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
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

theorem witnessSymbols (a : CtSignArgs) :
    SymbolsAt (imageEnv Load.layout a witnessImage) Load.layout.textBase where
  toSymbolsAt := V.witnessSymbols a
  add := fromSymbol (unit := scalarUnit) Symbols.ctScAdd (by decide +kernel)
  neg := fromSymbol (unit := scalarUnit) Symbols.ctScNeg (by decide +kernel)
  cmov := fromSymbol (unit := scalarUnit) Symbols.ctScCmov (by decide +kernel)

variable {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
    (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha)
    {a : CtSignArgs} {F : ArmFull.Feature → Bool}
    {sk msg : Bytes 32} {nd : Option (Bytes 32)} {r : LaunchRecord} {k : LinuxK} {s : State}

include hf in
theorem entryAttempt (ctx : Bytes 200)
    (x : CtSignX Load.layout a witnessImage F sk msg nd r k s) :
    Attempted (imageEnv Load.layout a witnessImage) (innerBase Load.layout)
      ((entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd).inner (envBase Load.layout)) := by
  rw [innerLocation]
  exact attempt hp cl ha hs
    (machine (witnessCode x.system.disjoint) (witnessSymbols a) hp hf)
    (V.generator (entryPoints (Secp.spec hp cl ha hs) ctx x)) rfl

include hf in
theorem entryBodies (ctx : Bytes 200)
    (x : CtSignX Load.layout a witnessImage F sk msg nd r k s) :
    Bodies (imageEnv Load.layout a witnessImage) (innerBase Load.layout)
      ((entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd).inner (envBase Load.layout)) :=
  ⟨entryAttempt hf hs ctx x,V.entryVerify hf hs ctx x⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
