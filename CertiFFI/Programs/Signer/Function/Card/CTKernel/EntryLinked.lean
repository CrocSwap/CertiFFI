/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryPlacementWitness
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedE1

@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Walk.FirstReturn
set_option autoImplicit false
set_option maxRecDepth 20000

/-- The linked program and its key test are fixed by the image and E1 spec.
The remaining walk obligations are the inner bodies and replay on their enclosing run. -/
theorem ctSignContract_of_linked
    {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
    (hs : Secp.VerifyKeySound hp cl ha)
    {a : CtSignArgs} {F : ArmFull.Feature → Bool} {r : LaunchRecord} {k : LinuxK} {s : State}
    {ctx : Bytes 200} {sk msg : Bytes 32} {nd : Option (Bytes 32)}
    (rc : NonceRfc6979Contract (LinuxK × State) CycleObs
      (ctSignFrame r witnessLayout a) Drbg.model)
    (prepare : CtSignX witnessLayout a witnessImage F sk msg nd r k s → OnCore s →
      EntryY.AccessOK (ctFullScope witnessLayout a) k s →
      let E := imageEnv witnessLayout a witnessImage
      let c := (entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd).inner (envBase witnessLayout)
      Inner.Bodies E (innerBase witnessLayout) c ∧ ReturnForms r witnessLayout a E k s) :
    CtSignContract Replay.limit r witnessLayout a witnessImage F (Secp.spec hp cl ha hs)
      (nonceRfc6979_as_nonceCallee rc) ctx sk msg nd k s := by
  apply ctSignContract_of_image (scalar := Linked.scalarBase) (tab := Linked.table Linked.shaBase)
    rc witnessPlacement
  intro x core acc
  obtain ⟨program,valid⟩ := Linked.entryE1 hs ctx x core acc
  exact ⟨program,valid,prepare x core acc⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
