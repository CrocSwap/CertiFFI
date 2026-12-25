/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.ExactLoop
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptEntry
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptAccepted
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedCandidate

/-! The loaded program meets `Completes`: the attempt returns status 1 whenever its nonce is usable. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Math.Limbs4 Scalar.Math EC CertiFFI.Math.WeierstrassJac FE
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 1600000
open CertiFFI.Card Walk.OpStep Walk.Region
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open Linked Gen.CtEcdsaSignInnerBlocks

variable [CertiFFI.Programs.Signer.Function.Card.CTKernel.Load]
variable {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
    (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha)
    {a : CtSignArgs} {F : ArmFull.Feature → Bool}
    {sk msg : Bytes 32} {nd : Option (Bytes 32)} {r : LaunchRecord} {k : LinuxK} {s : State}

omit [CertiFFI.Programs.Signer.Function.Card.CTKernel.Load] in
/-- A usable attempt has a good nonce, in the form that `tagged` asks for. -/
theorem goodOfValid {ctx : Bytes 200} {key m nonce : Bytes 32} {b : Bytes 65}
    (hb : Secp.attemptValid hp cl ha ctx key m nonce b) : GoodNonce hp cl ha key nonce m := by
  unfold Secp.attemptValid at hb
  obtain ⟨d0,d1,k0,k1,x,y,e,r0,s0,_⟩ := hb
  exact goodNonceOfPoint ⟨d0,d1⟩ ⟨k0,k1⟩ e r0 s0

include hf in
/-- As `entryAttempt`, with `tagged` in place of `attempt`. -/
theorem entryTagged (ctx : Bytes 200)
    (x : CtSignX Load.layout a witnessImage F sk msg nd r k s) {nonce : Bytes 32} {v : StateSnap} {b : Bytes 65} :
    let c := (entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd).inner (envBase Load.layout)
    AttemptArgs c nonce v → AttemptAccess (imageEnv Load.layout a witnessImage) c.s₀ v →
    Secp.attemptValid hp cl ha ctx sk msg nonce b →
    Contract (imageEnv Load.layout a witnessImage) (start (innerBase Load.layout)) (finish (innerBase Load.layout))
      (atSnap c.s₀ v) (holds c.s₀ (BeforeRet v (Tagged c nonce v))) := by
  intro c args access hb
  rw [innerLocation]
  exact tagged (hs := hs) (machine (witnessCode x.system.disjoint) (witnessSymbols a) hp hf)
    (V.generator (entryPoints (Secp.spec hp cl ha hs) ctx x)) rfl args access (goodOfValid hb)

include hf in
theorem entryCompletes (ctx : Bytes 200)
    (x : CtSignX Load.layout a witnessImage F sk msg nd r k s)
    (core : OnCore s) (acc : EntryY.AccessOK (ctFullScope Load.layout a) k s) :
    Completes (imageEnv Load.layout a witnessImage) (innerBase Load.layout)
      ((entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd).inner (envBase Load.layout)) := by
  intro nonce v b args hb
  have pr := (entryE1 hs ctx x core acc).1
  have start : Envelope.Start (imageEnv Load.layout a witnessImage)
      (entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd) := x.start core.facts acc rfl
  have perm := Envelope.permissions (envBase Load.layout) start
  have hb' : Secp.attemptValid hp cl ha ctx sk msg nonce b := hb
  have linkedArgs := args.link (pcAt (innerBase Load.layout) 35)
  exact taggedCall pr.image pr.links (entryTagged hf hs ctx x linkedArgs (perm.attempt linkedArgs) hb')

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
