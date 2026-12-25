/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.EnvelopeCandidate
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedE1
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryPlacementWitness

/-! Exercise the linked SHA/HMAC/DRBG path from the supplied entry state.
The E1 mathematical premises stay explicit. No replay or final return is assumed. -/
@[expose] public noncomputable section
variable [CertiFFI.Programs.Signer.Function.Card.CTKernel.Load]
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card Walk.OpStep Walk.Region
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000

def ReachesCandidate (a : CtSignArgs) (s : State) (es : EcdsaSpec) (ctx : Bytes 200)
    (sk msg : Bytes 32) (nd : Option (Bytes 32)) : Prop :=
  let E := imageEnv Load.layout a witnessImage
  let c := (entryCall s es ctx sk msg nd).inner (envBase Load.layout)
  ∃ n t, SysRun E n s t ∧ At E (Gen.CtEcdsaSignInnerBlocks.pcAt (innerBase Load.layout) 31) t ∧
    holds s (Inner.Generated c 0) t

theorem entryCandidate {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
    (hs : Secp.VerifyKeySound hp cl ha)
    {a : CtSignArgs} {F : ArmFull.Feature → Bool}
    {sk msg : Bytes 32} {nd : Option (Bytes 32)} {r : LaunchRecord} {k : LinuxK} {s : State}
    (ctx : Bytes 200) (x : CtSignX Load.layout a witnessImage F sk msg nd r k s)
    (core : OnCore s) (acc : EntryY.AccessOK (ctFullScope Load.layout a) k s)
    (range : 0 < Drbg.decode sk ∧ Drbg.decode sk < Secp.n) :
    ReachesCandidate a s (Secp.spec hp cl ha hs) ctx sk msg nd := by
  obtain ⟨inner,valid⟩ := entryE1 hs ctx x core acc
  have pr := witnessPlacement.program (c := entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd)
    x.system.disjoint inner
  have atPC := x.atEntry core.facts (witnessPlacement.text (a := a)) x.system.btype x.system.os.dataBacked
  have pc : Load.layout.textBase + BitVec.ofNat 64 Load.layout.envOff =
      Gen.CtEcdsaSignEnvelopeBlocks.pcAt (envBase Load.layout) 0 := by
    simp [Gen.CtEcdsaSignEnvelopeBlocks.pcAt,envPlace]
  rw [pc] at atPC
  exact Envelope.firstCandidate pr (x.start core.facts acc rfl) valid range s atPC (entrySnap_at s)

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
end
