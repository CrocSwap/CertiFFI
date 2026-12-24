/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryEnvelope
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryImage
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryStatic

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Programs.Signer.Function.CTKernel
open ECDSA Gen.CtEcdsaSignEnvelope Gen.CtEcdsaSignEnvelopeBlocks
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {L : CtKernelLayout} {a : CtSignArgs} {img : CtKernelImage}

def envBase (L : CtKernelLayout) := L.textBase + BitVec.ofNat 64 L.envOff - entry
def innerBase (L : CtKernelLayout) :=
  L.textBase + BitVec.ofNat 64 L.innerOff - Gen.CtEcdsaSignInner.entry

def innerImm := (words 7).extractLsb' 0 26

/-- Linked bytes, section bounds and the symbol addressed by the one BL. -/
structure EnvelopePlacement (L : CtKernelLayout) (img : CtKernelImage) : Prop where
  fit : L.envOff + 4 * count ≤ L.textLen
  image : ∀ i < count, imageWord img (L.envOff + 4 * i) = words i
  target : Table.destination (pcAt (envBase L) 7) innerImm =
    Gen.CtEcdsaSignInnerBlocks.pcAt (innerBase L) 0

theorem EnvelopePlacement.symbol (h : EnvelopePlacement L img) :
    ImageSymbol L img L.envOff count words :=
  ⟨L.env_align,h.fit,h.image,static_of_symbolStatic (by decide +kernel)⟩

theorem envPlace (L : CtKernelLayout) :
    envBase L + entry = L.textBase + BitVec.ofNat 64 L.envOff := by
  unfold envBase
  bv_omega

theorem EnvelopePlacement.text (h : EnvelopePlacement L img) :
    EntryText L img (imageEnv L a img) := by
  apply imageEnv_text
  have eq := h.image 0 (by decide)
  simp only [Nat.mul_zero,Nat.add_zero] at eq
  rw [eq]
  exact h.symbol.static 0 (by decide)

theorem EnvelopePlacement.program (h : EnvelopePlacement L img) (d : CtSignDisjoint L a)
    {scalar : BitVec 64} {tab : Inner.Table} {c : Envelope.Call}
    (inner : Inner.Program (imageEnv L a img) (innerBase L) scalar (c.inner (envBase L)) tab) :
    Envelope.Program (imageEnv L a img) (envBase L) (innerBase L) scalar tab c := by
  have all : ∀ i < count, (imageEnv L a img).code (pcAt (envBase L) i) (words i) :=
    h.symbol.code (envPlace L)
  refine ⟨⟨imageEnv_safe d,imageEnv_det d,⟨?_,fun i hi => ⟨_,all i hi⟩⟩,
      h.symbol.low d (envPlace L)⟩,?_,inner,all 40 (by decide)⟩
  · have fit : ∀ i ∈ blockIndices, i < count := by decide +kernel
    exact fun i hi => all i (fit i hi)
  · refine ⟨innerImm,?_,continues_of_ok (by decide +kernel),by decide +kernel,
      by decide +kernel,h.target⟩
    rw [show Branch.BL.encode innerImm = words 7 by decide +kernel]
    exact all 7 (by decide)

open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Walk.FirstReturn
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open CertiFFI.Card.Walk.Region

theorem ctSignContract_of_image
    {r : LaunchRecord} {k : LinuxK} {s : State} {es : EcdsaSpec}
    {ctx : Bytes 200} {sk msg : Bytes 32} {nd : Option (Bytes 32)}
    {F : ArmFull.Feature → Bool} {scalar : VA} {tab : Inner.Table}
    (rc : NonceRfc6979Contract (LinuxK × State) CycleObs (ctSignFrame r L a) Drbg.model)
    (h : EnvelopePlacement L img)
    (prepare : CtSignX L a img F sk msg nd r k s → OnCore s →
      EntryY.AccessOK (ctFullScope L a) k s →
      let E := imageEnv L a img
      let c := (entryCall s es ctx sk msg nd).inner (envBase L)
      Inner.Program E (innerBase L) scalar c tab ∧ Inner.Key.Valid c ∧
      Inner.Bodies E (innerBase L) c ∧
      ReturnForms r L a E k s) :
    CtSignContract Replay.limit r L a img F es
      (nonceRfc6979_as_nonceCallee rc) ctx sk msg nd k s := by
  have pc : L.textBase + BitVec.ofNat 64 L.envOff = pcAt (envBase L) 0 := by
    simp [pcAt,envPlace]
  apply ctSignContract_of_walk (ec := innerBase L) (scalar := scalar) (tab := tab)
    rc (h.text (a := a)) rfl rfl pc
  intro x core acc
  obtain ⟨inner,valid,bodies,forms⟩ := prepare x core acc
  exact ⟨h.program x.system.disjoint inner,valid,bodies,forms⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
