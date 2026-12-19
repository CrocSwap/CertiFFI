/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ResidencyRFields
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ResidencyRTouched
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ResidencyRReady
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ResidencyRInv

public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Defs

/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBit.ResidencyR

Doug D2376/D2387, piece V3a-3b (sve-b): the card's line invariant over TOUCHED-byte residency.

`Ready k u` (Defs) mixes system facts with facts that need the current word's bytes resident:
`StartX`'s fetch of `words k` and `fetchWord?`, and `Site k` (its LDP view at words 0, 1, 12,
15). It splits exactly (`ready_iff`) into:
- `ReadySys k u`: the S3 bundle, retry and run scopes, the fetched-word identity (conditional
  on the fetch), EL0, alignment, BTYPE and configuration; none of it reads a byte through a
  translation that must succeed;
- `ReadyRes k u`: the fetch of `words k` succeeds, and `Site k`.

`TouchedRes k u` is exactly the bytes word `k`'s cycle touches: its 4 fetch bytes EL0-fetchable,
and, at an LDP word, its 16 load bytes EL0-readable (both element accesses). The residency-free
line invariant keeps the register track and `ReadySys` unconditionally, and only `ReadyRes`
under `TouchedRes` (reviewer-2 / runtime-arch: the register track must survive a migration
fault, so it is NOT under the implication):

`InvR k s := track (regs) = run k ∧ ReadySys k (seeReset s) ∧
  (TouchedRes k (seeReset s) → ReadyRes k (seeReset s))`.

`inv_iff_invR` recovers `Inv` exactly where the touched bytes are resident, and `invR_of_inv`
weakens `Inv` to `InvR` everywhere.
-/

@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)

/-- **Sync with `LdpSite`** (reviewer-2 LOW-1): `TouchedRes`'s LDP addresses are `LdpSite`'s, by
definition, at each of the 4 LDP words; an edit to either field tuple breaks these. -/
theorem ldpSite_eq_ldpVA (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (u : State) :
    (LdpSite a0 a1 a2 a3 b0 b1 b2 b3 0 u ↔
      LdpView (ldpVA ldpF0 u) b0 b1 u) ∧
    (LdpSite a0 a1 a2 a3 b0 b1 b2 b3 1 u ↔
      LdpView (ldpVA ldpF1 u) a0 a1 u) ∧
    (LdpSite a0 a1 a2 a3 b0 b1 b2 b3 12 u ↔
      LdpView (ldpVA ldpF12 u) a2 a3 u) ∧
    (LdpSite a0 a1 a2 a3 b0 b1 b2 b3 15 u ↔
      LdpView (ldpVA ldpF15 u) b2 b3 u) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- **`Ready` splits exactly** into its system and residency halves. -/
theorem ready_iff (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (k : Nat) (u : State) :
    Ready I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 k u ↔
      ReadySys I hI (real := real) inv k u ∧ ReadyRes a0 a1 a2 a3 b0 b1 b2 b3 k u := by
  constructor
  · rintro ⟨c0, acc, H, hcs, hwr, hrs, hfw, hel, hsite, hr, hk, hu, hf, hw, hal, hbn, hcfg,
      hbt⟩
    exact ⟨⟨c0, acc, H, hcs, hwr, hrs, hfw, hel, hr, hk, hu, hal, hbn, hcfg, hbt⟩, hf, hw,
      hsite⟩
  · rintro ⟨⟨c0, acc, H, hcs, hwr, hrs, hfw, hel, hr, hk, hu, hal, hbn, hcfg, hbt⟩, hf, hw,
      hsite⟩
    exact ⟨c0, acc, H, hcs, hwr, hrs, hfw, hel, hsite, hr, hk, hu, hf, hw, hal, hbn, hcfg, hbt⟩

/-- `Inv` gives `InvR` (at every state). -/
theorem invR_of_inv (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (k : Nat) (s : State)
    (h : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s) :
    InvR I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s :=
  let ⟨hs, hr⟩ := (ready_iff I hI inv a0 a1 a2 a3 b0 b1 b2 b3 k (seeReset s)).1 h.2
  ⟨h.1, hs, fun _ => hr⟩

/-- **`InvR` is `Inv` where the touched bytes are resident.** -/
theorem inv_iff_invR (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (k : Nat) (s : State)
    (hT : TouchedRes k (seeReset s)) :
    Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s ↔
      InvR I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s :=
  ⟨invR_of_inv I hI inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s, fun ⟨ht, hs, hr⟩ =>
    ⟨ht, (ready_iff I hI inv a0 a1 a2 a3 b0 b1 b2 b3 k (seeReset s)).2 ⟨hs, hr hT⟩⟩⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
