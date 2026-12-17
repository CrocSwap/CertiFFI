/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CertiFFI.Generic.Card.LessThanBit.Defs

/-!
# CertiFFI.Generic.Card.LessThanBit.ResidencyR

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
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b

namespace CertiFFI.Generic.Card.LessThanBit
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- The VA of an `LdpOffset` (no writeback): base register at `u` plus the offset. -/
def ldpVA (f : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) (u : State) : BitVec 64 :=
  IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 f.Rn u.regs +
    IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset f

/-- The `LdpOffset` fields of the card's LDP words (0, 1, 12, 15), named once: `TouchedRes` and
`ldpSite_eq_ldpVA` both use these constants (reviewer-2 LOW-1). -/
def ldpF0 : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields :=
  ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩
def ldpF1 : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields :=
  ⟨1#1, 1#7, 10#5, 0#5, 9#5⟩
def ldpF12 : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields :=
  ⟨1#1, 3#7, 14#5, 0#5, 13#5⟩
def ldpF15 : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields :=
  ⟨1#1, 3#7, 9#5, 1#5, 12#5⟩

/-- The 16 bytes of an LDP at `va` are EL0-readable (both 8-byte elements). -/
def LdpRes (va : BitVec 64) (u : State) : Prop :=
  ∀ i < 16, (Translate.el0ReadByte? u (va + BitVec.ofNat 64 i)).isSome

/-- **The bytes word `k`'s cycle touches are resident**: the 4 fetch bytes at the PC are
EL0-fetchable, and at the LDP words 0, 1, 12, 15 the 16 load bytes are EL0-readable (the same
addresses as `LdpSite`). -/
def TouchedRes (k : Nat) (u : State) : Prop :=
  (∀ i < 4, (Translate.el0FetchPA? u (u.regs._PC + BitVec.ofNat 64 i)).isSome) ∧
  match k with
  | 0 => LdpRes (ldpVA ldpF0 u) u
  | 1 => LdpRes (ldpVA ldpF1 u) u
  | 12 => LdpRes (ldpVA ldpF12 u) u
  | 15 => LdpRes (ldpVA ldpF15 u) u
  | _ => True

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

/-- The residency-free half of `Ready k u`. -/
def ReadySys (k : Nat) (u : State) : Prop :=
  ∃ (c0 : Translate.Cfg) (acc : AccessDescriptor),
    S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc ∧ CfgScope u ∧
    WitnessedRetry inv u c0 acc ∧ S3RunScope real @LandScopeQ357S inv u ∧
    (∀ w' sF, __FetchInstr u.regs._PC u = .ok (.__A64, w') sF → w' = words k) ∧
    u.regs.PSTATE.EL = 0#2 ∧
    S3RetryScope real @LandScopeQ357S inv u ∧ CycleReadyKept u ∧
    IsaWitness.Release.Export.CycleKeepsUserOk.userP u ∧ u.regs._PC.toNat % 4 = 0 ∧
    Register.BTypeNext.get u.regs = 0#2 ∧
    (∀ c, Translate.cfgAt u u.regs._PC = some c → c.oaBits < 56) ∧
    u.regs.PSTATE.BTYPE = 0#2

/-- The residency-bearing half of `Ready k u`: the fetch of `words k` and the site facts. -/
def ReadyRes (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (k : Nat) (u : State) : Prop :=
  (∃ sF, __FetchInstr u.regs._PC u = .ok (.__A64, words k) sF) ∧
    fetchWord? u u.regs._PC = some (words k) ∧ Site a0 a1 a2 a3 b0 b1 b2 b3 k u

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

/-- **The line invariant over touched-byte residency.** The register track and `ReadySys` hold
unconditionally; `ReadyRes` only where word `k`'s touched bytes are resident. -/
def InvR (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (k : Nat) (s : State) : Prop :=
  track s.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 k ∧
    ReadySys I hI (real := real) inv k (seeReset s) ∧
    (TouchedRes k (seeReset s) → ReadyRes a0 a1 a2 a3 b0 b1 b2 b3 k (seeReset s))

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

end CertiFFI.Generic.Card.LessThanBit
