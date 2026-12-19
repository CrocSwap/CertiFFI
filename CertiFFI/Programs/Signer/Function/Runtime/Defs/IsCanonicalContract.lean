/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.IsCanonicalClaim
public import CertiFFI.Programs.Signer.Function.Deploy.TrustVGNCClaims
public import CertiFFI.Programs.Signer.Function.Deploy.TrustVGBehaviour
public import CertiFFI.Programs.Signer.Function.Card.IsCanonical.ContractRepack
public import CertiFFI.Programs.Signer.Function.Card.ContractRepack
/-!
# CertiFFI.Programs.Signer.Runtime.IsCanonicalContract (row V: `trustVG_of_contract`, claim first)

isCanonical's trust premise derived from the program-independent contract `Contract` (D2087; Doug
D2102 D2, D2158 guard (i')), in place of a per-program TrustV row:
* `iscRdE` / `iscRxE` / `iscRwE`: the window sets of the family `IscE Scalar ⊕ LtbEntry`
  (isCanonical: `iscRd`, `iscRx`, write set its own 64-byte frame `iscFrame`, reviewer-2 MED-1 (a);
  the inner lessThanBit: `cardRd`, `cardRx`, no write set);
* `iscTrustNC`: `iscTrust`'s family and launch pin with the non-call body (`TrustVGPNC`). Two
  changes on isCanonical's side for MED-1 (a): the window footprint also covers the frame
  (`Admissible.inF` needs `Rw ⊆ F`), and `Sys` is `iscSysW` (`iscSys` and the frame writable);
* `iscAdmissible`: the program-side obligation (`GAdmissible` at the family), DERIVED from
* `iscBehaviour`: the family's named program premises (b5 `sealedAtEntries`, the per-entry
  footprint facts, b-in `inputsAdmissible`; `GBehaviour`), by `gAdmissible_of_behaviour`;
* `trustVG_of_contract_claim` (OPEN): `Contract` at launcher `L` with isCanonical's launch pin, and
  `iscAdmissible`, give `iscTrustNC`;
* `IsCanonicalV1TypeNC`: the claim type with `iscTrustNC` as its trust premise (the form the proof
  consumes); `IsCanonicalV1TypeC`: the claim type with `Contract` and `iscAdmissible` in place of
  any trust premise; the program side is `iscBehaviour` (the form that is cited; only at the
  D-CONTRACT row's concrete launcher, reviewer-2 LOW-1).

**Stated v1 limitation (reviewer-2 MED-1 (b)).** isCanonical's stores into the freshly allocated
block (`stp x20, x21, [x0]` right after the allocator call, `stp w8, w9, [x0]`,
`stp x22, x23, [x0, #16]`, `str w9, [x19]`) are NOT in any window write set here, so on v1 the
contract does not keep them non-faulting: a data abort there trips the non-call guard. Agreed
route (b2), at the v2 re-pin: the pool's static range (ProgramFacts symbol bounds) joins `iscRwE`
and `iscFE`, with `Admissible` shown for it at the real entry, and the allocator tree's callee
contract states that every block lies in the pool. Route (b1), a generic write-persistence clause
in `Contract`, is l6-contract's and Doug's to decide, only if v1 must close.

**Scope (reviewer-2, 07:14Z).** isCanonical's guarantee holds up to the first syscall or fault in
its call tree: the window ends there (the non-call guard trips) and makes no further claim. Slow
paths (`_mi_malloc_generic`, the OS and option-init paths, `lean_del_core_other` finalizers, the
unwinder) are NOT covered. At v2 the direct-BL closure has 613 functions with 262 SVC/BLR sites
(pipeline-f6d9, d69f2a75); covering them needs cut premises or a heap-invariant proof (coverage
item for Doug). No text citing this row may read as covering the whole function unconditionally.
-/
@[expose] public section
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Abi OSWitness.Standard OSWitness.Machine
  OSWitness.Contract OSWitness.Deploy
open CertiFFI.Card.Runtime CertiFFI.Programs.Signer.Function.Deploy
open IsaWitness.Std (State)

namespace CertiFFI.Programs.Signer.Runtime
set_option autoImplicit false

local notation "VA" => OSWitness.Machine.VA

/-- The family's entry data: isCanonical's own entries and the inner lessThanBit entries. -/
abbrev IscFam : Type :=
  CertiFFI.Programs.Signer.Function.Card.IsCanonical.IscE Scalar ⊕ CertiFFI.Programs.Signer.Function.Card.TrustVG.LtbEntry

/-- The family's `Entry` (as in `iscTrust`). -/
def iscEntryE (r : LaunchRecord) : IscFam → UserSide → Prop :=
  Sum.elim (CertiFFI.Programs.Signer.Function.Card.IsCanonical.iscEntry iscLimbs (r.base + isCanonicalOff))
    (CertiFFI.Programs.Signer.Function.Card.TrustVG.ltbEntry (r.base + ltbOff) r.base ltbImg)

/-- The family's return address (as in `iscTrust`). -/
def iscRetE : IscFam → VA := Sum.elim (fun e => e.ret) (fun e => e.2.2.2.2.2.2.2.2.2.2)

/-- The family's window footprint: `iscTrust`'s, and isCanonical's own frame (MED-1 (a)). -/
def iscFE (r : LaunchRecord) : IscFam → VA → Prop :=
  Sum.elim (fun e va => iscFv r e.pa e.sp0 va ∨ CertiFFI.Programs.Signer.Function.Card.IsCanonical.iscFrame e.sp0 va)
    (fun e => CertiFFI.Programs.Signer.Function.Card.LessThanBit.InFc (r.base + ltbOff) e.2.2.2.2.2.2.2.2.1
      e.2.2.2.2.2.2.2.2.2.1)

/-- The family's `Sys`: `iscTrust`'s, with isCanonical's frame writable (`iscSysW`, MED-1 (a)). -/
def iscSysE (r : LaunchRecord) : IscFam → State → Prop :=
  Sum.elim (CertiFFI.Programs.Signer.Function.Card.IsCanonical.iscSysW (r.base + isCanonicalOff))
    (CertiFFI.Programs.Signer.Function.Card.TrustVG.ltbSys (r.base + ltbOff))

/-- The family's read sets. -/
def iscRdE : IscFam → VA → Prop :=
  Sum.elim (fun e => CertiFFI.Programs.Signer.Function.Card.IsCanonical.iscRd e.pa)
    (fun e => CertiFFI.Programs.Signer.Function.Card.ContractRepack.cardRd e.2.2.2.2.2.2.2.2.1
      e.2.2.2.2.2.2.2.2.2.1)

/-- The family's fetch sets. -/
def iscRxE (r : LaunchRecord) : IscFam → VA → Prop :=
  Sum.elim (fun _ => CertiFFI.Programs.Signer.Function.Card.IsCanonical.iscRx (r.base + isCanonicalOff))
    (fun _ => CertiFFI.Programs.Signer.Function.Card.ContractRepack.cardRx (r.base + ltbOff))

/-- The family's write sets: isCanonical's own frame; none for the inner lessThanBit. -/
def iscRwE : IscFam → VA → Prop :=
  Sum.elim (fun e => CertiFFI.Programs.Signer.Function.Card.IsCanonical.iscFrame e.sp0) (fun _ _ => False)

/-- isCanonical's launch pin (as in `iscTrust`), in `Contract`'s per-view form. -/
def iscPin (r : LaunchRecord) : RealRun → OSWitness.Linux.LinuxK → List State → Prop :=
  fun x k0 ys => CertiFFI.Programs.Signer.Function.Card.LessThanBit.LaunchPin r.vvar r.vdso r.fa r.main
    (r.base + BitVec.ofNat 64 SignerImage.entryOff) (ImageAtLaunch r) x k0 ys []

/-- **The non-call trust premise of the isCanonical claim**: `iscTrust`'s family and launch pin,
with the non-call body (`TrustVGPNC`), the frame in the footprint and `iscSysW`. -/
def iscTrustNC (r : LaunchRecord) (real : Type) [Sail.SailReal real]
    (D : DeploymentConstraints r.os) : Prop :=
  TrustVGPNC r.vvar r.vdso r.fa real D r.tidOf r.main r.base sealOff (iscEntryE r) iscRetE
    (iscFE r) (iscSysE r)
    (CertiFFI.Programs.Signer.Function.Card.LessThanBit.LaunchPin r.vvar r.vdso r.fa r.main
      (r.base + BitVec.ofNat 64 SignerImage.entryOff) (ImageAtLaunch r))

/-- The program-side obligation: the family's window is `Admissible` under `L` at every
post-seal family entry. -/
def iscAdmissible (r : LaunchRecord) (real : Type) [Sail.SailReal real]
    (D : DeploymentConstraints r.os) (L : Launcher) : Prop :=
  GAdmissible r.vvar r.vdso r.fa real D r.tidOf r.main L r.base sealOff (iscEntryE r) iscRetE
    iscRdE (iscRxE r) iscRwE (iscFE r)

/-- The family's named program premises (b5, footprint at entries, b-in). -/
def iscBehaviour (r : LaunchRecord) (real : Type) [Sail.SailReal real]
    (D : DeploymentConstraints r.os) (L : Launcher) : Prop :=
  GBehaviour r.vvar r.vdso r.fa real D r.tidOf r.main L r.base sealOff (iscEntryE r) iscRdE
    (iscRxE r) iscRwE (iscFE r)

/-- **OPEN (row V, `trustVG_of_contract`).** The contract at launcher `L` with isCanonical's
launch pin, and the program-side admissibility, give `iscTrustNC`. -/
def trustVG_of_contract_claim : Prop :=
  ∀ (r : LaunchRecord) (real : Type) [Sail.SailReal real] (D : DeploymentConstraints r.os)
    (L : Launcher),
    iscAdmissible r real D L →
    Contract r.vvar r.vdso r.fa real D r.tidOf r.main L (iscPin r) →
    iscTrustNC r real D

/-- The v1 GB10 + Linux deployment of `IsCanonicalV1Type`. -/
noncomputable abbrev iscD (r : LaunchRecord) (path : List UInt8) (fp : State → List Buffer)
    (F₀ : ArmFull.Feature → Bool) (E : RealRun → Prop) : DeploymentConstraints r.os :=
  OSWitness.Deploy.V1.v1Deploy r.os path fp (OSWitness.Standard.V1Cfg.gb10Chip F₀)
    (OSWitness.Standard.V1Cfg.gb10Chip_agree F₀ _)
    (fun _ _ _ hR hQ hC hE => OSWitness.Standard.V1Cfg.v1Maintains hR hQ hC hE) E

/-- The isCanonical claim type with the NON-CALL trust premise (the form its proof consumes). -/
def IsCanonicalV1TypeNC : Prop :=
  ∀ (r : LaunchRecord) (path : List UInt8) (fp : State → List Buffer)
    (F₀ : ArmFull.Feature → Bool) (E : RealRun → Prop),
    iscTrustNC r Rat (iscD r path fp F₀ E) →
    leanHeapPremiseM2 r Rat (iscD r path fp F₀ E) →
    CertiFFI.Programs.Signer.Function.Card.IsCanonical.CardIscV1Launched Rat r.vvar r.vdso r.fa
      (iscD r path fp F₀ E) r.tidOf r.main iscLimbs iscRes (iscF r)
      (r.base + isCanonicalOff) r.base sealOff iscDepth 0x68 40
      (r.base + BitVec.ofNat 64 SignerImage.entryOff) (ImageAtLaunch r)

/-- The isCanonical claim type over the CONTRACT (the form that is cited: no per-program trust
premise; the program side is `iscBehaviour`). Cite only at the D-CONTRACT row's concrete launcher
(reviewer-2 LOW-1). -/
def IsCanonicalV1TypeC : Prop :=
  ∀ (r : LaunchRecord) (path : List UInt8) (fp : State → List Buffer)
    (F₀ : ArmFull.Feature → Bool) (E : RealRun → Prop) (L : Launcher),
    Contract r.vvar r.vdso r.fa Rat (iscD r path fp F₀ E) r.tidOf r.main L (iscPin r) →
    iscBehaviour r Rat (iscD r path fp F₀ E) L →
    leanHeapPremiseM2 r Rat (iscD r path fp F₀ E) →
    CertiFFI.Programs.Signer.Function.Card.IsCanonical.CardIscV1Launched Rat r.vvar r.vdso r.fa
      (iscD r path fp F₀ E) r.tidOf r.main iscLimbs iscRes (iscF r)
      (r.base + isCanonicalOff) r.base sealOff iscDepth 0x68 40
      (r.base + BitVec.ofNat 64 SignerImage.entryOff) (ImageAtLaunch r)

end CertiFFI.Programs.Signer.Runtime
