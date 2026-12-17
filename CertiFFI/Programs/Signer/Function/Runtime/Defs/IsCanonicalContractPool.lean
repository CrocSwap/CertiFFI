/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.IsCanonicalContract
public import CertiFFI.Generic.Card.IsCanonical.ContractRepackPool
/-!
# CertiFFI.Programs.Signer.Runtime.IsCanonicalContractPool (row V, route b2; boss 06:08Z)

`IsCanonicalContract`'s family with the allocator pool in isCanonical's window (reviewer-2 MED-1
(b), route b2, condition 1): the write set and the window footprint also cover `Pool`, and `Sys`
is `iscSysP` (the frame and the pool EL0-writable). `Pool` is a parameter: at the v2 re-pin it is
the image's `v2_pool` range from ProgramFacts (`SignerFacts.v2Pool`, pipeline), at `r.base`.
Condition 2 (every isCanonical allocation lies in the pool) is the allocator contract
`AllocSmallIn … Pool` (`Generic/Card/Runtime/Defs/ContractsPool`), cited by the isCanonical
proof, not by this row. Admissibility of the pool (inF, writeOK, noStack, noLazy) is the program
side, in `iscBehaviourP`.
-/
@[expose] public section
open IsaWitness.Std.UserView OSWitness.Standard OSWitness.Machine OSWitness.Contract
  OSWitness.Deploy
open CertiFFI.Generic.Runtime CertiFFI.Generic.Deploy
open IsaWitness.Std (State)

namespace CertiFFI.Programs.Signer.Runtime
set_option autoImplicit false

local notation "VA" => OSWitness.Machine.VA

/-- A pool range at the load base: `[r.base + off, r.base + off + len)`. -/
def poolAt (r : LaunchRecord) (off len : Nat) (va : VA) : Prop :=
  ∃ j, j < len ∧ va = r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j

/-- The family's write sets with a pool: isCanonical's frame or the pool; none for lessThanBit. -/
def iscRwEP (Pool : VA → Prop) : IscFam → VA → Prop :=
  Sum.elim (fun e => CertiFFI.Generic.Card.IsCanonical.iscRwP e.sp0 Pool) (fun _ _ => False)

/-- The family's window footprint with a pool. -/
def iscFEP (r : LaunchRecord) (Pool : VA → Prop) : IscFam → VA → Prop :=
  Sum.elim (fun e va => iscFE r (.inl e) va ∨ Pool va) (fun e => iscFE r (.inr e))

/-- The family's `Sys` with a pool. -/
def iscSysEP (r : LaunchRecord) (Pool : VA → Prop) : IscFam → State → Prop :=
  Sum.elim (CertiFFI.Generic.Card.IsCanonical.iscSysP (r.base + isCanonicalOff) Pool)
    (CertiFFI.Generic.Card.TrustVG.ltbSys (r.base + ltbOff))

/-- **The non-call trust premise with a pool.** -/
def iscTrustNCP (r : LaunchRecord) (real : Type) [Sail.SailReal real]
    (D : DeploymentConstraints r.os) (Pool : VA → Prop) : Prop :=
  TrustVGPNC r.vvar r.vdso r.fa real D r.tidOf r.main r.base sealOff (iscEntryE r) iscRetE
    (iscFEP r Pool) (iscSysEP r Pool)
    (CertiFFI.Generic.Card.LessThanBit.LaunchPin r.vvar r.vdso r.fa r.main
      (r.base + BitVec.ofNat 64 SignerImage.entryOff) (ImageAtLaunch r))

/-- The family's named program premises with a pool. -/
def iscBehaviourP (r : LaunchRecord) (real : Type) [Sail.SailReal real]
    (D : DeploymentConstraints r.os) (L : Launcher) (Pool : VA → Prop) : Prop :=
  GBehaviour r.vvar r.vdso r.fa real D r.tidOf r.main L r.base sealOff (iscEntryE r) iscRdE
    (iscRxE r) (iscRwEP Pool) (iscFEP r Pool)

/-- **OPEN (row V b2).** The contract with isCanonical's launch pin and the program premises with
a pool give `iscTrustNCP`. -/
def trustVG_of_contract_pool_claim : Prop :=
  ∀ (r : LaunchRecord) (real : Type) [Sail.SailReal real] (D : DeploymentConstraints r.os)
    (L : Launcher) (Pool : VA → Prop),
    iscBehaviourP r real D L Pool →
    Contract r.vvar r.vdso r.fa real D r.tidOf r.main L (iscPin r) →
    iscTrustNCP r real D Pool

end CertiFFI.Programs.Signer.Runtime
