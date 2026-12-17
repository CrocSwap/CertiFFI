/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.IsCanonical.ContractRepack
/-!
# CertiFFI.Generic.Card.IsCanonical.ContractRepackPool (row V, route b2; boss 06:08Z)

isCanonical's window with the allocator pool in its write set (reviewer-2 MED-1 (b), route b2:
v2's locked `.bss` pool). `Pool` is a parameter; the v2 signer instance takes the pool range from
ProgramFacts (`SignerFacts.v2Pool`, pipeline, held for the re-pin).
* `iscRwP sp0 Pool`: the frame or the pool;
* `iscSysP`: `iscSysW` and every pool byte EL0-writable;
* `iscSysP_of_contract_claim`: the contract's facts and `RangeOK` with that write set give
  `iscSysP`. OPEN stub.
-/
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Generic.Card.IsCanonical
open IsaWitness.Std IsaWitness.Std.UserView OSWitness.Machine
open CertiFFI.Generic.Deploy

/-- isCanonical's write set with a pool: its frame or the pool. -/
def iscRwP (sp0 : BitVec 64) (Pool : VA → Prop) (va : VA) : Prop := iscFrame sp0 va ∨ Pool va

/-- The window's `Sys` with a pool: `iscSysW` and every pool byte EL0-writable. -/
def iscSysP {A : Type} (base : BitVec 64) (Pool : VA → Prop) (e : IscE A) (s : State) : Prop :=
  iscSysW base e s ∧ ∀ va, Pool va → (IsaWitness.Std.Leak.el0WritePA? s va).isSome

/-- **OPEN (row V b2, contract → isCanonical with a pool).** -/
def iscSysP_of_contract_claim : Prop :=
  ∀ {A : Type} (base : BitVec 64) (Pool : VA → Prop) (e : IscE A) (s : State), SysCfgR s →
    SysCfgM s → RangeOK (iscRd e.pa) (iscRx base) (iscRwP e.sp0 Pool) s → iscSysP base Pool e s

end CertiFFI.Generic.Card.IsCanonical
