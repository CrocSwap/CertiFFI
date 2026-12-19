/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.IsCanonical.ContractRepack
/-!
# CertiFFI.Programs.Signer.Function.Card.IsCanonical.ContractRepackPool (row V, route b2; boss 06:08Z)


isCanonical's window with the callee tree's data in its write set (reviewer-2 MED-1 (b), route
b2). The window is ONE for the whole function (D2059 (1)), so it covers the callees' execution
too: every data access of the call tree must be in a window range, or a fault there trips the
non-call guard. Hence:
* `iscScratch sp0 depth`: the whole stack scratch `[sp0 - depth, sp0)` (isCanonical's frame and
  the callee frames; `depth = iscDepth = 64 + 8192`, D-ALLOCSTACK), not only the own frame;
* `Pool`: every other data byte the call tree reads or writes: v2's locked `.bss` pool
  (`SignerFacts.v2Pool`, pipeline, held for the re-pin), and the allocator metadata, thread-local
  data and runtime globals the callees touch (to be enumerated with the callee contracts);
* `iscRwP sp0 depth Pool`: the scratch or `Pool`;
* `iscSysP`: `iscSys`, the scratch and every `Pool` byte EL0-writable;
* `iscSysP_of_contract_claim`: the contract's facts and `RangeOK` with that write set give
  `iscSysP`. OPEN stub.
-/
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.IsCanonical
open IsaWitness.Std IsaWitness.Std.UserView OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Deploy

/-- The stack scratch below the entry SP: `[sp0 - depth, sp0)`. -/
def iscScratch (sp0 : BitVec 64) (depth : Nat) (va : VA) : Prop :=
  ∃ j, j < depth ∧ va = sp0 - BitVec.ofNat 64 depth + BitVec.ofNat 64 j

/-- isCanonical's write set with the callee tree's data: the scratch or `Pool`. -/
def iscRwP (sp0 : BitVec 64) (depth : Nat) (Pool : VA → Prop) (va : VA) : Prop :=
  iscScratch sp0 depth va ∨ Pool va

/-- The window's `Sys` with the callee tree's data: `iscSys`, and the scratch and every `Pool`
byte EL0-writable. -/
def iscSysP {A : Type} (base : BitVec 64) (depth : Nat) (Pool : VA → Prop) (e : IscE A)
    (s : State) : Prop :=
  iscSys base e s ∧ ∀ va, iscRwP e.sp0 depth Pool va →
    (IsaWitness.Std.Leak.el0WritePA? s va).isSome

/-- **OPEN (row V b2, contract → isCanonical with a pool).** -/
def iscSysP_of_contract_claim : Prop :=
  ∀ {A : Type} (base : BitVec 64) (depth : Nat) (Pool : VA → Prop) (e : IscE A) (s : State),
    SysCfgR s → SysCfgM s → RangeOK (iscRd e.pa) (iscRx base) (iscRwP e.sp0 depth Pool) s →
    iscSysP base depth Pool e s

end CertiFFI.Programs.Signer.Function.Card.IsCanonical
