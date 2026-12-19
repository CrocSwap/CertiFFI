/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.IsCanonical.Claim
public import CertiFFI.Programs.Signer.Function.Deploy.Contract
/-!
# CertiFFI.Programs.Signer.Function.Card.IsCanonical.ContractRepack (row V, claim first)

isCanonical's window sets in contract terms and the repack from the contract's facts to
`iscSys` (the isCanonical form of `cardEntryS_of_contract_claim`). OPEN stub.
* read set `iscRd pa`: the 72-byte argument object `[pa, pa + 72)` (header and limbs);
* fetch set `iscRx base`: the 228 code bytes;
* write set `iscFrame sp0`: isCanonical's own 64-byte frame `[sp0 - 64, sp0)` (its four stack
  stores: `stp x29, x30, [sp, #-64]!`, `str x23, [sp, #16]`, `stp x22, x21, [sp, #32]`,
  `stp x20, x19, [sp, #48]`), so that those stores cannot fault in a non-call stretch (reviewer-2
  MED-1 (a)). Its other stores go to the fresh block (MED-1 (b), not a window range here).
* `iscSysW`: `iscSys` and EL0-writability of the frame (the window's `Sys`).
-/
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.IsCanonical
open IsaWitness.Std IsaWitness.Std.UserView OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Deploy

/-- isCanonical's read set: the argument object `[pa, pa + 72)`. -/
def iscRd (pa : BitVec 64) (va : VA) : Prop := ∃ j, j < 72 ∧ va = pa + BitVec.ofNat 64 j

/-- isCanonical's fetch set: its 228 code bytes at `base`. -/
def iscRx (base : BitVec 64) (va : VA) : Prop := ∃ j, j < 228 ∧ va = base + BitVec.ofNat 64 j

/-- isCanonical's write set: its own 64-byte frame below the entry SP. -/
def iscFrame (sp0 : BitVec 64) (va : VA) : Prop :=
  ∃ j, j < 64 ∧ va = sp0 - 64 + BitVec.ofNat 64 j

/-- The window's `Sys` at isCanonical: `iscSys` and the frame EL0-writable. -/
def iscSysW {A : Type} (base : BitVec 64) (e : IscE A) (s : State) : Prop :=
  iscSys base e s ∧
    ∀ j, j < 64 → (IsaWitness.Std.Leak.el0WritePA? s (e.sp0 - 64 + BitVec.ofNat 64 j)).isSome

/-- **OPEN (row V, contract → isCanonical).** The contract's system facts and isCanonical's range
facts give `iscSysW`. -/
def iscSys_of_contract_claim : Prop :=
  ∀ {A : Type} (base : BitVec 64) (e : IscE A) (s : State), SysCfgR s → SysCfgM s →
    RangeOK (iscRd e.pa) (iscRx base) (iscFrame e.sp0) s → iscSysW base e s

end CertiFFI.Programs.Signer.Function.Card.IsCanonical
