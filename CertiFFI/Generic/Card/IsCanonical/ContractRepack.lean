/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.IsCanonical.Claim
public import CertiFFI.Generic.Deploy.Contract
/-!
# CertiFFI.Generic.Card.IsCanonical.ContractRepack (row V, claim first)

isCanonical's window sets in contract terms and the repack from the contract's facts to
`iscSys` (the isCanonical form of `cardEntryS_of_contract_claim`). OPEN stub.
* read set `iscRd pa`: the 72-byte argument object `[pa, pa + 72)` (header and limbs);
* fetch set `iscRx base`: the 228 code bytes;
* write set: empty. The function's own writes go to the stack scratch below the entry SP (not in
  the caller-visible `F`) and to fresh heap blocks, which the heap premise covers (draft 3), so
  neither is a window range.
-/
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Generic.Card.IsCanonical
open IsaWitness.Std IsaWitness.Std.UserView OSWitness.Machine
open CertiFFI.Generic.Deploy

/-- isCanonical's read set: the argument object `[pa, pa + 72)`. -/
def iscRd (pa : BitVec 64) (va : VA) : Prop := ∃ j, j < 72 ∧ va = pa + BitVec.ofNat 64 j

/-- isCanonical's fetch set: its 228 code bytes at `base`. -/
def iscRx (base : BitVec 64) (va : VA) : Prop := ∃ j, j < 228 ∧ va = base + BitVec.ofNat 64 j

/-- **OPEN (row V, contract → isCanonical).** The contract's system facts and isCanonical's range
facts give `iscSys`. -/
def iscSys_of_contract_claim : Prop :=
  ∀ {A : Type} (base : BitVec 64) (e : IscE A) (s : State), SysCfgR s → SysCfgM s →
    RangeOK (iscRd e.pa) (iscRx base) (fun _ => False) s → iscSys base e s

end CertiFFI.Generic.Card.IsCanonical
