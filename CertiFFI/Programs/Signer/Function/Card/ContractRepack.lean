/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Deploy.ContractClaims
/-!
# CertiFFI.Programs.Signer.Function.Card.ContractRepack

Contract phase C2 (claim first; reviewer-2: statements before proofs): the repack between the
card's entry facts (`CardEntryS`, `ResidentX`) and the contract's (`SysCfgR`, `SysCfgM`,
`RangeOK` at the card's read and fetch sets). OPEN stubs.
-/
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.ContractRepack
open IsaWitness.Std IsaWitness.Std.UserView OSWitness.Machine OSWitness.Contract
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Deploy

/-- The card's read set: the two 32-byte limb objects at `pa + 8`, `pb + 8`. -/
def cardRd (pa pb : BitVec 64) (va : VA) : Prop :=
  ∃ i, i < 32 ∧ (va = pa + 8 + BitVec.ofNat 64 i ∨ va = pb + 8 + BitVec.ofNat 64 i)

/-- The card's fetch set: its 140 code bytes at `base`. -/
def cardRx (base : BitVec 64) (va : VA) : Prop :=
  ∃ j, j < 140 ∧ va = base + BitVec.ofNat 64 j

/-- **OPEN (C2, contract → card).** The contract's system facts and the card window's range facts
give the card's entry facts and residency. -/
def cardEntryS_of_contract_claim : Prop :=
  ∀ (base pa pb : BitVec 64) (s : State), SysCfgR s → SysCfgM s →
    RangeOK (cardRd pa pb) (cardRx base) (fun _ => False) s →
    CardEntryS base pa pb s ∧ ResidentX base pa pb s

/-- **OPEN (C2, card → contract, sanity).** `CardEntryS` carries the contract's system facts (no
system fact of the contract is missing from the card's). -/
def sysCfg_of_cardEntryS_claim : Prop :=
  ∀ (base pa pb : BitVec 64) (s : State), CardEntryS base pa pb s → SysCfgR s ∧ SysCfgM s

/-- **OPEN (C2, the card window's sets).** At a 140-byte card image, `cardWin`'s read and fetch
sets at the entry user side are `cardRd` (the entry `x0`, `x1`) and `cardRx` (the card base), and
its write set is empty. -/
def cardWin_sets_claim : Prop :=
  ∀ (b : VA) (P : CertiFFI.Abi.ProgramFacts) (F : VA → Prop) (u : UserSide),
    P.card.len = 140 →
    (cardWin b P F).Rd u = cardRd ((CertiFFI.Card.OS.Standard.abiView u).gpr 0)
      ((CertiFFI.Card.OS.Standard.abiView u).gpr 1) ∧
    (cardWin b P F).Rx u = cardRx (b + BitVec.ofNat 64 P.card.entry) ∧
    (cardWin b P F).Rw u = fun _ => False

end CertiFFI.Programs.Signer.Function.Card.ContractRepack
