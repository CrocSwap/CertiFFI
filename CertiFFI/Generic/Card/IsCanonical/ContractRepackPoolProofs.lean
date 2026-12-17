/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.IsCanonical.ContractRepackPool
public import CertiFFI.Generic.Card.IsCanonical.ContractRepackProofs
/-!
# CertiFFI.Generic.Card.IsCanonical.ContractRepackPoolProofs (row V, route b2)

`iscSysP_of_contract`, of its claim's type, from `iscSys_of_contract` at the frame-only write set
(`RangeOK` is antitone in the write set) and `RangeOK.write` on the pool.
-/
public section
set_option autoImplicit false

namespace CertiFFI.Generic.Card.IsCanonical
open IsaWitness.Std OSWitness.Machine
open CertiFFI.Generic.Deploy

/-- `RangeOK` keeps for a smaller write set. -/
theorem rangeOK_rw_mono {Rd Rx Rw Rw' : VA → Prop} {s : State} (hsub : ∀ va, Rw' va → Rw va)
    (h : RangeOK Rd Rx Rw s) : RangeOK Rd Rx Rw' s :=
  ⟨fun va hva => h.leaf va (hva.imp_right (Or.imp_right (hsub va))), h.walks,
    fun va hva => h.read va (hva.imp_right (Or.imp_right (hsub va))), h.fetch,
    fun va hva => h.write va (hsub va hva)⟩

/-- **Row V b2, contract → isCanonical with a pool.** -/
theorem iscSysP_of_contract : iscSysP_of_contract_claim := by
  intro A base Pool e s hR hM hO
  exact ⟨iscSys_of_contract base e s hR hM (rangeOK_rw_mono (fun _ h => .inl h) hO),
    fun va hva => hO.write va (.inr hva)⟩

end CertiFFI.Generic.Card.IsCanonical
