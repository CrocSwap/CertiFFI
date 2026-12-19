/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.IsCanonical.ContractRepackPool
public import CertiFFI.Programs.Signer.Function.Card.IsCanonical.ContractRepackProofs
/-!
# CertiFFI.Programs.Signer.Function.Card.IsCanonical.ContractRepackPoolProofs (row V, route b2)

`iscSysP_of_contract`, of its claim's type: `iscSys` from `RangeOK`'s read, fetch and leaf facts
(as `iscSys_of_contract`, for any write set), and `RangeOK.write` on the scratch and `Pool`.
-/
public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.IsCanonical
open IsaWitness.Std OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Deploy

/-- `RangeOK` keeps for a smaller write set. -/
theorem rangeOK_rw_mono {Rd Rx Rw Rw' : VA → Prop} {s : State} (hsub : ∀ va, Rw' va → Rw va)
    (h : RangeOK Rd Rx Rw s) : RangeOK Rd Rx Rw' s :=
  ⟨fun va hva => h.leaf va (hva.imp_right (Or.imp_right (hsub va))), h.walks,
    fun va hva => h.read va (hva.imp_right (Or.imp_right (hsub va))), h.fetch,
    fun va hva => h.write va (hsub va hva)⟩

/-- `iscSys` from the contract's facts and `RangeOK` at any write set. -/
theorem iscSys_of_rangeOK {A : Type} (base : BitVec 64) (e : IscE A) (s : State) {Rw : VA → Prop}
    (hR : SysCfgR s) (hM : SysCfgM s) (hO : RangeOK (iscRd e.pa) (iscRx base) Rw s) :
    iscSys base e s := by
  refine ⟨⟨hM.rdd, fun i hi h => hO.leaf _ (.inl ⟨8 + i, by omega, ?_⟩) h,
    fun j hj c hc => hO.walks _ ⟨4 * j, by omega, rfl⟩ c hc, hR.host, hR.chip,
    ⟨hR.software, hR.debugOff, hR.catchQuiet, hR.cycleReady, hR.syncCfg, hM.memCfg,
      hR.pmuUserOff, hR.noStep, hM.dataBacked⟩,
    hR.run, hR.cfgScope, hR.emu, hR.user, hR.cfg0, hR.btypeNext, hR.feat⟩,
    fun j hj => hO.read _ (.inl ⟨j, hj, rfl⟩), fun j hj => hO.fetch _ ⟨j, hj, rfl⟩⟩
  rw [BitVec.ofNat_add, BitVec.add_assoc]
  rfl

/-- **Row V b2, contract → isCanonical with the callee tree's data.** -/
theorem iscSysP_of_contract : iscSysP_of_contract_claim := by
  intro A base depth Pool e s hR hM hO
  exact ⟨iscSys_of_rangeOK base e s hR hM hO, fun va hva => hO.write va hva⟩

end CertiFFI.Programs.Signer.Function.Card.IsCanonical
