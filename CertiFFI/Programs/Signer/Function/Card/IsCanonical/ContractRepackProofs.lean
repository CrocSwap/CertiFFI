/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.IsCanonical.ContractRepack
/-!
# CertiFFI.Programs.Signer.Function.Card.IsCanonical.ContractRepackProofs (row V)

`iscSys_of_contract` (to `iscSysW`), of its claim's type (the isCanonical form of
`cardEntryS_of_contract`).
-/
public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.IsCanonical
open IsaWitness.Std IsaWitness.Std.UserView OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Deploy

/-- **Row V, contract → isCanonical.** -/
theorem iscSys_of_contract : iscSys_of_contract_claim := by
  intro A base e s hR hM hO
  refine ⟨⟨⟨hM.rdd, fun i hi h => hO.leaf _ (.inl ⟨8 + i, by omega, ?_⟩) h,
    fun j hj c hc => hO.walks _ ⟨4 * j, by omega, rfl⟩ c hc, hR.host, hR.chip,
    ⟨hR.software, hR.debugOff, hR.catchQuiet, hR.cycleReady, hR.syncCfg, hM.memCfg,
      hR.pmuUserOff, hR.noStep, hM.dataBacked⟩,
    hR.run, hR.cfgScope, hR.emu, hR.user, hR.cfg0, hR.btypeNext, hR.feat⟩,
    fun j hj => hO.read _ (.inl ⟨j, hj, rfl⟩), fun j hj => hO.fetch _ ⟨j, hj, rfl⟩⟩,
    fun j hj => hO.write _ ⟨j, hj, rfl⟩⟩
  rw [BitVec.ofNat_add, BitVec.add_assoc]
  rfl

end CertiFFI.Programs.Signer.Function.Card.IsCanonical
