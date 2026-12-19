/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.ContractRepack
/-!
# CertiFFI.Programs.Signer.Function.Card.ContractRepackProofs

Contract phase C2: the three repack claims of `ContractRepack`, proved (each theorem has its
claim's type).
-/
public section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.ContractRepack
open IsaWitness.Std IsaWitness.Std.UserView OSWitness.Machine OSWitness.Contract
open IsaWitness.Std.Cycle IsaWitness.ModelIface.Model
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Deploy

/-- The system fields require normal leaves only for the operand
reads. Fetch success and data residency are checked separately. -/
theorem cardEntryS_of_fields {base pa pb : BitVec 64} {s : State}
    (hR : SysCfgR s) (hM : SysCfgM s)
    (leaf : ∀ va, cardRd pa pb va → (Translate.el0ReadByte? (seeReset s) va).isSome →
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) va)
    (walks : FetchBacked base (seeReset s)) : CardEntryS base pa pb s :=
  ⟨hM.rdd, fun i hi h => leaf _ ⟨i, hi, .inl rfl⟩ h,
    fun i hi h => leaf _ ⟨i, hi, .inr rfl⟩ h, walks, hR.host, hR.chip,
    ⟨hR.software, hR.debugOff, hR.catchQuiet, hR.cycleReady, hR.syncCfg, hM.memCfg,
      hR.pmuUserOff, hR.noStep, hM.dataBacked⟩,
    hR.run, hR.cfgScope, hR.emu, hR.user, hR.cfg0, hR.btypeNext, hR.feat, hR.featOff, hR.tlb,
    hR.a64⟩

/-- **C2 (contract → card).** -/
theorem cardEntryS_of_contract : cardEntryS_of_contract_claim := by
  intro base pa pb s hR hM hO
  refine ⟨cardEntryS_of_fields hR hM (fun v hv => hO.leaf v (.inl hv))
    (fun j hj c hc => hO.walks _ ⟨4 * j, by omega, rfl⟩ c hc), ?_, ?_⟩
  · rintro va (h | h)
    · exact hO.read va (.inr (.inl h))
    · exact hO.read va (.inl h)
  · intro j hj
    exact hO.fetch _ ⟨j, hj, rfl⟩

/-- **C2 (card → contract, sanity).** -/
theorem sysCfg_of_cardEntryS : sysCfg_of_cardEntryS_claim := by
  intro base pa pb s h
  exact ⟨⟨h.host, h.chip, h.os.software, h.os.debugOff, h.os.catchQuiet, h.os.cycleReady,
    h.os.syncCfg, h.os.pmuUserOff, h.os.noStep, h.run, h.cfgScope, h.emu, h.user, h.cfg0,
    h.btypeNext, h.feat, h.featOff, h.tlb, h.a64⟩, ⟨h.rdd, h.os.memCfg, h.os.dataBacked⟩⟩

/-- **C2 (the card window's sets).** -/
theorem cardWin_sets : cardWin_sets_claim := by
  intro b P F u h140
  refine ⟨rfl, ?_, rfl⟩
  funext va
  simp only [cardWin, cardRx, h140, BitVec.ofNat_add, BitVec.add_assoc]

end CertiFFI.Programs.Signer.Function.Card.ContractRepack
