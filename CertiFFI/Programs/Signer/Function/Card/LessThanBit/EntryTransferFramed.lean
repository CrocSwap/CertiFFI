/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferFetch
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferCycle
public import CertiFFI.Card.Rules.Release.Export.SvebCycleTaken
public import CertiFFI.Card.Rules.Release.Export.SvebLeafFlags
public import CertiFFI.Card.Rules.Release.Export.SvebCycleFrame
public import CertiFFI.Card.Rules.Release.Export.SvebViewKeep
public import CertiFFI.Card.Rules.Release.Export.CardJoinKit

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open CertiFFI.Card.Rules.Release.Export
open S3Rebuild S3RebuildCfg CycleKeepsUserSplitPL CycleKeepsUserSplitPT SveV1Closed
set_option autoImplicit false
attribute [local instance] step_StepFacts modelFacts_ForArch arch_ArchFacts_Translate_PropsWalk

private theorem tlb_off {u : State} (ram : DataMemoryBacked (seeReset u)) :
    Register.__tlb_enabled.get u.regs = false := by
  obtain ⟨c, cfg⟩ := Option.isSome_iff_exists.mp (ram.cfg 0)
  cases h : Register.__tlb_enabled.get u.regs with
  | false => rfl
  | true =>
    have on : (seeReset u).regs.bank_Bool .__tlb_enabled = true := h
    unfold Translate.cfgAt at cfg
    simp [on, Translate.need] at cfg

private theorem fetch_reset (s : State) (x : BitVec 64) :
    Translate.el0FetchPA? (seeReset s) x = Translate.el0FetchPA? s x := by
  have mem : Translate.memOf (seeReset s) = Translate.memOf s := rfl
  simp only [Translate.el0FetchPA?, IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset, mem]

/-- B3 to B2 across the actual framed user cycle. Rebuild the entire
system conjunction and carry every code fetch through both memory updates.
The two leaf proofs use successful operand reads at the pre-action state. -/
theorem after_frame {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State} {base pa pb : BitVec 64}
    (prior : CardEntryS base pa pb s) (resident : ResidentX base pa pb s)
    (start : Start real inv s c acc w sF)
    (avoid : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w)
    (step : UserCycle real inv s t) :
    CardEntryS base pa pb t ∧
      ∀ j < 140, (Translate.el0FetchPA? t (base + BitVec.ofNat 64 j)).isSome := by
  obtain ⟨chip, os, run, scope, emu, user⟩ := S3EntryOfFrame.entry_of_frame start avoid step
  obtain ⟨mid, first, cfg, second, both⟩ := SvebCycleTaken.cycle_taken start avoid step
  have last : ∀ x, Translate.cfgAt (seeReset t) x = Translate.cfgAt mid x :=
    fun x => (both x).trans (cfg x).symm
  have rdd := SvebViewKeep.readDesc_of_taken second last
    (SvebViewKeep.readDesc_of_taken first cfg prior.rdd)
  have leaf (x : BitVec 64) (hx : InFc base pa pb x)
      (ok : (Translate.el0ReadByte? (seeReset s) x).isSome →
        IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) x) :
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset t) x :=
    SvebLeafFlags.normalLeaf_of_taken second last (SvebLeafFlags.normalLeaf_of_taken first cfg
      (ok (by rw [SvebM1b.el0_seeReset]; exact resident.1 x hx)))
  have host : HostCfg (seeReset t) := by
    obtain ⟨_, hc⟩ := Option.isSome_iff_exists.mp (prior.os.dataBacked.cfg 0)
    obtain ⟨reg, hcr, scr⟩ := CardJoinKit.host_of_rebuildAgree hc (next_agree start avoid step)
    refine ⟨reg.trans prior.host.1, ?_, ?_⟩
    · change ArmFull.Functions._get_HCR_EL2_Type_TGE ((seeReset t).regs.bank_BitVec_64 .HCR_EL2) = _
      rw [hcr]
      exact prior.host.2.1
    · change ArmFull.Functions._get_SCR_EL3_Type_IRQ ((seeReset t).regs.bank_BitVec_64 .SCR_EL3) = _
      rw [scr]
      exact prior.host.2.2
  have feat := TwoRunCycleKeep.feat_keep start avoid step
  obtain ⟨_, pending, enc⟩ := after_cycle start avoid step
  refine ⟨⟨rdd, fun i hi _ => leaf _ (.inr ⟨i, hi, .inl rfl⟩) (prior.leafA i hi),
    fun i hi _ => leaf _ (.inr ⟨i, hi, .inr rfl⟩) (prior.leafB i hi),
    walks_of_ram os.dataBacked base, host, chip, os, run, scope, emu, user,
    cfg_of_entry chip os run, pending, ?_, ?_, tlb_off os.dataBacked, enc⟩, ?_⟩
  · simpa only [feat] using prior.feat
  · simpa only [feat] using prior.featOff
  · intro j hj
    rw [← fetch_reset]
    exact SvebCycleTaken.fetchPA_of_taken second last (SvebCycleTaken.fetchPA_of_taken first cfg
      (by rw [fetch_reset]; exact resident.2 j hj))

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
