/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.UserReadRegs
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferFetch
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferCycle
public import CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf
public import CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.RetBT
public import CertiFFI.Card.Rules.Release.Export.SvebViewKeep
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FrameQuiet

open IsaWitness.Release.Export.S3Rebuild (next_agree)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
open IsaWitness.Release.Export.SveV1Closed (arch_ArchFacts_Translate_PropsWalk modelFacts_ForArch step_StepFacts)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open CertiFFI.Card.Interrupt.Entry (HostCfg)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open CertiFFI.Card.Rules.Release.Export
open S3Rebuild S3RebuildCfg CycleKeepsUserSplitPL CycleKeepsUserSplitPT IsaWitness.Release.Export.SveV1Closed
set_option autoImplicit false
attribute [local instance] step_StepFacts modelFacts_ForArch arch_ArchFacts_Translate_PropsWalk

theorem tlb_off {u : State} (ram : DataMemoryBacked (seeReset u)) :
    Register.__tlb_enabled.get u.regs = false := by
  obtain ⟨c, cfg⟩ := Option.isSome_iff_exists.mp (ram.cfg 0)
  cases h : Register.__tlb_enabled.get u.regs with
  | false => rfl
  | true =>
    have on : (seeReset u).regs.bank_Bool .__tlb_enabled = true := h
    unfold Translate.cfgAt at cfg
    simp [on, Translate.need] at cfg

theorem fetch_reset (s : State) (x : BitVec 64) :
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
  obtain ⟨mid, first, cfg, second, both⟩ := IsaWitness.Release.Export.SvebCycleTaken.cycle_taken start avoid step
  have last : ∀ x, Translate.cfgAt (seeReset t) x = Translate.cfgAt mid x :=
    fun x => (both x).trans (cfg x).symm
  have rdd := SvebViewKeep.readDesc_of_taken second last
    (SvebViewKeep.readDesc_of_taken first cfg prior.rdd)
  have leaf (x : BitVec 64) (hx : InFc base pa pb x)
      (ok : (Translate.el0ReadByte? (seeReset s) x).isSome →
        IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) x) :
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset t) x :=
    IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_of_taken second last (IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_of_taken first cfg
      (ok (by rw [IsaWitness.Release.Export.SvebM1b.el0_seeReset]; exact resident.1 x hx)))
  have host : HostCfg (seeReset t) := by
    obtain ⟨_, hc⟩ := Option.isSome_iff_exists.mp (prior.os.dataBacked.cfg 0)
    obtain ⟨reg, hcr, scr⟩ := IsaWitness.Release.Export.CardJoinKit.host_of_rebuildAgree hc (next_agree start avoid step)
    refine ⟨reg.trans prior.host.1, ?_, ?_⟩
    · change ArmFull.Functions._get_HCR_EL2_Type_TGE ((seeReset t).regs.bank_BitVec_64 .HCR_EL2) = _
      rw [hcr]
      exact prior.host.2.1
    · change ArmFull.Functions._get_SCR_EL3_Type_IRQ ((seeReset t).regs.bank_BitVec_64 .SCR_EL3) = _
      rw [scr]
      exact prior.host.2.2
  have feat := IsaWitness.Release.Export.TwoRunCycleKeep.feat_keep start avoid step
  obtain ⟨_, pending, enc⟩ := after_cycle start avoid step
  refine ⟨⟨rdd, fun i hi _ => leaf _ (.inr ⟨i, hi, .inl rfl⟩) (prior.leafA i hi),
    fun i hi _ => leaf _ (.inr ⟨i, hi, .inr rfl⟩) (prior.leafB i hi),
    walks_of_ram os.dataBacked base, host, chip, os, run, scope, emu, user,
    cfg_of_entry chip os run, pending, ?_, ?_, tlb_off os.dataBacked, enc⟩, ?_⟩
  · simpa only [feat] using prior.feat
  · simpa only [feat] using prior.featOff
  · intro j hj
    rw [← fetch_reset]
    exact IsaWitness.Release.Export.SvebCycleTaken.fetchPA_of_taken second last (IsaWitness.Release.Export.SvebCycleTaken.fetchPA_of_taken first cfg
      (by rw [fetch_reset]; exact resident.2 j hj))

open IsaWitness.Std.Translate

/-- Successful aligned translation plus current data backing implies a
non-MMIO byte even after the optional leaf update. -/
private theorem read_present {s : State} {x : BitVec 64} {c : Translate.Cfg}
    (ram : DataMemoryBacked s) (cfg : cfgAt s x = some c)
    (ok : (okResult (translate c (memOf s) ⟨false, true, false, true⟩ x)).isSome) :
    (el0ReadByte? s x).isSome := by
  obtain ⟨⟨p, u⟩, result⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨attrs, ng, gp, one⟩ := IsaWitness.Cycle.Proof.User.Translation.okResult_some result
  have page := (ram.pageBacked x c cfg ⟨false, true, false, true⟩ rfl
    ⟨.ok p attrs ng gp, u⟩ (by rw [one]; exact List.mem_singleton_self _) p attrs ng gp rfl).2
  have byte := page (p % 4096) (Nat.mod_lt _ (by decide))
  rw [show pageBase p + p % 4096 = p by unfold pageBase; omega] at byte
  have present := IsaWitness.Std.Mem.Store.applyUpdate_isSome c.ee s.mem u p byte.1
  simpa [el0ReadByte?, cfg, result, byte.2, Translate.need] using present

/-- Both parts of the successor window condition. Only read availability
is asserted. Stores may change byte values. -/
theorem after_frame_resident {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State} {base pa pb : BitVec 64}
    (prior : CardEntryS base pa pb s) (resident : ResidentX base pa pb s)
    (start : Start real inv s c acc w sF)
    (avoid : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w)
    (step : UserCycle real inv s t) :
    CardEntryS base pa pb t ∧ ResidentX base pa pb t := by
  obtain ⟨entry, fetch⟩ := after_frame prior resident start avoid step
  obtain ⟨mid, first, cfg, second, both⟩ := IsaWitness.Release.Export.SvebCycleTaken.cycle_taken start avoid step
  refine ⟨entry, ?_, fetch⟩
  intro x hx
  have read := resident.1 x hx
  rw [← IsaWitness.Release.Export.SvebM1b.el0_seeReset] at read ⊢
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (prior.os.dataBacked.cfg x)
  have ok : (okResult (translate q (memOf (seeReset s)) ⟨false, true, false, true⟩ x)).isSome := by
    cases h : okResult (translate q (memOf (seeReset s)) ⟨false, true, false, true⟩ x) with
    | none => simp [el0ReadByte?, hq, h] at read
    | some => rfl
  exact read_present entry.os.dataBacked ((both x).trans hq)
    (IsaWitness.Release.Export.SvebCycleTaken.data_ok_of_taken second ((cfg x).trans hq)
      (IsaWitness.Release.Export.SvebCycleTaken.data_ok_of_taken first hq ok))

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
