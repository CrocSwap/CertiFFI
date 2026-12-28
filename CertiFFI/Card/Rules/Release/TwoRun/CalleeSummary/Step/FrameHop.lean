/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.StView
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.S3RebuildFromFrame
/-! Data backing and translation hops from the exact frame of an executed instruction. -/
open IsaWitness.Release.Export.S3Rebuild (see_rebuildLocs)
open IsaWitness.Release.Export.S3RebuildCfg (cfgAt_of_agree rebuildLocs rebuildLocs_reach tc_sub)
open IsaWitness.Release.Export.S3RebuildMem (dataBacked_of_taken littleEndian_of_agree)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp agree_seeReset)
open IsaWitness.Release.Export.S3Rebuild (Start)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open ArmFull ArmFull.Functions IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.ModelIface.Model
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.KitMem IsaWitness.Release.Export
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
set_option autoImplicit false

open CertiFFI.Card.Rules.Release.Export.S3RebuildMem

theorem hops_of_frame {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State} (B : Start real inv s c acc w sF)
    (hraw : Agree rebuildLocs (seeReset s).regs t.regs)
    (hcyc : UserCycle real inv s t) :
    DataMemoryBacked (seeReset t) ∧ ∃ sX, Hop (seeReset s) sX ∧ Hop sX (seeReset t) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
    s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  have hAg := agree_comp hraw (agree_seeReset see_rebuildLocs t)
  obtain ⟨hK, -⟩ := IsaWitness.Release.Export.S3RebuildFromFrame.kept B hraw hcyc
  have hle : ∀ k : AccessType, runVal (BigEndian k) (seeReset t) = some false :=
    littleEndian_of_agree hAg
      ⟨B.H.ready.el0, B.H.ready.aarch64, B.H.ready.noAArch32Above, B.H.ready.aa64el0⟩
      ⟨hK.ready.el0, hK.ready.aarch64, hK.ready.noAArch32Above, hK.ready.aa64el0⟩
      B.H.hdataBacked.littleEndian
  obtain ⟨hrun, hout, hnoexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnoexc cls)
  | instr w' sFetch sX sExec sMid d cs hform _ hexec hmid hend _ =>
    obtain ⟨sF', drawn, hreach⟩ := hexec
    have hFH := fetchHyp_of_s3 B.H
    have hW : ExecW sX sMid := by
      rcases hmid with h | ⟨h, hel⟩
      · exact (instrOk_phases B.H B.hcs B.hWR B.hRS hrun hreach hform h).1
      · exact (instrTaken_phases B.H B.hcs B.hWR B.hRS hrun hreach hform h hel).1
    have aX : Agree ArchFacts.translationControlLocs (seeReset s).regs sX.regs :=
      reachExec_agree (fun l hl => rebuildLocs_reach l (tc_sub l hl))
        IsaWitness.Export.S4.s4_fetchInstr hFH hreach
    have hcfg : ∀ va, cfgAt (seeReset t) va = cfgAt sX va := fun va =>
      (cfgAt_of_agree hAg va).trans
        (IsaWitness.Export.C2.cfgAtControlLocal (seeReset s) sX va aX).symm
    obtain ⟨ti, cfg, -⟩ := IsaWitness.Std.SveV1.fetchTaken IsaWitness.Export.C2.cfgAtControlLocal
      IsaWitness.Export.S4.s4_fetchInstr (IsaWitness.Release.Export.SvebM1b.reachFetchHyp B.H) hreach
    have hTI : TakenInv sX (seeReset t) :=
      takenInv_congr' hend.memPreserved hend.tagsPreserved hW.2.2.2.2.2
    have hBX := (IsaWitness.Std.SveV1.sveFetchFrame hFH hreach B.H.memCfg).2.1
    exact ⟨dataBacked_of_taken hBX hcfg hTI hle, sX, ⟨ti, cfg⟩, hTI, hcfg⟩

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
