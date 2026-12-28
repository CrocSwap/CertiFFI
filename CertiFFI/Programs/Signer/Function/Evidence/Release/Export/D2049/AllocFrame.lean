/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.D2049.SvebKit11
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit14
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FrameNext
/-! Joint witnesses for the instruction-frame route. The CT0 load gives a
backed next word. The W11 add gives the descriptor and VA range facts. -/
open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid rebuildLocs rebuild_agree)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (retryScopePT runScopePT scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.AllocFrame
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export.S3Rebuild CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
set_option autoImplicit false

open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
private theorem raw_of {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State} (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w)
    (hcyc : UserCycle real inv s t) : Agree rebuildLocs (seeReset s).regs t.regs := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
    s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  exact rebuild_agree IsaWitness.Export.S4.s4_fetchInstr B.H B.hcs B.hWR B.hRS
    (runScopePT B.H B.hRS) (retryScopePT B.H B.hRT) B.hfetch hav B.hK B.hP hcyc

theorem w_rebuild :
    ∀ {real : Type} [Sail.SailReal real] [Sail.SailReal.Laws real],
      ∃ (inv : InventoryWitnesses) (s t : State) (c : Translate.Cfg)
        (acc : ArmFull.AccessDescriptor) (w : BitVec 32) (sF : State) (b0 b1 b2 b3 : BitVec 8),
        Start real inv s c acc w sF ∧ Agree rebuildLocs (seeReset s).regs t.regs ∧
        UserCycle real inv s t ∧ DataMemoryBacked (seeReset t) ∧
        NextWordFacts inv (seeReset t) b0 b1 b2 b3 := by
  intro real _ _
  obtain ⟨inv, s, t, c, acc, w, sF, b0, b1, b2, b3, B, hav, hc, db, N⟩ :=
    SvebKit14.w_s3Rebuild (real := real)
  exact ⟨inv, s, t, c, acc, w, sF, b0, b1, b2, b3, B, raw_of B hav hc, hc, db, N⟩

theorem w_kept :
    ∀ {real : Type} [Sail.SailReal real] [Sail.SailReal.Laws real],
      ∃ (inv : InventoryWitnesses) (s t : State) (c : Translate.Cfg)
        (acc : ArmFull.AccessDescriptor) (w : BitVec 32) (sF : State),
        Start real inv s c acc w sF ∧ Agree rebuildLocs (seeReset s).regs t.regs ∧
        UserCycle real inv s t := by
  intro real _ _
  obtain ⟨inv, s, t, c, acc, w, sF, -, -, -, -, B, raw, hc, -⟩ := w_rebuild (real := real)
  exact ⟨inv, s, t, c, acc, w, sF, B, raw, hc⟩

theorem w_hcfg :
    ∀ {real : Type} [Sail.SailReal real] [Sail.SailReal.Laws real],
      Exists fun [IsaWitness.ModelIface.ModelFacts.ForArch] =>
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts ∧
      IsaWitness.ModelIface.Step.S3ExecChain.Facts ∧
      IsaWitness.ModelIface.Step.S3MemHelpers.Facts ∧
      IsaWitness.ModelIface.Arch.S3Straddle.Facts ∧
      ∃ (inv : InventoryWitnesses) (s t : State) (c : Translate.Cfg)
        (acc : ArmFull.AccessDescriptor) (w : BitVec 32) (sF : State),
        Start real inv s c acc w sF ∧ Agree rebuildLocs (seeReset s).regs t.regs ∧
        UserCycle real inv s t ∧ c.oaBits < 56 ∧
        (seeReset t).regs._PC.getLsbD 55 = (seeReset s).regs._PC.getLsbD 55 ∧
        ∀ a ∈ (Translate.translate c (Translate.memOf (seeReset t)) fetchAccess
          (seeReset t).regs._PC).reads, ∀ i < 8,
          ((seeReset t).mem.get? (a + i)).isSome ∧ Translate.isMMIO (a + i) = false := by
  intro real _ _
  obtain ⟨fa, tf, ec, mh, st, inv, s, t, c, acc, w, sF, B, hav, hc, oa, rng, desc⟩ :=
    CertiFFI.Card.Rules.Release.Export.D2049.SvebKit11.w_hcfg_next (real := real)
  exact ⟨fa, tf, ec, mh, st, inv, s, t, c, acc, w, sF, B, raw_of B hav hc, hc, oa, rng, desc⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.AllocFrame
