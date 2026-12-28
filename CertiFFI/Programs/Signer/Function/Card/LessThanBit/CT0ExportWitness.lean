module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Step
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Run
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WF
public import CertiFFI.Card.Walk.Table
public import CertiFFI.Card.Rules.Release.Export.TwoRunLdpScope
public import CertiFFI.Card.Walk.Table

/-! # CT0 export instances at the card's first cycle (D2122 D2049)

Each D2122 export used by CT0 (X1 `cycle_keeps_outside`, X2 `regime_keep`/`feat_keep`/`enc_a64`,
X4 `ldpScope_of_ready`, X4b `machineScope_of_ready`) applied with EVERY binder instantiated at the
card's real witness: the first cycle `stK k → t` of the CT0 run (word 0, an LDP), with the card
invariant at both ends (`inv0_stK`, `step_coreM'`), `hav` from the card's census (`Hav`, `Cen`),
`hct` from the invariant at word 1, and the LDP's read at `pb + 8 = 0x48`. Closed over the class
binders in `CT0Close`.
-/

open IsaWitness.Release.Export.S3RebuildCfg (avoidLocs_sub rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open IsaWitness.Std.Release IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK regsK secK)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK regsK secK)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Entry (limbA limbB)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs (walkLocs walkLocs_reach walkLocs_end)
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0ExportWitness
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Run CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Step
set_option autoImplicit false

section W
open IsaWitness.ModelIface.Arch.ArchFacts
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [Translate.Internal.Facts.Facts]
  [Translate.Internal.PropsWalk.Facts]
  [Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [Translate.Internal.L2.TopAddr.Facts]
  [Translate.Internal.L2.TopFull.Facts]
  [Translate.Internal.L2.TopFrame.Facts]
  [Translate.Internal.WpDet.Facts]
  [Translate.Internal.L2.Loop.Facts]
  [Translate.Internal.L2.Pre.Facts]
  [Translate.Internal.L2.AFDB.Facts]
  [Translate.Internal.L2.Igp.Facts]
  [Translate.Internal.L2.S1Top.Facts]
  [Translate.Internal.L2.Tail.Facts]
  [Fetch.FetchTransport.Facts]
  [Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [Exception.Internal.RestoreAlg.Facts]
  [Exception.Internal.RestoreCompose.Facts]
  [Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real]

include I hI

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 40000 in
/-- **D2049 for X1, X2a-c, X4, X4b at CT0's first cycle.** -/
theorem ct0_exports_nonvacuous (k : Bool) :
    ∃ t, UserCycle real Words.invNoLs64 (stK k) t ∧
      Agree CT0CenLocs.walkLocs (seeReset (stK k)).regs t.regs ∧
      Translate.runVal (TranslationRegime EL0) t =
        Translate.runVal (TranslationRegime EL0) (stK k) ∧
      (∀ f, featureAt t.regs f = featureAt (stK k).regs f) ∧
      t.regs.«__ThisInstrEnc» = .__A64 ∧
      IsaWitness.Release.TwoRun.LdpScope.LdpScope (fun p => ¬ secK p) 0x48#64 (seeReset (stK k)) ∧
      ∀ (D : AccessDescriptor), IsaWitness.Release.Export.ReadReadyView.MachineScope
        (seeReset (stK k))
        (Mem.accGPR0 .MemOp_LOAD false false true D (seeReset (stK k)).regs) := by
  have h0 := inv0_stK I hI CT0WF.cfgAtControlLocal CT0WF.s4_fetchInstr CT0WF.primNoSee
    (CT0WF.canon_seeClean I hI) (CT0WF.canon_drawsSafe I hI real) k
  have hpc : (stK k).regs._PC = 0x80#64 := CT0WF.pc
  obtain ⟨u, hc⟩ := Progress.progress I hI Words.invNoLs64 (limbA k) 0 0 0 (limbB k) 0 0 0
    (track (stK k).regs.gpr) 0x80#64 (track (stK k).regs.gpr).x30
    (Final (limbA k) 0 0 0 (limbB k) 0 0 0 (track (stK k).regs.gpr)) CT0WF.s4_fetchInstr
    (x30_out k) 0x80#64 (stK k) ⟨0, by decide, rfl⟩ hpc (Or.inl ⟨0, by decide, rfl, h0.1⟩)
    CT0WF.quiet
  obtain ⟨-, ⟨hI1, -⟩, -, -⟩ := step_coreM' I hI CT0WF.cfgAtControlLocal CT0WF.s4_fetchInstr
    CT0WF.primNoSee (CT0WF.canon_seeClean I hI) (CT0WF.canon_drawsSafe I hI real)
    (limbA k) 0 0 0 (limbB k) 0 0 0 0x80#64 (track (stK k).regs.gpr) CT0Entry.r0K
    (x30_out k) (x30_low k) 0 (by decide) (stK k) u h0 hpc
    (walkBaseM_of (CT0Entry.walkBase_stK k)) CT0WF.quiet hc
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI Words.invNoLs64 (limbA k) 0 0 0 (limbB k) 0 0 0
    0 (stK k) h0.1.2
  have hav0 : FormAvoidsOkPL @scallPT userPcall Words.invNoLs64 rebuildAvoid (words 0) :=
    IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop
      (Words.formAvoidsOkPL_sub Words.invNoLs64_sub (Hav.hav_all 0 (by decide)))
  have hct : ∃ c2, Translate.cfgAt (seeReset u) (seeReset u).regs._PC = some c2 := by
    obtain ⟨c1, acc1, H1, -⟩ := hI1.2
    rcases H1.tr with ⟨hs⟩ | ⟨_, _, hs⟩ <;> exact ⟨c1, hs.cfg⟩
  obtain ⟨c0, acc0, H0, -⟩ := h0.1.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hFR0, -, -⟩ := CT0Entry.scope_stK k
  have hFR := IsaWitness.Release.Export.TwoRunRegAgree.fetchReady_seeReset hFR0
  have hT : (seeReset (stK k)).regs.«__ThisInstrEnc» ≠ .__T16 := by
    rw [CT0WF.seeReset_stK k]; exact (ldpEnv_stK k).2.2
  have hAcc := (IsaWitness.Release.Export.TwoRunLdpScope.ldpScope_of_ready hFR H0 hT 0x48#64
    (by decide) (by decide)).2.1
  refine ⟨u, hc, ?_, IsaWitness.Release.Export.TwoRunCycleKeep.regime_keep B hav0 hc hct,
    IsaWitness.Release.Export.TwoRunCycleKeep.feat_keep B hav0 hc,
    IsaWitness.Release.Export.TwoRunCycleKeep.enc_a64 B hav0 hc,
    IsaWitness.Release.Export.TwoRunLdpScope.ldpScope_of_ready hFR H0 hT 0x48#64
      (by decide) (by decide),
    fun D => IsaWitness.Release.Export.TwoRunLdpScope.machineScope_of_ready hFR true D _ hAcc⟩
  exact IsaWitness.Release.Export.TwoRunCycleKeep.cycle_keeps_outside
    (als := rebuildAvoid ++ btLocs ++ CT0CenLocs.walkLocs) _root_.CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs.walkLocs_reach _root_.CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs.walkLocs_end B
    (fun l hl => List.mem_append_left (btLocs ++ CT0CenLocs.walkLocs) (avoidLocs_sub l hl))
    (fun l hl => List.mem_append_right rebuildAvoid (List.mem_append_right btLocs hl))
    (Words.formAvoidsOkPL_sub Words.invNoLs64_sub (Cen.cen_all 0 (by decide))) hc

end W

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0ExportWitness
