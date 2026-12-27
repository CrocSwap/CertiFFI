/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3Pac.Body
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.C2
public import CertiFFI.Card.Bridge.Release.Instruction.Translation.TreeDisjoint
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import IsaWitness.Base.Tools.InputDecide
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.Release.Export.WalkCongr
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3Pac.Prefix
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.Leak.Walk.Regime
public import CertiFFI.Card.Walk.OpStepNop
public import IsaWitness.Release.Export.UserSveReached
public import IsaWitness.ModelIface.Step.Export.UserPacFail
public import OSWitness.Standard.V1CallLinuxDefs
public import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
public import IsaWitness.ModelIface.Step.Export.Pac.Call

/-! One cycle of an instruction that writes only X30 and scratch registers. -/
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp agree_nRW agree_seeReset seeSet_restore)
open IsaWitness.Release.Export.S3Rebuild (Start)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full reachFetchHyp reach_regs)
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## The two instructions -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Pac
open CertiFFI.Card.Walk
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Cycle.Proof.S3V2
open IsaWitness.Std.TwoRun
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open CertiFFI.Card.Rules.Release.Export.CodeFetchView
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Forms.System.Missing11
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.S3RebuildMem
open CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Card.Rules.Release.Export.CardCycle
open CertiFFI.Card.Rules.Release.Export.CardProgress
open CertiFFI.Card.Rules.Release.Export.CardNoRetryG
open CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Walk.Region
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr


/-- The kernel's registers that signing depends on: features, switches, traps, top-byte rule, key A. -/
def kernelLocs : List Loc := [.field .FeatureImpl, .bBitVec_64 .SCTLR_EL1, .bBitVec_64 .SCTLR_EL2, .bBitVec_64 .HCR_EL2,
  .bBitVec_64 .SCR_EL3, .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_64 .APIAKeyHi_EL1, .bBitVec_64 .APIAKeyLo_EL1, .bBitVec_32 .SCR]

/-- What an instruction changes that writes only the link register (and scratch registers of the model). -/
structure Only30 (gpr' : Vector (BitVec 64) 31) (q r : Regs) : Prop where
  pc : r._PC = q._PC
  bt : Register.__BranchTaken.get r = Register.__BranchTaken.get q
  el : r.PSTATE.EL = q.PSTATE.EL
  sp : r.SP_EL0 = q.SP_EL0
  fl : r.PSTATE.N = q.PSTATE.N ∧ r.PSTATE.Z = q.PSTATE.Z ∧ r.PSTATE.C = q.PSTATE.C ∧ r.PSTATE.V = q.PSTATE.V
  vec : ∀ i : Fin 32, (r._Z[i]).extractLsb' 0 128 = (q._Z[i]).extractLsb' 0 128
  ex : ExtraKeptNoDitSsbs q r
  reb : Agree rebuildLocs q r
  ti : Register.__ThisInstr.get r = Register.__ThisInstr.get q
  bn : Register.BTypeNext.get r = Register.BTypeNext.get q
  dit : r.PSTATE.DIT = q.PSTATE.DIT
  ssbs : r.PSTATE.SSBS = q.PSTATE.SSBS
  gpr : r.gpr = gpr'
  ker : Agree kernelLocs q r

/-- Copy of the library's `sysNoMemCycle` (EnvelopeSys.lean), with a relation for the new registers. -/
theorem onlyLinkCycle {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w)
    (ne : w.extractLsb' 12 20 ≠ eretTop)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s))
    (gpr' : Vector (BitVec 64) 31)
    (hno : ∀ sF sX drawn (d : DecodedForm fullInventory) (cs : Case d.witness.spec.Fields) e s1,
      ReachExec (seeReset s) sF sX drawn w → classify fullInventory w = some d → cs ∈ d.witness.spec.cases →
      (cs.prog Rat d.fields).run sX = .error (.User e) s1 → classifyAbove fullInventory (Register.SEE.get s1.regs) w ≠ none)
    (hrun : ∀ sF sX sExec drawn (d : DecodedForm fullInventory) (cs : Case d.witness.spec.Fields),
      ReachExec (seeReset s) sF sX drawn w → ExecForm Rat fullInventory w sX sExec d cs →
      (∃ u, (cs.prog Rat d.fields).run sExec = .ok () u ∧ u.mem = sX.mem ∧ Only30 gpr' sX.regs u.regs) ∨
      (∃ n z, (cs.prog Rat d.fields).run sExec = .error (.User (.Error_See n)) z)) :
    ∃ t, SysPost s t gpr' s.regs.PSTATE.DIT s.regs.PSTATE.SSBS ∧ Agree kernelLocs (seeReset s).regs (seeReset t).regs := by
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Release.missingSysStep_inst
  obtain ⟨c, acc, f, B⟩ := r.start
  have H := B.H
  rw [← canon_eq_full I₀ rfl] at H
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have hIn : InScope (seeReset s) (seeReset s).regs._PC acc c := by cases H.tr <;> assumption
  have al : (seeReset s).regs._PC.toNat % 4 = 0 := by
    change s.regs._PC.toNat % 4 = 0; rw [r.atPC]; exact r.aligned
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset s) :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, al,
      H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, hIn⟩⟩
  obtain ⟨b0, b1, b2, b3, eq, code⟩ := r.code
  have fw : fetchWord? (seeReset s) (seeReset s).regs._PC = some w := by
    change fetchWord? (seeReset s) s.regs._PC = some w
    rw [r.atPC, ← eq]
    exact CertiFFI.Card.Rules.Release.Export.CodeFetchView.fetchWord_of_code code
  have fetchOk := fun s4 drawn (hr : ReachFetch (seeReset s) s4 drawn) =>
    IsaWitness.Cycle.Proof.S3V2.PartFetch.fetch_ok_of_reach H hr fw sc
  have hw0 : ∀ sF sX drawn w', ReachExec (seeReset s) sF sX drawn w' → w' = w := by
    rintro sF sX drawn w' ⟨s4, hRF, hF, -⟩
    obtain ⟨sF', h⟩ := fetchOk s4 drawn hRF
    rw [h] at hF; cases hF; rfl
  have user : Debug.UserCtx (seeReset s) :=
    ⟨H.ready.el0, H.ready.aarch64, H.ready.noAArch32Above, H.ready.securityEncoding,
      H.ready.aa64el0, H.ready.census.pmuCounters⟩
  obtain ⟨req, s1, hd, htpi, -⟩ :=
    quiet_cycleTakePending user (noNmi_of_intCfg H.intCfg) r.quiet
  obtain ⟨t, hrunC, hout, hcase, -⟩ :=
    s3_body_of_notTaken_proved Rat fullInventory (seeReset s) c acc H B.hcs B.hWR B.hRS hd htpi
  have hnoRetry : ¬ NoTargetRetryV2 Rat fullInventory (seeReset s) t := by
    rintro ⟨sF, sX, drawn, w', d, cs, e, s1', e', tE, reach, cl, hc, _, hrun', _, above, _⟩
    have := hw0 sF sX drawn w' reach; subst this
    exact hno sF sX drawn d cs e s1' reach cl hc hrun' above
  have hel : t.regs.PSTATE.EL = 0#2 := by
    rcases hcase with h | ⟨cls, hs⟩ | hr
    · exact h
    · exfalso
      cases hs with
      | fetch _ s4 _ drawn hreach hseg _ _ =>
        obtain ⟨_, hok4⟩ := fetchOk s4 drawn hreach
        rw [hok4] at hseg; cases hseg
      | taken _ sF sX sExec _ drawn w' d cs hexec hform hrun' _ _ =>
        have := hw0 sF sX drawn w' hexec; subst this
        rcases hrun sF sX sExec drawn d cs hexec hform with ⟨_, hok', _⟩ | ⟨_, _, hok'⟩ <;> rw [hok'] at hrun' <;> cases hrun'
      | undefined sF sX sExec _ drawn w' d cs _ hexec hform hrun' kind _ _ =>
        have := hw0 sF sX drawn w' hexec; subst this
        rcases hrun sF sX sExec drawn d cs hexec hform with ⟨_, hok', _⟩ | ⟨_, _, hok'⟩
        · rw [hok'] at hrun'; cases hrun'
        · rw [hok'] at hrun'; cases hrun'; cases kind
    · exact absurd hr hnoRetry
  have hout' : CycleOutcome Rat fullInventory (seeReset s) t := by
    rcases hout with h | h
    · exact h
    · exact absurd h hnoRetry
  have cyc : UserCycle Rat fullInventory s t := userCycle_of_el0 hrunC hout' hel
  have hend := kit_hend_of (w := w) H B.hcs B.hWR B.hRS cyc.1
  have hfw := hfw_of_fetch B.hfetch
  have cyc0 := cyc
  obtain ⟨_, houtC, hnexc, _⟩ := cyc
  cases houtC with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw' : w' = w := hfw w' sFetch hfetch
    subst w'
    obtain ⟨sF, drawn, hre⟩ := hexec
    have ha := hend sX sExec sMid d cs hform ⟨sF, drawn, hre⟩
    rcases hrun sF sX sExec drawn d cs hre hform with ⟨u, hok, hmem, hreg⟩ | ⟨_, _, hok⟩
    · clear hform
      have hmid' : (cs.prog Rat d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'; cases hmid'
      have last := ha hok
      have hproj : projRegs sX = projRegs (seeReset s) := congrArg UserRegsSve.toUserRegs
        (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) hre).2.2.2.2.2.2.2.2
      have hPx : sX.regs.PSTATE = (seeReset s).regs.PSTATE :=
        (reach_regs hS4 H hre).2.2
      obtain ⟨hpcX, hbtX⟩ := IsaWitness.Std.SveV1.reachedPc (reachFetchHyp H) hre
      have hU := userKept_of_endAgree last
      have hX := extraKept_of_endAgree last
      have agT : Agree rebuildLocs (seeReset s).regs t.regs := by
        have a1 := InstrFrame.reachExec_agree rebuildLocs_reach hS4 (reachFetchHyp H) hre
        have a2 : Agree rebuildLocs sX.regs sMid.regs := hreg.reb
        have a3 : Agree rebuildLocs sMid.regs t.regs := fun l hl => last l (rebuildLocs_end l hl) l (by simp)
        exact agree_comp a1 (agree_comp a2 a3)
      have ag : Agree rebuildLocs (seeReset s).regs (seeReset t).regs :=
        agree_comp agT (agree_seeReset see_rebuildLocs t)
      have hbt : t.regs.PSTATE.BTYPE = 0#2 := by
        have a1 : Agree [.field .BTypeNext] (seeReset s).regs sX.regs :=
          InstrFrame.reachExec_agree (by decide) hS4 (reachFetchHyp H) hre
        have bn := congrArg (fun q : Regs => Register.BTypeNext.get q) (a1 _ (List.mem_singleton.mpr rfl))
        simp [Loc.copy, Register.BTypeNext] at bn
        have ti : Register.__ThisInstr.get sMid.regs = w := by
          rw [hreg.ti]
          exact hti_of_s3 hS4 H w sF sX drawn hre
        rw [hendp.btypeUpdate (by rw [ti]; exact ne), hreg.bn]
        exact bn.symm.trans r.next
      have hpc : t.regs._PC = s.regs._PC + 4#64 := by
        have hbtX' : Register.__BranchTaken.get sX.regs = false := hbtX
        rw [hendp.pcAdvance, hreg.bt, hbtX']
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hreg.pc, hpcX]; rfl
      have hgpr : t.regs.gpr = gpr' := by
        rw [gpr_of_endAgree last]
        exact hreg.gpr
      have hsp : t.regs.SP_EL0 = s.regs.SP_EL0 := by
        rw [hU.1, hreg.sp]
        exact (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) hre).2.2.2.1
      have hfl : t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
          t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V := by
        have hf1 := hreg.fl
        refine ⟨hU.2.2.1.trans (hf1.1.trans (congrArg (fun p => p.N) hPx)),
          hU.2.2.2.1.trans (hf1.2.1.trans (congrArg (fun p => p.Z) hPx)),
          hU.2.2.2.2.1.trans (hf1.2.2.1.trans (congrArg (fun p => p.C) hPx)),
          hU.2.2.2.2.2.1.trans (hf1.2.2.2.trans (congrArg (fun p => p.V) hPx))⟩
      have hdit : t.regs.PSTATE.DIT = s.regs.PSTATE.DIT := by
        rw [hX.2.1, hreg.dit]; exact congrArg (fun p => p.DIT) hPx
      have hssbs : t.regs.PSTATE.SSBS = s.regs.PSTATE.SSBS := by
        rw [hX.2.2.1, hreg.ssbs]; exact congrArg (fun p => p.SSBS) hPx
      have hex : ExtraKeptNoDitSsbs s.regs t.regs := by
        have hex0 := extraKept_toNoDitSsbs (extraKept_of_prefix hproj hPx)
        have hex1 := hreg.ex
        exact extraKeptNoDitSsbs_trans (extraKeptNoDitSsbs_trans hex0 hex1) (extraKept_toNoDitSsbs hX)
      have hvec : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128 := by
        intro i
        rw [hU.2.2.2.2.2.2 i, hreg.vec]
        exact congrFun (congrArg UserRegs.vlow hproj) i
      have hfr : ∀ q : BitVec 64, q.getLsbD 55 = false →
          el0ReadByte? t q = el0ReadByte? (seeReset s) q := fun q _ =>
        Step.bytes_of_reach IsaWitness.Export.C2.cfgAtControlLocal hS4 H hre sep
          (hendp.memPreserved.trans hmem)
          (fun q => by rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]; exact cfgAt_of_agree ag q) q
      have agK : Agree kernelLocs (seeReset s).regs (seeReset t).regs := by
        have a1 : Agree kernelLocs (seeReset s).regs sX.regs :=
          InstrFrame.reachExec_agree (by decide +kernel) hS4 (reachFetchHyp H) hre
        have a3 : Agree kernelLocs sMid.regs t.regs := fun l hl =>
          last l ((by decide +kernel : ∀ l ∈ kernelLocs, ∀ y ∈ IsaWitness.Std.Cycle.InstrFrame.endFp, y.overlaps l = false) l hl) l (by simp)
        exact agree_comp a1 (agree_comp hreg.ker (agree_comp a3 (agree_seeReset (by decide +kernel) t)))
      exact ⟨t, ⟨cyc0, ag, hbt, hpc, hgpr, hsp, hfl, hdit, hssbs, hex, hvec, hfr⟩, agK⟩
    · exfalso
      rcases hmid with h | ⟨h, _⟩ <;> rw [hok] at h <;> cases h


theorem feat_reach {canon : InventoryWitnesses} {u sX : State} {sF : State}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG canon fullInventory u c acc) (hre : ReachExec u sF sX drawn w) :
    sX.regs.FeatureImpl = u.regs.FeatureImpl := by
  have hAg := IsaWitness.Std.Cycle.InstrFrame.reachExec_agree
    Step.mrsLocs_disjoint IsaWitness.Export.S4.s4_fetchInstr (reachFetchHyp H) hre
  have h := congrArg (fun q : Regs => q.FeatureImpl) (hAg (.field .FeatureImpl) (by decide))
  simpa [Loc.copy] using h.symm

theorem no_gpr_rebuild : ∀ l ∈ rebuildLocs, ∀ i, (Loc.gpr i).overlaps l = false := by
  decide +kernel

theorem agree_see_rebuild (k : Int) (r : Regs) :
    Agree rebuildLocs r (Register.SEE.set k r) := by
  intro l hl
  exact IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore (seeSet_restore k r)
    (fun y hy => by rw [List.mem_singleton] at hy; subst hy; exact see_rebuildLocs l hl) l (by simp)


/-! ### What signing needs depends on these registers only -/
theorem same_kernel {a b : Regs} (h : Agree kernelLocs a b) :
    (∀ f, featureAt b f = featureAt a f) ∧ IsaWitness.ModelIface.Step.Pac.switchedOn b = IsaWitness.ModelIface.Step.Pac.switchedOn a ∧ IsaWitness.ModelIface.Step.Pac.ignored b = IsaWitness.ModelIface.Step.Pac.ignored a ∧
      IsaWitness.ModelIface.Step.Pac.keyA b = IsaWitness.ModelIface.Step.Pac.keyA a ∧ (IsaWitness.ModelIface.Step.Pac.NotTrapped a → IsaWitness.ModelIface.Step.Pac.NotTrapped b) ∧
      (SecurityEncodingValid a → SecurityEncodingValid b) := by
  have F : b.FeatureImpl = a.FeatureImpl := by
    have := congrArg (fun q : Regs => q.FeatureImpl) (h (.field .FeatureImpl) (by decide))
    simpa [Loc.copy] using this.symm
  have f : ∀ x, featureAt b x = featureAt a x := fun x => by unfold featureAt; rw [F]
  have e1 : b.bank_BitVec_64 .SCTLR_EL1 = a.bank_BitVec_64 .SCTLR_EL1 := (TwoRunRegAgree.agree_bank64 h (by decide)).symm
  have e2 : b.bank_BitVec_64 .SCTLR_EL2 = a.bank_BitVec_64 .SCTLR_EL2 := (TwoRunRegAgree.agree_bank64 h (by decide)).symm
  have e3 : b.bank_BitVec_64 .HCR_EL2 = a.bank_BitVec_64 .HCR_EL2 := (TwoRunRegAgree.agree_bank64 h (by decide)).symm
  have e4 : b.bank_BitVec_64 .SCR_EL3 = a.bank_BitVec_64 .SCR_EL3 := (TwoRunRegAgree.agree_bank64 h (by decide)).symm
  have e5 : b.bank_BitVec_64 .TCR_EL1 = a.bank_BitVec_64 .TCR_EL1 := (TwoRunRegAgree.agree_bank64 h (by decide)).symm
  have e6 : b.bank_BitVec_64 .TCR_EL2 = a.bank_BitVec_64 .TCR_EL2 := (TwoRunRegAgree.agree_bank64 h (by decide)).symm
  have e7 : b.bank_BitVec_64 .APIAKeyHi_EL1 = a.bank_BitVec_64 .APIAKeyHi_EL1 := (TwoRunRegAgree.agree_bank64 h (by decide)).symm
  have e8 : b.bank_BitVec_64 .APIAKeyLo_EL1 = a.bank_BitVec_64 .APIAKeyLo_EL1 := (TwoRunRegAgree.agree_bank64 h (by decide)).symm
  have g1 : Register.SCTLR_EL1.get b = Register.SCTLR_EL1.get a := e1
  have g2 : Register.SCTLR_EL2.get b = Register.SCTLR_EL2.get a := e2
  have g3 : Register.HCR_EL2.get b = Register.HCR_EL2.get a := e3
  have g4 : Register.SCR_EL3.get b = Register.SCR_EL3.get a := e4
  have g5 : Register.TCR_EL1.get b = Register.TCR_EL1.get a := e5
  have g6 : Register.TCR_EL2.get b = Register.TCR_EL2.get a := e6
  have g7 : Register.APIAKeyHi_EL1.get b = Register.APIAKeyHi_EL1.get a := e7
  have g8 : Register.APIAKeyLo_EL1.get b = Register.APIAKeyLo_EL1.get a := e8
  have g9 : Register.SCR.get b = Register.SCR.get a := (TwoRunRegAgree.agree_bank32 h (reg := .SCR) (by decide)).symm
  have l2 : SimdAccess.el2At b = SimdAccess.el2At a := by
    simp only [SimdAccess.el2At, SimdAccess.hasEL2, SimdAccess.hasEL3, SimdAccess.nonSecure, SimdAccess.secureEL2, SimdAccess.secureEL2Allowed, f, g4]
  have ho : SimdAccess.hostAt b = SimdAccess.hostAt a := by simp only [SimdAccess.hostAt, SimdAccess.hostBits, f, g3, l2]
  have r0 : LdstKit.regime0 b = LdstKit.regime0 a := by simp only [LdstKit.regime0, ho]
  have h3 : ∀ el, IsaWitness.Std.Regime.haveEL b el = IsaWitness.Std.Regime.haveEL a el := fun el => by simp only [IsaWitness.Std.Regime.haveEL, f]
  have h0 : IsaWitness.Std.Leak.WalkRegime.host0R b = IsaWitness.Std.Leak.WalkRegime.host0R a := by
    have v1 : IsaWitness.Std.Regime.haveAArch64 b = IsaWitness.Std.Regime.haveAArch64 a := by simp only [IsaWitness.Std.Regime.haveAArch64, f]
    have v2 : ∀ el, IsaWitness.Std.Regime.haveAArch32EL b el = IsaWitness.Std.Regime.haveAArch32EL a el := fun el => by
      simp only [IsaWitness.Std.Regime.haveAArch32EL, f]
    have v3 : IsaWitness.Std.Regime.scrGen b = IsaWitness.Std.Regime.scrGen a := by simp only [IsaWitness.Std.Regime.scrGen, v1, g4, g9]
    have v4 : IsaWitness.Std.Leak.WalkRegime.secBelowR b = IsaWitness.Std.Leak.WalkRegime.secBelowR a := by
      simp only [IsaWitness.Std.Leak.WalkRegime.secBelowR, h3, v1, v3, f]
    have v5 : ∀ el, IsaWitness.Std.Leak.WalkRegime.elUsingR el b = IsaWitness.Std.Leak.WalkRegime.elUsingR el a := fun el => by
      simp only [IsaWitness.Std.Leak.WalkRegime.elUsingR, h3, v1, v2, v4, f, g3, g4]
    have v6 : IsaWitness.Std.Leak.WalkRegime.el2EnabledR b = IsaWitness.Std.Leak.WalkRegime.el2EnabledR a := by
      simp only [IsaWitness.Std.Leak.WalkRegime.el2EnabledR, h3, v3, v5, f, g4]
    simp only [IsaWitness.Std.Leak.WalkRegime.host0R, v5, v6, f, g3]
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [IsaWitness.ModelIface.Step.Pac.switchedOn, ho, g1, g2]
  · simp only [IsaWitness.ModelIface.Step.Pac.ignored, r0, f, h0, g5, g6]
  · simp only [IsaWitness.ModelIface.Step.Pac.keyA, IsaWitness.ModelIface.Step.S3Pac.pacKeyBits, g7, g8]
  · intro k; unfold IsaWitness.ModelIface.Step.Pac.NotTrapped at *; rw [l2, g3, h3, g4]; exact k
  · intro k; unfold SecurityEncodingValid effectiveSCR_EL3_NS rmeEL3 at *; simp only [f, g4]; exact k

/-- What the user must know about chip and kernel. -/
structure Signing (r : Regs) : Prop where
  pauth : featureAt r .FEAT_PAuth = true
  published : featureAt r .FEAT_PACIMP = false
  qarma3 : featureAt r .FEAT_PACQARMA3 = true
  free : IsaWitness.ModelIface.Step.Pac.NotTrapped r

theorem signs_at {s z : State} {c0 : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}
    (B : Start Rat fullInventory s c0 acc w sF) (K : Signing (seeReset s).regs)
    (A : Agree rebuildLocs (seeReset s).regs z.regs) (Q : Agree kernelLocs (seeReset s).regs z.regs)
    {c : Translate.Cfg} (hc : cfgAt (seeReset s) 0#64 = some c) :
    IsaWitness.ModelIface.Step.Pac.Signs z c ∧ ReadyBtiStep.ExecutionConfig z.regs ∧ IsaWitness.ModelIface.Step.Pac.NotTrapped z.regs := by
  obtain ⟨f, -, -, -, free, enc⟩ := same_kernel Q
  have R := B.H.ready
  have el : z.regs.PSTATE.EL = 0#2 := by
    have := congrArg (fun q : Regs => q.PSTATE.EL) (A (.pstate .EL) (by decide +kernel))
    have e : z.regs.PSTATE.EL = (seeReset s).regs.PSTATE.EL := by simpa [Loc.copy, PField.set, PField.get] using this.symm
    rw [e]; exact R.el0
  have rw32 : z.regs.PSTATE.nRW = 0#1 := by
    rw [← agree_nRW A (by decide +kernel)]; exact R.aarch64
  have n32 : IsaWitness.Std.Regime.noAArch32Above z.regs := by
    have := R.noAArch32Above
    unfold IsaWitness.Std.Regime.noAArch32Above at *; simp only [f]; exact this
  have CC := cfgCarry_of_agree A (cfgCarry_of_hyp B.H)
  obtain ⟨⟨-, -, -, -, -, -, -, -, par⟩, -, -⟩ := CC.syncCfg
  exact ⟨⟨el, n32, (f _).trans R.aa64el0, enc R.securityEncoding, CC.nonSecure, (cfgAt_of_agree A _).trans hc,
    (f _).trans K.pauth, (f _).trans K.published, (f _).trans K.qarma3⟩,
    ⟨el, rw32, (f _).trans R.aa64el0, n32, par⟩, free K.free⟩

/-! ### The link register is the only thing written -/
theorem restore_rc (a : Vector (BitVec 64) 5) (r : Regs) : Footprint.restore [.field .RC] r (Register.RC.set a r) = r := by cases r; rfl
theorem restore_btc (a : Bool) (r : Regs) : Footprint.restore [.field .BTypeCompatible] r (Register.BTypeCompatible.set a r) = r := by cases r; rfl
/-- The registers after one of the two instructions. -/
def after (k : Int) (b : Bool) (a : Vector (BitVec 64) 5) (v : BitVec 64) (q : Regs) : Regs :=
  IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 30#5 v (Register.RC.set a (Register.BTypeCompatible.set b (Register.SEE.set k q)))
theorem agree_before {ls : List Loc}
    (free : ∀ l ∈ ls, ∀ y ∈ [Loc.bInt .SEE, .field .BTypeCompatible, .field .RC], y.overlaps l = false)
    (k : Int) (b : Bool) (q : Regs) : Agree ls q (Register.BTypeCompatible.set b (Register.SEE.set k q)) := by
  intro l hl
  have A := @IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore
  have x1 : Agree [l] q (Register.SEE.set k q) := A (seeSet_restore k q) (fun y hy => free l hl y (by simp at hy; subst hy; simp))
  have x2 : Agree [l] (Register.SEE.set k q) (Register.BTypeCompatible.set b (Register.SEE.set k q)) :=
    A (restore_btc b _) (fun y hy => free l hl y (by simp at hy; subst hy; simp))
  exact agree_comp x1 x2 l (by simp)
theorem agree_after {ls : List Loc}
    (free : ∀ l ∈ ls, ∀ y ∈ [Loc.bInt .SEE, .field .BTypeCompatible, .field .RC], y.overlaps l = false)
    (gpr : ∀ l ∈ ls, ∀ i, (Loc.gpr i).overlaps l = false)
    (k : Int) (b : Bool) (a : Vector (BitVec 64) 5) (v : BitVec 64) (q : Regs) : Agree ls q (after k b a v q) := by
  intro l hl
  have A := @IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore
  have x2 : Agree [l] q (Register.BTypeCompatible.set b (Register.SEE.set k q)) := fun m hm => by
    rw [List.mem_singleton] at hm; subst hm; exact agree_before free k b q _ hl
  have x3 : Agree [l] (Register.BTypeCompatible.set b (Register.SEE.set k q)) (Register.RC.set a (Register.BTypeCompatible.set b (Register.SEE.set k q))) :=
    A (restore_rc a _) (fun y hy => free l hl y (by simp at hy; subst hy; simp))
  exact agree_comp x2 (agree_comp x3 (SvebM1b.agree_writeX64 (gpr l hl) 30#5 v _)) l (by simp)
theorem only30 (k : Int) (b : Bool) (a : Vector (BitVec 64) 5) (v : BitVec 64) (q : Regs) :
    Only30 (q.gpr.setIfInBounds 30 v) q (after k b a v q) where
  pc := rfl
  bt := rfl
  el := rfl
  sp := rfl
  fl := ⟨rfl, rfl, rfl, rfl⟩
  vec := fun _ => rfl
  ex := ⟨rfl, rfl, rfl⟩
  reb := agree_after (by decide +kernel) no_gpr_rebuild k b a v q
  ti := rfl
  bn := rfl
  dit := rfl
  ssbs := rfl
  gpr := rfl
  ker := agree_after (by decide +kernel) (by decide +kernel) k b a v q

/-! ### The programs of the two instructions -/
theorem rc_back {a b : Regs} (h : Register.RC.set (Register.RC.get a) b = a) : b = Register.RC.set (Register.RC.get b) a := by
  rw [← h]; cases b; rfl

/-- The end of both programs: call the signing unit, write the link register. -/
theorem link_run {z : State} {op : PacOp} {v : BitVec 64} (h : IsaWitness.ModelIface.Step.Pac.Ends z op.run z v) :
    ∃ u a, (Prog.call (fun _ => Call.pac op) fun w => .setRegs (fun _ => IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 30#5 w) [.gpr ⟨30, by decide⟩] .done).run z = .ok () u ∧
      u.mem = z.mem ∧ u.regs = IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 30#5 v (Register.RC.set a z.regs) := by
  obtain ⟨y, r, hr, hm, -⟩ := h
  refine ⟨{ y with regs := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 30#5 v y.regs }, Register.RC.get y.regs, ?_, hm, ?_⟩
  · have r' : (Call.pac op).run z = .ok v y := r
    simp only [Prog.run, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, r']; rfl
  · show IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 30#5 v y.regs = _
    rw [← rc_back hr]

end CertiFFI.Card.Walk.Pac
end
