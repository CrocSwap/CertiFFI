/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Again
public import CertiFFI.Card.Interrupt.Entry.Interrupted.ReturnList
public import CertiFFI.Card.Walk.OpStepSys
public import CertiFFI.Card.Walk.EnvelopeSys
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ResumeJoin

/-! A return leaves the program at the same instruction, with its whole code in place. -/

open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.S3RebuildCfg (cfgCarry_of_agree cfgCarry_of_hyp rLocs rLocs_sub)
open IsaWitness.Release.Export.SvebM1b (fetchScopeAt)
open IsaWitness.Release.Export.Walk.OpStep (feat_of_rebuildAgree)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP_det)
@[expose] public noncomputable section
open CertiFFI.Card.Interrupt.Entry

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne (scope_agree)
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
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open S3Rebuild IsaWitness.Release.Export.S3RebuildCfg.CfgCarry

local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
open Forms.LogicalShift S3RebuildStart CycleKeepsUserOk
open IsaWitness.Release.Export.CodeFetchView (CodeAtPC)

open CertiFFI.Programs.Signer.Runtime.Seal
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Walk CertiFFI.Card.Interrupt
open OSWitness.Standard OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Chip
open IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)

open S3RebuildMem CycleKeepsUser IsaWitness.Release.Export.Assumptions
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Release IsaWitness.Release.Export IsaWitness.Std.Regime

open CertiFFI.Card.Interrupt.Entry.Interrupted.AfterReturn
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep

theorem Returned.hop {s t : State} (h : Returned s t) : Step.Hop (seeReset s) (seeReset t) := by
  have H : Returned (seeReset s) (seeReset t) := h.reset
  refine ⟨⟨H.tags, fun q hq => (hq (congrArg (fun m => m.get? q) H.mem)).elim, ?_, ?_⟩, H.cfg⟩
  · intro _ _ _ _ _ _
    exact ⟨fun _ _ _ => by rw [H.memo], fun x => H.memo ▸ x, fun _ => by rw [H.memo],
      .inr (by rw [H.memo])⟩
  · intro p hp; rw [H.mem]; exact hp

theorem Returned.cursor {code : Text} {e s t : State} {pc : BitVec 64} {w : BitVec 32}
    (h : Returned s t) (cur : Cursor code s pc w) (mem : code pc w) (el : s.regs.PSTATE.EL = 0#2)
    (idle : Register.__GIC_Pending.get t.regs = none)
    (bt : t.regs.PSTATE.BTYPE = 0#2) (profile : MachineProfile e t) : Cursor code t pc w := by
  obtain ⟨c, a, f, B⟩ := cur.ready.start
  have H : Returned (seeReset s) (seeReset t) := h.reset
  have ag := H.rebuild
  have cfgs := H.cfg
  have mm := H.mem
  have memo := H.memo
  have hop := Returned.hop h
  have rdy := profile.early.ready
  have pcs : (seeReset t).regs._PC = (seeReset s).regs._PC :=
    (CertiFFI.Programs.Signer.Function.Card.LessThanBit.el0_regs_of_userSide el rdy.el0 (congrArg (·.regs) h.side)).1
  have at' : (seeReset t).regs._PC = pc := pcs.trans cur.ready.atPC
  have hc := cfgCarry_of_agree ag (cfgCarry_of_hyp B.H)
  have feat := featureAt_of_agree ag (rLocs_sub (.field .FeatureImpl) (by simp [rLocs, cfgLocs]))
  have hin : InScope (seeReset s) (seeReset s).regs._PC a c := by cases B.H.tr <;> assumption
  have cfg' : cfgAt (seeReset t) (seeReset t).regs._PC = some c := by
    rw [pcs]; exact (cfgs _).trans hin.cfg
  have small : Small t := by
    intro d hd
    have hd' : cfgAt (seeReset t) (seeReset t).regs._PC = some d := hd
    rw [cfg'] at hd'
    cases hd'
    exact cur.small c hin.cfg
  have bytes : ∀ v, el0ReadByte? (seeReset t) v = el0ReadByte? (seeReset s) v := by
    intro v; simp only [el0ReadByte?, cfgs, memo, mm]
  have fetches : ∀ v, el0FetchPA? (seeReset t) v = el0FetchPA? (seeReset s) v := by
    intro v; simp only [el0FetchPA?, cfgs, memo]
  obtain ⟨b0, b1, b2, b3, word, code0⟩ := cur.ready.code
  have code' : CodeAtPC (seeReset t) pc b0 b1 b2 b3 := by
    simpa only [CodeAtPC, bytes, fetches] using code0
  have back : ∀ i < 4, IsaWitness.Release.Export.CodeFetchView.FetchBacked (seeReset t) (pc + BitVec.ofNat 64 i) :=
    fun i hi => Step.FetchBacked.hop hop (cur.ready.backed i hi)
  obtain ⟨sc, emu⟩ := scope_agree ag B.hK
  have ce : CycleExecReady (seeReset t) :=
    ⟨⟨rdy.cfg.debugOff,
      ⟨rdy.el0, rdy.aarch64, rdy.noAArch32Above, rdy.securityEncoding, rdy.aa64el0,
       rdy.census.pmuCounters⟩, rdy.cfg.cycleReady, profile.early.noReset⟩, hc.nonSecure⟩
  have back0 := back 0 (by decide)
  simp only [BitVec.add_zero] at back0
  obtain ⟨acc, ha, scope⟩ := fetchScopeAt ce cfg' (by rw [at'] at cfg' ⊢; exact back0 c cfg')
  have st := (cur.image pc w mem).static
  rw [← word] at st
  obtain ⟨cls, l, i, e', k', retry, _, _⟩ := st
  have N : NextWordFacts fullInventory (seeReset t) b0 b1 b2 b3 :=
    ⟨⟨c, acc, ha, scope, cur.small c hin.cfg⟩, by rw [at']; exact cur.ready.aligned,
      by rw [at']; exact code', cls, l, i, e', k', retry⟩
  have hS : Agree IsaWitness.Release.Export.CycleKeepsUser.keepLocs (seeReset s).regs (seeReset t).regs :=
    fun l hl => ag l (IsaWitness.Release.Export.S3RebuildCfg.keepLocs_sub l hl)
  have start := S3RebuildStart.start_of_entry (real := Rat) (s := t)
    ⟨rdy.aa64el0, rdy.noAArch32Above, rdy.implementationParameters,
      rdy.securityEncoding, rdy.census, hc.intCfg, hc.nonSecure, hc.gcsEnRes0,
      hc.ls64Dep, hc.noMteStoreOnly, hc.mte4PAuth2, ⟨hc.esm, hc.pien⟩⟩
    ⟨rdy.cfg.software, rdy.cfg.debugOff, rdy.cfg.catchQuiet,
      rdy.cfg.cycleReady, hc.syncCfg, profile.memory, hc.pmuUserOff,
      profile.early.noStep, profile.backing⟩
    ⟨rdy.el0, rdy.aarch64, rdy.seeClean, rdy.noTx, profile.early.noReset, profile.early.legal⟩
    sc emu (userP_det _ _ hS B.hP) N (fun h => B.H.ls64Out (by rw [feat]; exact h)) B.H.invCanon
  rw [word] at start
  refine ⟨⟨at', rdy.el0, ⟨idle, .inl profile.early.tge⟩, profile.replay.2.2.2.2.2,
    cur.ready.aligned, ⟨b0, b1, b2, b3, word, code'⟩, back, start⟩, small, .inl bt,
    hop.rdd cur.sep, ?_⟩
  intro p q hq
  have f := cur.image p q hq
  obtain ⟨img, hi, hw⟩ := f.image
  exact ⟨f.aligned, f.static, img, Step.CodeImg.keep hop ⟨IsaWitness.Release.Export.S3RebuildMem.takenInv_refl _, fun _ => rfl⟩ (fun i _ => bytes _) hi, hw⟩

/-- The return leaves the program at the same instruction. -/
theorem Returned.at_ {E : Env} {e s t : State} {pc : BitVec 64} (h : Returned s t)
    (a : Region.At E pc s) (el : s.regs.PSTATE.EL = 0#2)
    (idle : Register.__GIC_Pending.get t.regs = none)
    (bt : t.regs.PSTATE.BTYPE = 0#2) (profile : MachineProfile e t) : Region.At E pc t := by
  obtain ⟨eq, w, mem, cur⟩ := a
  have c := Returned.cursor h cur mem el idle bt profile
  exact ⟨c.ready.atPC, w, mem, c⟩

/-- The return leaves what a contract says about registers and memory. -/
theorem Returned.snap {s₀ s t : State} {v : SysSnap} (h : Returned s t)
    (el : s.regs.PSTATE.EL = 0#2) (elt : t.regs.PSTATE.EL = 0#2)
    (a : atSysSnap s₀ v s) : atSysSnap s₀ v t := by
  have H : Returned (seeReset s) (seeReset t) := h.reset
  obtain ⟨⟨walks, g, p, fl, bytes⟩, dit, ssbs, feat⟩ := a
  have u := h.user
  have gpr : t.regs.gpr = s.regs.gpr := by
    apply Vector.ext
    intro j hj
    exact congrFun (congrArg (fun q : OSWitness.Machine.UserRegs => q.gpr) u) ⟨j, hj⟩
  have sp : t.regs.SP_EL0 = s.regs.SP_EL0 := congrArg (fun q : OSWitness.Machine.UserRegs => q.sp) u
  have get {α : Type} (f : OSWitness.Machine.UserRegs → α) :
      f (OSWitness.Machine.userRegs t) = f (OSWitness.Machine.userRegs s) := congrArg f u
  have en := get (·.n)
  have ez := get (·.z)
  have ec := get (·.c)
  have ev := get (·.v)
  have ed := get (·.dit)
  have es := get (·.ssbs)
  simp only [OSWitness.Machine.userRegs, IsaWitness.Std.UserView.projRegs, el, elt,
    beq_self_eq_true, ite_true] at en ez ec ev ed es
  refine ⟨⟨.snoc walks (Returned.hop h), gpr.trans g, sp.trans p, ?_, ?_⟩,
    ed.trans dit, es.trans ssbs, ?_⟩
  · unfold flagsMatch at fl ⊢
    rw [en, ez, ec, ev]; exact fl
  · intro q hq
    refine Eq.trans ?_ (bytes q hq)
    simp only [el0ReadByte?, H.cfg, H.memo, H.mem]
  · exact (feat_of_rebuildAgree H.rebuild).trans feat

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside
end
