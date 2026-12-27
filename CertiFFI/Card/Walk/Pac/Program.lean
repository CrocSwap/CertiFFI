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
public import CertiFFI.Card.Walk.Pac.Cycle

/-! The decoder programs of PACIASP and AUTIASP. -/
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp)
open IsaWitness.Release.Export.SvebM1b (reachFetchHyp reach_regs)
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## PACIASP, AUTIASP, and the empty function between them -/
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



set_option quotPrecheck false
local notation "Prepare" => IsaWitness.Forms.Impl.Forms.System.PacAddHint.prepareSP
local notation "SignProg" => IsaWitness.Forms.Impl.Forms.System.PacAddHint.executeProg IsaWitness.Forms.Impl.Forms.IntegerPac.Pacia.operation IsaWitness.Forms.Impl.Forms.System.PacHint.Mode.sp
local notation "CheckProg" => IsaWitness.Forms.Impl.Forms.System.PacHint.program true IsaWitness.Forms.Impl.Forms.System.PacHint.Mode.sp
local notation "Pad" => IsaWitness.Forms.Impl.EodCases.eodW
local notation "Lead" => IsaWitness.Forms.Impl.BtiStep.decodePrefix

theorem link_read (r : Regs) : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 30#5 r = r.gpr[30] := by
  simp [IsaWitness.Forms.Impl.Forms.AddSubShift.rd64]
theorem test_true {c : State → Bool} {P Q : Prog} {z : State} (h : c z = true) : (Prog.test c P Q).run z = P.run z := by
  show (if c z = true then P.run else Q.run) z = _
  rw [ite_eq_left h]
theorem test_false {c : State → Bool} {P Q : Prog} {z : State} (h : c z = false) : (Prog.test c P Q).run z = Q.run z := by
  show (if c z = true then P.run else Q.run) z = _
  rw [ite_eq_right (by rw [h]; decide)]
theorem pad_run {b : Bool} {P : Prog} {z : State} (h : b = true → btiFault z = false) : (Pad b P).run z = P.run z := by
  cases b
  · rfl
  · exact test_false (h rfl)

theorem sign_run {z : State} (on : featureAt z.regs .FEAT_PAuth = true) {v : BitVec 64}
    (h : IsaWitness.ModelIface.Step.Pac.Ends z (PacOp.add .ia z.regs.gpr[30] z.regs.SP_EL0).run z v) :
    ∃ u a, (SignProg).run z = .ok () u ∧ u.mem = z.mem ∧
      u.regs = IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 30#5 v (Register.RC.set a z.regs) := by
  obtain ⟨u, a, r, m, e⟩ := link_run h
  refine ⟨u, a, ?_, m, e⟩
  rw [← r, ← link_read]
  refine (show (SignProg).run z = (Prog.test (fun s => featureAt s.regs .FEAT_PAuth)
    (IsaWitness.Forms.Impl.Forms.IntegerPac.RegisterPac.output 30#5 30#5 0#5 true IsaWitness.Forms.Impl.Forms.IntegerPac.Pacia.operation) .done).run z from rfl).trans ?_
  rw [test_true (c := fun s => featureAt s.regs .FEAT_PAuth) on]
  simp only [IsaWitness.Forms.Impl.Forms.IntegerPac.RegisterPac.output, IsaWitness.Forms.Impl.Forms.System.PacHint.enabled, Prog.run, ↓reduceIte,
    Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  rfl
theorem check_run {z : State} (on : featureAt z.regs .FEAT_PAuth = true) {v : BitVec 64}
    (h : IsaWitness.ModelIface.Step.Pac.Ends z (PacOp.auth .ia z.regs.gpr[30] z.regs.SP_EL0 false).run z v) :
    ∃ u a, (CheckProg).run z = .ok () u ∧ u.mem = z.mem ∧
      u.regs = IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 30#5 v (Register.RC.set a z.regs) := by
  obtain ⟨u, a, r, m, e⟩ := link_run h
  refine ⟨u, a, ?_, m, e⟩
  rw [← r, ← link_read]
  refine (show (CheckProg).run z = (Prog.test (fun s => featureAt s.regs .FEAT_PAuth)
    (IsaWitness.Forms.Impl.Forms.System.PacHint.enabled true IsaWitness.Forms.Impl.Forms.System.PacHint.Mode.sp) .done).run z from rfl).trans ?_
  rw [test_true (c := fun s => featureAt s.regs .FEAT_PAuth) on]
  simp only [IsaWitness.Forms.Impl.Forms.IntegerPac.RegisterPac.output, IsaWitness.Forms.Impl.Forms.System.PacHint.enabled, Prog.run, ↓reduceIte,
    Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  rfl

theorem skip_run (ks : List Nat) (z : State) : skipSites ks z = .ok () (skipState ks z) := by
  induction ks generalizing z with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k z)
/-- The kernel's rule for plain jumps through a register (BTYPE 3) to PACIASP. -/
def jumpAllowed (r : Regs) : Bool := BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access (LdstKit.sctlr0 r) 35]) == 0#1
/-- PACIASP is also a landing pad for calls through a register (BTYPE 1 and 2). -/
theorem prepare_run (P : Prog) (z : State) : ∃ y b, (Prepare P).run z = P.run y ∧ y.regs = Register.BTypeCompatible.set b z.regs ∧
    y.mem = z.mem ∧ (z.regs.PSTATE.BTYPE ≠ 3#2 → z.regs.PSTATE.BTYPE ≠ 0#2 → b = true) ∧ y.tags = z.tags := by
  by_cases h : z.regs.PSTATE.BTYPE = 3#2
  · let ks := LdstKit.regime0Sites z.regs ++ [667]
    refine ⟨{ skipState ks (bumpState 1346 z) with regs := Register.BTypeCompatible.set (jumpAllowed (skipState ks (bumpState 1346 z)).regs) (skipState ks (bumpState 1346 z)).regs }, jumpAllowed z.regs, ?_, ?_, ?_, fun k => absurd h k, IsaWitness.ModelIface.Step.Pac.skip_tags _ _⟩
    · change (Prog.test (fun s => s.regs.PSTATE.BTYPE == 3#2) _ _).run (bumpState 1346 z) = _
      rw [test_true (by show (z.regs.PSTATE.BTYPE == 3#2) = true; rw [h]; rfl)]
      exact IsaWitness.ModelIface.Step.Pac.run_bind (skip_run ks (bumpState 1346 z)) rfl
    · show Register.BTypeCompatible.set (jumpAllowed (skipState ks (bumpState 1346 z)).regs) (skipState ks (bumpState 1346 z)).regs = _
      rw [_root_.IsaWitness.Std.skipState_regs]; rfl
    · exact IsaWitness.ModelIface.Step.Pac.skip_mem _ _
  · refine ⟨{ bumpState 1346 z with regs := Register.BTypeCompatible.set ((z.regs.PSTATE.BTYPE == 1#2) || (z.regs.PSTATE.BTYPE == 2#2)) (bumpState 1346 z).regs }, (z.regs.PSTATE.BTYPE == 1#2) || (z.regs.PSTATE.BTYPE == 2#2), ?_, rfl, rfl, ?_, rfl⟩
    · change (Prog.test (fun s => s.regs.PSTATE.BTYPE == 3#2) _ _).run (bumpState 1346 z) = _
      rw [test_false (by show (z.regs.PSTATE.BTYPE == 3#2) = false; exact beq_eq_false_iff_ne.2 h)]
      rfl
    · intro _ k
      show ((z.regs.PSTATE.BTYPE == 1#2) || (z.regs.PSTATE.BTYPE == 2#2)) = true
      revert h k; generalize z.regs.PSTATE.BTYPE = b; revert b; decide

/-- The lowest signature bit at this state: 64 minus TxSZ, the length of user addresses. -/
def topBit (s : State) : Nat := match cfgAt (seeReset s) 0#64 with | some c => 64 - c.txsz | none => 64
/-- What PACIASP leaves in X30 for the return address `p` and the stack pointer `y`. -/
def linkAt (s : State) (p y : BitVec 64) : BitVec 64 := IsaWitness.ModelIface.Step.Pac.signedAt (seeReset s).regs (topBit s) p y

theorem signed_same {a b : Regs} (Q : Agree kernelLocs a b) (n : Nat) (p y : BitVec 64) :
    IsaWitness.ModelIface.Step.Pac.signedAt b n p y = IsaWitness.ModelIface.Step.Pac.signedAt a n p y := by
  obtain ⟨-, h1, h2, h3, -, -⟩ := same_kernel Q
  unfold IsaWitness.ModelIface.Step.Pac.signedAt; rw [h1, h2, h3]

/-- What holds where the program of the instruction starts. -/
theorem reached {s : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w) (K : Signing (seeReset s).regs)
    {sF sX : State} {drawn : __InstrEnc × BitVec 32} (hre : ReachExec (seeReset s) sF sX drawn w) (k : Int) (b : Bool) {y : State}
    (hy : y.regs = Register.BTypeCompatible.set b (Register.SEE.set k sX.regs)) :
    ∃ c, topBit s = 64 - c.txsz ∧ IsaWitness.ModelIface.Step.Pac.Signs y c ∧ ReadyBtiStep.ExecutionConfig y.regs ∧ IsaWitness.ModelIface.Step.Pac.NotTrapped y.regs ∧
      Agree kernelLocs (seeReset s).regs y.regs ∧ y.regs.gpr = s.regs.gpr ∧ y.regs.SP_EL0 = s.regs.SP_EL0 ∧ sX.regs.gpr = s.regs.gpr ∧
      y.regs.PSTATE = s.regs.PSTATE := by
  haveI := IsaWitness.Export.S3Fetch.facts
  obtain ⟨c0, acc, f, B⟩ := r.start
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (B.H.hdataBacked.cfg 0#64)
  have A1 : Agree rebuildLocs (seeReset s).regs sX.regs := InstrFrame.reachExec_agree rebuildLocs_reach hS4 (reachFetchHyp B.H) hre
  have Q1 : Agree kernelLocs (seeReset s).regs sX.regs := InstrFrame.reachExec_agree (by decide +kernel) hS4 (reachFetchHyp B.H) hre
  have A : Agree rebuildLocs (seeReset s).regs y.regs := by rw [hy]; exact agree_comp A1 (agree_before (by decide +kernel) k b _)
  have Q : Agree kernelLocs (seeReset s).regs y.regs := by rw [hy]; exact agree_comp Q1 (agree_before (by decide +kernel) k b _)
  obtain ⟨S, cfg, free⟩ := signs_at B K A Q hc
  have V := IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp B.H) hre
  have hproj : projRegs sX = projRegs (seeReset s) := congrArg UserRegsSve.toUserRegs V.2.2.2.2.2.2.2.2
  have hg : sX.regs.gpr = s.regs.gpr := gpr_of_projRegs hproj
  refine ⟨c, by unfold topBit; rw [hc], S, cfg, free, Q, ?_, ?_, hg, ?_⟩
  · rw [hy]; exact hg
  · rw [hy]; exact V.2.2.2.1
  · rw [hy]; exact (reach_regs hS4 B.H hre).2.2

/-- The rules for indirect jumps raise nothing where `BranchOk` holds. -/
theorem no_bti {s : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w) (bt : BranchOk s)
    {sF sX : State} {drawn : __InstrEnc × BitVec 32} (hre : ReachExec (seeReset s) sF sX drawn w) (k : Int) (b : Bool) {y : State}
    (hy : y.regs = Register.BTypeCompatible.set b (Register.SEE.set k sX.regs)) : btiFault y = false := by
  haveI := IsaWitness.Export.S3Fetch.facts
  obtain ⟨_, _, _, B⟩ := r.start
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  unfold btiFault
  have flags : y.regs.PSTATE = (seeReset s).regs.PSTATE := by
    rw [hy]; show sX.regs.PSTATE = _; exact (reach_regs hS4 B.H hre).2.2
  by_cases nz : (seeReset s).regs.PSTATE.BTYPE = 0#2
  · rw [flags, nz]; simp
  · have page := PrefixGuarded.prefixGuarded hS4 (reachFetchHyp B.H) hre
    have open_ : Register.InGuardedPage.get y.regs = false := by
      rw [hy]; show Register.InGuardedPage.get sX.regs = false
      refine page.trans ?_
      have h' : el0FetchGuarded? (seeReset s) (seeReset s).regs._PC = some false :=
        (BranchOk.reset bt).elim (fun z => absurd z nz) id
      simp [IsaWitness.Std.UserView.fetchGuarded, h']
    rw [open_]; simp

theorem btc_self (r : Regs) : Register.BTypeCompatible.set (Register.BTypeCompatible.get r) r = r := by cases r; rfl

end CertiFFI.Card.Walk.Pac
end
