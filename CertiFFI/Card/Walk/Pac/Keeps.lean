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
public import CertiFFI.Card.Walk.Pac.Steps
public import IsaWitness.ModelIface.Step.Export.RetWriteKeep
public import IsaWitness.Release.Export.HostRegime
public import CertiFFI.Card.Rules.Release.Export.Nop

/-! Every step keeps the signing key and the settings. NOP and BTI as steps that say so. -/
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.ModelIface.Step.Pac (Ends NotTrapped ends_bind same_rc tail_off)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp agree_seeReset)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall userPcall_at_exec userPcall_det)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (callOkUnder_scallPT hk_exc retryScopePT runScopePT scallPT)
open IsaWitness.Release.Export.MemReadCallOk (memReadP_callOkUnder_userPcall memRead_callOkUnder_userPcall)
open IsaWitness.Release.Export.ProfileCallOk (profileWs)
open IsaWitness.Release.Export.S3Rebuild (Start)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_of_checkL form_mem_filter reachFetchHyp writesOkL)
open IsaWitness.Release.Export.Walk (candidates pathCalls)
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## PACIASP and AUTIASP with any value in X30 -/
namespace CertiFFI.Card.Walk.Pac
set_option autoImplicit false
set_option maxHeartbeats 3500000
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.ModelIface.Step.S3Pac
variable [IsaWitness.ModelIface.Step.StepFacts] [hWpDet : IsaWitness.ModelIface.Arch.S3PacWpDet.Facts]

/-- `m` ends normally and changes only the scratch registers, or it ends in an exception above user mode. -/
def EndsOrUp (t : State) (m : SailM (BitVec 64)) (s : State) : Prop :=
  (∃ v, Ends t m s v) ∨ ∃ u, m s = .error (.User (.Error_ExceptionTaken ())) u ∧ u.regs.PSTATE.EL ≠ 0#2

theorem tail_any {t s : State} {k2 k3 : Nat} {x : BitVec 64} {en : BitVec 1} {body : SailM (BitVec 64)}
    (on : EndsOrUp t body s) (h : SameS t s) : EndsOrUp t (keyedTail k2 k3 x en false false body) s := by
  by_cases e : en = 0#1
  · exact .inl ⟨x, tail_off (fun c => absurd e c) (fun _ => rfl) h⟩
  · rcases on with ⟨v, o⟩ | ⟨u, r, k⟩
    · exact .inl ⟨v, tail_off (fun _ => o) (fun c => absurd c e) h⟩
    · refine .inr ⟨u, ?_, k⟩
      rw [← r]
      have : (en == 0#1) = false := beq_eq_false_iff_ne.2 e
      simp only [keyedTail, this, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, pure, EStateM.pure]

theorem bind_any {t s u : State} {α : Type} {m : SailM α} {f : α → SailM (BitVec 64)} {v : α} (h : m s = .ok v u)
    (k : EndsOrUp t (f v) u) : EndsOrUp t (m >>= f) s := by
  rcases k with ⟨p, k⟩ | ⟨z, r, k⟩
  · exact .inl ⟨p, ends_bind h k⟩
  · exact .inr ⟨z, by simp only [Bind.bind, EStateM.bind, h]; exact r, k⟩

theorem pacia_any {sX t : State} (cfg : IsaWitness.Std.ReadyBtiStep.ExecutionConfig t.regs) (free : NotTrapped t.regs)
    (hB : DataMemoryBacked sX) (hE : ∀ s, SameS t s → ExecW sX s) (hM : PacMtxOK t.regs) (p y : BitVec 64) :
    EndsOrUp t ((PacOp.add .ia p y).run) t := by
  change EndsOrUp t (AddPACIA p y) t
  rw [split_AddPACIA]
  obtain ⟨s, r, h1, h2, h3⟩ := keyedPre_run 1299 1300 1301 (readReg Register.APIAKeyHi_EL1) (readReg Register.APIAKeyLo_EL1)
    (fun r => Register.APIAKeyHi_EL1.get r) (fun r => Register.APIAKeyLo_EL1.get r) (fun _ => rfl) (fun _ => rfl)
    _get_SCTLR_EL1_Type_EnIA _get_SCTLR_EL2_Type_EnIA _get_SCTLR_EL3_Type_EnIA t cfg
  rw [free.1, free.2] at r
  have h : SameS t s := ⟨h1, h2, h3⟩
  refine bind_any r (tail_any ?_ h)
  obtain ⟨v, u, go, k⟩ := addPAC_rcFramed p y _ _ hB (hE s h) (h1 ▸ hM)
  exact .inl ⟨v, u, go, same_rc h k⟩

theorem autia_any {sX t : State} (cfg : IsaWitness.Std.ReadyBtiStep.ExecutionConfig t.regs) (free : NotTrapped t.regs)
    (hB : DataMemoryBacked sX) (hE : ∀ s, RcSame t s → ExecW sX s) (hM : PacMtxOK t.regs) (x y : BitVec 64) :
    EndsOrUp t ((PacOp.auth .ia x y false).run) t := by
  change EndsOrUp t (AuthIA x y false) t
  rw [split_AuthIA]
  obtain ⟨s, r, h1, h2, h3⟩ := keyedPre_run 1323 1324 1325 (readReg Register.APIAKeyHi_EL1) (readReg Register.APIAKeyLo_EL1)
    (fun r => Register.APIAKeyHi_EL1.get r) (fun r => Register.APIAKeyLo_EL1.get r) (fun _ => rfl) (fun _ => rfl)
    _get_SCTLR_EL1_Type_EnIA _get_SCTLR_EL2_Type_EnIA _get_SCTLR_EL3_Type_EnIA t cfg
  rw [free.1, free.2] at r
  have h : SameS t s := ⟨h1, h2, h3⟩
  have self : RcSame s s := ⟨by generalize s.regs = r; cases r; rfl, rfl, rfl⟩
  refine bind_any r (tail_any ?_ h)
  rcases auth_rcFramed (E := fun u => u.regs.PSTATE.EL ≠ 0#2) x y _ _ _ _ hB (hE s (same_rc h self)) (h1 ▸ hM)
    (fun t1 a b c code => by
      have e := hE t1 (same_rc h ⟨a, b, c⟩)
      obtain ⟨el, _, _, u, hel, -, -, -, -, go, isEl, -⟩ :=
        IsaWitness.ModelIface.Step.S3Undef.pacFail_take t1 e.1 e.2.1.1.1 e.2.1.1.2.1 e.2.1.2 code
      exact ⟨u, go, by rw [isEl]; rcases hel with k | k | k <;> rw [k] <;> decide⟩) with ⟨v, u, go, k⟩ | ⟨u, go, k⟩
  · exact .inl ⟨v, u, go, same_rc h k⟩
  · exact .inr ⟨u, go, k⟩
end CertiFFI.Card.Walk.Pac

/-! ## The key stays the same across other instructions -/
section
namespace CertiFFI.Card.Walk.Pac
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep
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




open CertiFFI.Card.Rules.Release.Export.MemReadCallOk IsaWitness.Release.Export.ProfileCallOk

/-- What a program may not write: the library's list, and the registers that decide about signing (with key A). -/
def keepAll : List Loc := rebuildAvoid ++ kernelLocs

theorem see_kernel : ∀ l ∈ kernelLocs, (Loc.bInt .SEE).overlaps l = false := by
  intro l hl
  have h : (kernelLocs.all fun l => !(Loc.bInt .SEE).overlaps l) = true := by decide +kernel
  simpa using List.all_eq_true.1 h l hl
theorem kernel_reach : ∀ l ∈ kernelLocs, ∀ x ∈ prefixFp ++ fetchFp ++ IsaWitness.ModelIface.Step.S3ExecChain.userMidFp, x.overlaps l = false := by decide +kernel
theorem kernel_end : ∀ l ∈ kernelLocs, ∀ x ∈ endFp, x.overlaps l = false := by decide +kernel

/-- One user cycle of an instruction that passes the check keeps the key and the settings for signing. -/
theorem kernel_cycle {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}
    (B : Start Rat fullInventory s c acc w sF) (hav : FormAvoidsOkPL @scallPT userPcall fullInventory keepAll w)
    (hcyc : UserCycle Rat fullInventory s t) : Agree kernelLocs (seeReset s).regs (seeReset t).regs := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Release.s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  exact agree_comp (cycle_agree_splitPL kernel_reach kernel_end (fun _ h => List.mem_append_right _ h)
    (fun a b h => userPcall_det a b (agree_sub (fun l hl => List.mem_append_left _ (avoidLocs_sub l hl)) h))
    IsaWitness.Export.S4.s4_fetchInstr B.H B.hcs B.hWR B.hRS (runScopePT B.H B.hRS) (retryScopePT B.H B.hRT)
    (userPcall_at_exec IsaWitness.Export.S4.s4_fetchInstr B.H B.hK B.hP) B.hfetch hav hcyc)
    (agree_seeReset see_kernel t)

/-- What the check of one instruction word asks, decided by the kernel of Lean: the forms of the word write none of these
registers, and they call only the listed parts of the machine description. -/
def KeepsKey (w : BitVec 32) : Prop := ChecksFor keepAll w ∧ CardNoRetry.NonRaiserWord w = true

theorem readSafe : ∀ y ∈ IsaWitness.Std.Mem.CallFootprintOk.memReadOkWrites15, ∀ l ∈ keepAll, y.overlaps l = false := by decide +kernel
theorem profileSafe : ∀ y ∈ profileWs, ∀ l ∈ keepAll, y.overlaps l = false := by decide +kernel

/-- Copy of the library's `ChecksFor.avoids` for this list of registers. -/
theorem keeps_avoids {w : BitVec 32} (c : ChecksFor keepAll w) : FormAvoidsOkPL @scallPT userPcall fullInventory keepAll w := by
  refine formAvoidsOkPL_of_checkL c.writes ?_
  intro d hd k hk
  have hf : d.form ∈ candidates w := form_mem_filter hd
  have h := List.all_eq_true.1 c.calls d.form hf
  rw [d.inInv] at h
  have h := List.all_eq_true.1 h k hk
  rw [decide_eq_true_eq] at h
  have ctx : ∀ s, userPcall s → IsaWitness.Release.Export.ExcCallOk.ExcCtx s := fun _ h => IsaWitness.Release.Export.ExcCallOk.excCtx_of h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  simp only [pathCalls, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl) (IsaWitness.Release.Export.ExcCallOk.excCallOk_bti _ _ ctx)), by simp⟩
  · exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl) (IsaWitness.Release.Export.ExcCallOk.excCallOk_spAlign _ _ ctx)), by simp⟩
  · exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl) (IsaWitness.Release.Export.ExcCallOk.excCallOk_fp _ _ ctx fun _ _ h => h)), by simp⟩
  · exact ⟨[], .inr (callOkUnder_scallPT (hk_exc rfl) (IsaWitness.Release.Export.ExcCallOk.excCallOk_takeException _ _ ctx fun _ _ h => h)), by simp⟩
  · exact ⟨_, .inr IsaWitness.Release.Export.GcsCallsPT.profilePT_user, profileSafe⟩
  · exact ⟨[], .inr IsaWitness.Release.Export.GcsCallsPT.gcsPopPT_user, by simp⟩
  · exact ⟨[], .inr IsaWitness.Release.Export.GcsCallsPT.gcsPushPT_user, by simp⟩
  · exact ⟨_, .inr (memRead_callOkUnder_userPcall _), readSafe⟩
  · exact ⟨_, .inr (memReadP_callOkUnder_userPcall _), readSafe⟩
  · exact ⟨_, .inr (IsaWitness.Release.Export.MemWriteCallOk.memWrite_callOkUnder_userPcall _), readSafe⟩
  · exact ⟨_, .inr (IsaWitness.Release.Export.MemWriteCallOk.memWriteP_callOkUnder_userPcall _), readSafe⟩
  · exact ⟨_, .inr (IsaWitness.Release.Export.MemWriteCallOk.memWritePO_callOkUnder_userPcall _), readSafe⟩

/-- stp x29, x30, [sp, #-16]!   mov x29, sp   ldp x29, x30, [sp], #16   ret   b.eq   cbz   add x0, x0, #1   ldr x0, [x1]   bl -/
example : ∀ w ∈ [0xa9bf7bfd#32, 0x910003fd#32, 0xa8c17bfd#32, 0xd65f03c0#32, 0x54000040#32, 0xb4000040#32, 0x91000400#32, 0xf9400020#32, 0x94000002#32],
    KeepsKey w := by
  intro w h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

/-! ### One cycle of PACIASP or AUTIASP, whatever X30 holds -/
local notation "Prepare" => IsaWitness.Forms.Impl.Forms.System.PacAddHint.prepareSP
local notation "SignProg" => IsaWitness.Forms.Impl.Forms.System.PacAddHint.executeProg IsaWitness.Forms.Impl.Forms.IntegerPac.Pacia.operation IsaWitness.Forms.Impl.Forms.System.PacHint.Mode.sp
local notation "CheckProg" => IsaWitness.Forms.Impl.Forms.System.PacHint.program true IsaWitness.Forms.Impl.Forms.System.PacHint.Mode.sp
local notation "Pad" => IsaWitness.Forms.Impl.EodCases.eodW
local notation "Lead" => IsaWitness.Forms.Impl.BtiStep.decodePrefix
theorem frames_pre (k : Int) (b : Bool) (a : Vector (BitVec 64) 5) :
    Footprint.Frames [.bInt .SEE, .field .BTypeCompatible, .field .RC]
      (fun q => Register.RC.set a (Register.BTypeCompatible.set b (Register.SEE.set k q))) := by
  intro r
  simp only [Footprint.restore, List.foldl, Loc.copy, Register.SEE, Regs.ref_Int, Register.RC, Register.BTypeCompatible]
  congr 1
  funext x
  by_cases h : x = .SEE <;> simp [h, RegMap.set]

/-- What the kernel must keep does not speak about these three registers. -/
theorem kmc_scratch {r : Regs} (k : Int) (b : Bool) (v : Vector (BitVec 64) 5) (h : KernelMaintainedCfg r) :
    KernelMaintainedCfg (Register.RC.set v (Register.BTypeCompatible.set b (Register.SEE.set k r))) := by
  obtain ⟨atoms, ed, mair, e0⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    have was := atoms a ha
    simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact was
  · exact ed
  · exact IsaWitness.Release.Export.HostRegime.mair_congr mair rfl rfl rfl rfl rfl rfl
  · unfold EL0E0pd1 at e0 ⊢
    exact e0

/-- The scratch registers that the decoder and the signing unit use do not matter for the state in which an instruction runs. -/
theorem execW_scratch {sX t : State} (hW : ExecW sX sX) (k : Int) (b : Bool) (a : Vector (BitVec 64) 5)
    (hr : t.regs = Register.RC.set a (Register.BTypeCompatible.set b (Register.SEE.set k sX.regs)))
    (hm : t.mem = sX.mem) (htg : t.tags = sX.tags) : ExecW sX t := by
  let F : Footprint := [.bInt .SEE, .field .BTypeCompatible, .field .RC]
  let g : Regs → Regs := fun q => Register.RC.set a (Register.BTypeCompatible.set b (Register.SEE.set k q))
  have hfr : Footprint.Frames F g := frames_pre k b a
  have hgu : g sX.regs = t.regs := hr.symm
  have dis : ∀ {ls : List Loc}, (∀ k ∈ ls, ∀ l ∈ F, LocAlg.overlap k l = false) → Agree ls sX.regs t.regs := fun hd k hk => by
    rw [← hgu]
    exact LocAlg.agreeAt_symm (LocAlg.frames_unchanged hfr (hd k hk) sX.regs)
  have hBtt : BttNotReset (g sX.regs) := hW.1.1.btt
  have hCER : CycleExecReady { sX with regs := g sX.regs } :=
    IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet.cycleExecReady_frames_value F g hfr sX (by decide +kernel) hBtt hW.1
  refine ⟨?_, ?_, ?_, ?_, fun va => ?_, ?_⟩
  · rw [hgu] at hCER
    exact ⟨IsaWitness.Export.RetWriteKeep.stepReady_same_regs (s := { sX with regs := t.regs }) rfl hCER.1, hCER.2⟩
  · rw [hr]; exact hW.2.1
  · rw [hr]; exact kmc_scratch k b a hW.2.2.1
  · rw [hr]; exact hW.2.2.2.1
  · exact IsaWitness.Export.C2.cfgAtControlLocal sX t va (dis (by decide +kernel))
  · have hmo : Translate.memOf t = Translate.memOf sX := by unfold Translate.memOf; rw [hm]
    obtain ⟨htag, hloc, hflag, hdom⟩ := hW.2.2.2.2.2
    exact ⟨htg.trans htag, fun a ha => hloc a (hm ▸ ha),
      fun va c acc hc d hd => (by rw [hmo]; exact hflag va c acc hc d hd), fun a ha => hm ▸ hdom a ha⟩

/-- At the point where the instruction calls the signing unit: only scratch registers change, or an exception leaves user mode. -/
theorem call_any {s : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w) (K : Signing (seeReset s).regs)
    {sF sX : State} {drawn : __InstrEnc × BitVec 32} (hre : ReachExec (seeReset s) sF sX drawn w) (k : Int) (b : Bool) {y : State}
    (hy : y.regs = Register.BTypeCompatible.set b (Register.SEE.set k sX.regs)) (hm : y.mem = sX.mem) (ht : y.tags = sX.tags) (p q : BitVec 64) :
    CertiFFI.Card.Walk.Pac.EndsOrUp y (PacOp.add .ia p q).run y ∧ CertiFFI.Card.Walk.Pac.EndsOrUp y (PacOp.auth .ia p q false).run y := by
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Release.s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  obtain ⟨c0, acc, f, B⟩ := r.start
  obtain ⟨c, -, S, cfg, free, Q, -⟩ := reached r K hre k b hy
  have I := IsaWitness.Cycle.Proof.S3V2Top.Facts.reachExec_execInv B.H hre
  have M : IsaWitness.ModelIface.Step.S3Pac.PacMtxOK y.regs := fun h4 => by
    rw [(same_kernel Q).1] at h4 ⊢; exact B.H.mte4PAuth2 h4
  have E : ∀ z, IsaWitness.ModelIface.Step.S3Pac.RcSame y z → ExecW sX z := by
    rintro z ⟨h1, h2, h3⟩
    refine execW_scratch I.1.1 k b (Register.RC.get z.regs) ?_ (h2.trans hm) (h3.trans ht)
    rw [← hy]; exact rc_back h1
  have self : ∀ z : State, IsaWitness.ModelIface.Step.S3Pac.RcSame z z := fun z => ⟨by generalize z.regs = r; cases r; rfl, rfl, rfl⟩
  exact ⟨CertiFFI.Card.Walk.Pac.pacia_any cfg free I.2.1 (fun z h => E z (IsaWitness.ModelIface.Step.Pac.same_rc h (self z))) M p q,
    CertiFFI.Card.Walk.Pac.autia_any cfg free I.2.1 E M p q⟩

theorem see_self (r : Regs) : Register.SEE.set (Register.SEE.get r) r = r := by
  show ({ r with bank_Int := r.bank_Int.set .SEE (r.bank_Int .SEE) } : Regs) = r
  have : r.bank_Int.set .SEE (r.bank_Int .SEE) = r.bank_Int := by
    funext x; by_cases h : x = .SEE <;> simp [RegMap.set, h]
  rw [this]

/-- `P` started at `z` ends normally and leaves the key and the settings as in `q`, or it leaves user mode. -/
def KeepsOrUp (q : Regs) (P : Prog) (z : State) : Prop :=
  (∃ u, P.run z = .ok () u ∧ Agree kernelLocs q u.regs) ∨ ∃ u, P.run z = .error (.User (.Error_ExceptionTaken ())) u ∧ u.regs.PSTATE.EL ≠ 0#2

theorem call_keeps {z : State} {op : PacOp} {q : Regs} (Q : Agree kernelLocs q z.regs) (h : CertiFFI.Card.Walk.Pac.EndsOrUp z op.run z) :
    KeepsOrUp q (Prog.call (fun _ => Call.pac op) fun w => .setRegs (fun _ => IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 30#5 w) [.gpr ⟨30, by decide⟩] .done) z := by
  rcases h with ⟨v, h⟩ | ⟨u, go, up⟩
  · obtain ⟨u, a, go, -, e⟩ := link_run h
    refine .inl ⟨u, go, agree_comp Q ?_⟩
    have : u.regs = after (Register.SEE.get z.regs) (Register.BTypeCompatible.get z.regs) a v z.regs := by
      unfold after; rw [see_self, btc_self]; exact e
    rw [this]
    exact agree_after (by decide +kernel) (by decide +kernel) _ _ a v z.regs
  · refine .inr ⟨u, ?_, up⟩
    have r' : (Call.pac op).run z = .error (.User (.Error_ExceptionTaken ())) u := go
    simp only [Prog.run, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, r']

theorem sign_eq {z : State} (on : featureAt z.regs .FEAT_PAuth = true) : (SignProg).run z =
    (Prog.call (fun _ => Call.pac (.add .ia z.regs.gpr[30] z.regs.SP_EL0)) fun w => .setRegs (fun _ => IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 30#5 w) [.gpr ⟨30, by decide⟩] .done).run z := by
  rw [← link_read]
  refine (show (SignProg).run z = (Prog.test (fun s => featureAt s.regs .FEAT_PAuth)
    (IsaWitness.Forms.Impl.Forms.IntegerPac.RegisterPac.output 30#5 30#5 0#5 true IsaWitness.Forms.Impl.Forms.IntegerPac.Pacia.operation) .done).run z from rfl).trans ?_
  rw [test_true (c := fun s => featureAt s.regs .FEAT_PAuth) on]
  simp only [IsaWitness.Forms.Impl.Forms.IntegerPac.RegisterPac.output, IsaWitness.Forms.Impl.Forms.System.PacHint.enabled, Prog.run, ↓reduceIte,
    Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  rfl
theorem check_eq {z : State} (on : featureAt z.regs .FEAT_PAuth = true) : (CheckProg).run z =
    (Prog.call (fun _ => Call.pac (.auth .ia z.regs.gpr[30] z.regs.SP_EL0 false)) fun w => .setRegs (fun _ => IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 30#5 w) [.gpr ⟨30, by decide⟩] .done).run z := by
  rw [← link_read]
  refine (show (CheckProg).run z = (Prog.test (fun s => featureAt s.regs .FEAT_PAuth)
    (IsaWitness.Forms.Impl.Forms.System.PacHint.enabled true IsaWitness.Forms.Impl.Forms.System.PacHint.Mode.sp) .done).run z from rfl).trans ?_
  rw [test_true (c := fun s => featureAt s.regs .FEAT_PAuth) on]
  simp only [IsaWitness.Forms.Impl.Forms.System.PacHint.enabled, Prog.run, ↓reduceIte,
    Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  rfl

theorem check_word {s : State} {pc : BitVec 64} (r : Ready s pc checkWord) (bt : BranchOk s) (K : Signing (seeReset s).regs)
    {sF sX : State} {drawn : __InstrEnc × BitVec 32} (hre : ReachExec (seeReset s) sF sX drawn checkWord)
    (d : DecodedForm fullInventory) (cs : Case d.witness.spec.Fields) (hcl : classify fullInventory checkWord = some d)
    (hcs : cs ∈ d.witness.spec.cases) : KeepsOrUp (seeReset s).regs (cs.prog Rat d.fields) sX := by
  have hshape := case_transfer I₀ rfl (real := Rat) (fun _ _ h => h) _ IsaWitness.Forms.Impl.Forms.System.Autia.data rfl
    checkWord (by decide +kernel) ⟨1#1, 1#1⟩ (by decide +kernel)
    (fun p => ∃ b : Bool, p = Lead IsaWitness.Forms.Impl.Forms.System.Autia.form.seeIndex [] (Pad b CheckProg))
    (by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc1
      · exact ⟨false, rfl⟩
      · rcases List.mem_cons.mp hc1 with rfl | hc2
        · exact ⟨true, rfl⟩
        · cases hc2)
    d hcl cs hcs
  obtain ⟨b, hp⟩ := hshape
  rw [hp]
  let k := IsaWitness.Forms.Impl.Forms.System.Autia.form.seeIndex
  let z : State := { sX with regs := Register.SEE.set k sX.regs }
  have hz : z.regs = Register.BTypeCompatible.set (Register.BTypeCompatible.get z.regs) (Register.SEE.set k sX.regs) := (btc_self _).symm
  obtain ⟨c, -, S, -, -, Q, -⟩ := reached r K hre k _ hz
  have e : (Lead k [] (Pad b CheckProg)).run sX = (CheckProg).run z :=
    (show _ = (Pad b CheckProg).run z from rfl).trans (pad_run fun _ => no_bti r bt hre k _ hz)
  unfold KeepsOrUp
  show (∃ u, (Lead k [] (Pad b CheckProg)).run sX = _ ∧ _) ∨ ∃ u, (Lead k [] (Pad b CheckProg)).run sX = _ ∧ _
  rw [e, check_eq S.pauth]
  exact call_keeps Q (call_any r K hre k _ hz rfl rfl _ _).2

/-- The instruction part of one cycle. -/
theorem pac_word {s : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w) (bt : BranchOk s) (K : Signing (seeReset s).regs)
    (hw : signWord = w ∨ checkWord = w) {sF sX sExec : State} {drawn : __InstrEnc × BitVec 32}
    (hre : ReachExec (seeReset s) sF sX drawn w) {d : DecodedForm fullInventory} {cs : Case d.witness.spec.Fields}
    (hform : ExecForm Rat fullInventory w sX sExec d cs) :
    (∃ u, (cs.prog Rat d.fields).run sExec = .ok () u ∧ Agree kernelLocs (seeReset s).regs u.regs) ∨
      (∃ u, (cs.prog Rat d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) u ∧ u.regs.PSTATE.EL ≠ 0#2) ∨
      ∃ n u, (cs.prog Rat d.fields).run sExec = .error (.User (.Error_See n)) u := by
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have back : ∀ {P : Prog} {z : State}, KeepsOrUp (seeReset s).regs P z →
      (∃ u, P.run z = .ok () u ∧ Agree kernelLocs (seeReset s).regs u.regs) ∨
      (∃ u, P.run z = .error (.User (.Error_ExceptionTaken ())) u ∧ u.regs.PSTATE.EL ≠ 0#2) ∨ ∃ n u, P.run z = .error (.User (.Error_See n)) u :=
    fun h => h.elim .inl fun h => .inr (.inl h)
  rcases hw with rfl | rfl
  · obtain ⟨hcs, -, ⟨hcl, rfl⟩ | ⟨d0, c0, e, hcl0, hc0, -, hrun0, -, habove, -⟩⟩ := hform
    · obtain ⟨n, z, er, -⟩ := first_pass d hcl cs hcs sExec
      exact .inr (.inr ⟨n, z, er⟩)
    obtain ⟨n, z0, er, hz0, hm0, ht0⟩ := first_pass d0 hcl0 c0 hc0 sX
    rw [er] at hrun0; cases hrun0
    rw [hz0, see_get] at habove
    have hshape := above_transfer IsaWitness.Forms.Impl.Forms.System.PaciaHint.form IsaWitness.Forms.Impl.Forms.System.PaciaHint.data rfl
      signWord (by decide +kernel) ⟨1#1, 1#1⟩ (by decide +kernel)
      (fun p => ∃ b : Bool, p = Lead IsaWitness.Forms.Impl.Forms.System.PaciaHint.form.seeIndex []
        (if b then Prepare (Pad true SignProg) else SignProg))
      (by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc1
        · exact ⟨false, rfl⟩
        · rcases List.mem_cons.mp hc1 with rfl | hc2
          · exact ⟨true, rfl⟩
          · cases hc2)
      d habove cs hcs
    obtain ⟨b, hp⟩ := hshape
    rw [hp]
    let k := IsaWitness.Forms.Impl.Forms.System.PaciaHint.form.seeIndex
    let z : State := { sExec with regs := Register.SEE.set k sExec.regs }
    have zr : z.regs = Register.SEE.set k sX.regs := by show Register.SEE.set k sExec.regs = _; rw [hz0, see_twice]
    have finish : ∀ (y : State) (b' : Bool), y.regs = Register.BTypeCompatible.set b' z.regs → y.mem = sX.mem → y.tags = sX.tags →
        KeepsOrUp (seeReset s).regs (SignProg) y := by
      intro y b' hy hm ht
      rw [zr] at hy
      obtain ⟨c, -, S, -, -, Q, -⟩ := reached r K hre k b' hy
      unfold KeepsOrUp
      rw [sign_eq S.pauth]
      exact call_keeps Q (call_any r K hre k b' hy hm ht _ _).1
    refine back ?_
    cases b
    · exact finish z (Register.BTypeCompatible.get z.regs) (btc_self _).symm hm0 ht0
    · obtain ⟨y, b', go, hy, hm, -, ht⟩ := prepare_run (Pad true SignProg) z
      have F := finish y b' hy (hm.trans hm0) (ht.trans ht0)
      have e : (Lead k [] (Prepare (Pad true SignProg))).run sExec = (SignProg).run y :=
        (show _ = (Prepare (Pad true SignProg)).run z from rfl).trans (go.trans (pad_run fun _ => no_bti r bt hre k b' (zr ▸ hy)))
      unfold KeepsOrUp at F ⊢
      show (∃ u, (Lead k [] (Prepare (Pad true SignProg))).run sExec = _ ∧ _) ∨ ∃ u, (Lead k [] (Prepare (Pad true SignProg))).run sExec = _ ∧ _
      rw [e]; exact F
  · obtain ⟨hcs, -, ⟨hcl, rfl⟩ | ⟨d0, c0, e, hcl0, hc0, -, hrun0, hsee, -⟩⟩ := hform
    · exact back (check_word r bt K hre d cs hcl hcs)
    · exfalso
      rcases check_word r bt K hre d0 c0 hcl0 hc0 with ⟨u, er, -⟩ | ⟨u, er, -⟩
      · rw [er] at hrun0; cases hrun0
      · rw [er] at hrun0; cases hrun0; cases hsee

theorem pac_cycle {s t : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w) (bt : BranchOk s) (K : Signing (seeReset s).regs)
    (hw : signWord = w ∨ checkWord = w) (cyc : UserCycle Rat fullInventory s t) : Agree kernelLocs (seeReset s).regs (seeReset t).regs := by
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Release.s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  obtain ⟨c, acc, f, B⟩ := r.start
  have hend := kit_hend_of (w := w) B.H B.hcs B.hWR B.hRS cyc.1
  have hfw := hfw_of_fetch B.hfetch
  obtain ⟨_, houtC, hnexc, _⟩ := cyc
  cases houtC with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw' : w' = w := hfw w' sFetch hfetch
    subst w'
    obtain ⟨sF, drawn, hre⟩ := hexec
    have ha := hend sX sExec sMid d cs hform ⟨sF, drawn, hre⟩
    rcases pac_word r bt K hw hre hform with ⟨u, go, ker⟩ | ⟨u, go, up⟩ | ⟨n, u, go⟩
    · have go' : (cs.prog Rat d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [go] at h; cases h
      rw [go] at go'; cases go'
      have last := ha go
      have a3 : Agree kernelLocs sMid.regs t.regs := fun l hl => last l (kernel_end l hl) l (by simp)
      exact agree_comp ker (agree_comp a3 (agree_seeReset see_kernel t))
    · exfalso
      rcases hmid with h | ⟨h, el⟩ <;> rw [go] at h <;> cases h
      exact up el
    · exfalso
      rcases hmid with h | ⟨h, el⟩ <;> rw [go] at h <;> cases h

/-! ### BTI -/
/-- `bti`, `bti c`, `bti j`, `bti jc`. -/
def BtiWord (w : BitVec 32) : Prop := w = 0xD503241F#32 ∨ w = 0xD503245F#32 ∨ w = 0xD503249F#32 ∨ w = 0xD50324DF#32

theorem next_zero {q : Regs} (h : Register.BTypeNext.get q = 0#2) : Register.BTypeNext.set 0#2 q = q := by
  cases q; simp only [Register.BTypeNext] at h ⊢; rw [← h]

theorem btiForm {s : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w) (bt : BranchOk s)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)) (hint : BitVec 2)
    (cf : classifyForm w = some IsaWitness.Forms.Impl.Forms.Branch.BTI.form)
    (enc : IsaWitness.Forms.Impl.Forms.Branch.BTI.encode ⟨hint⟩ = w) (ne : w.extractLsb' 12 20 ≠ eretTop) :
    ∃ t, SysPost s t s.regs.gpr s.regs.PSTATE.DIT s.regs.PSTATE.SSBS ∧ Agree kernelLocs (seeReset s).regs (seeReset t).regs := by
  haveI := IsaWitness.Export.S3Fetch.facts
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  suffices main : ∀ sF sX drawn (d : DecodedForm fullInventory) (cs : Case d.witness.spec.Fields),
      ReachExec (seeReset s) sF sX drawn w → classify fullInventory w = some d → cs ∈ d.witness.spec.cases →
      ∃ u, (cs.prog Rat d.fields).run sX = .ok () u ∧ u.mem = sX.mem ∧ Only30 s.regs.gpr sX.regs u.regs by
    refine onlyLinkCycle r ne sep _ (fun sF sX drawn d cs e s1 hre hcl hc hrun => ?_) fun sF sX sExec drawn d cs hre hform => ?_
    · obtain ⟨u, er, -⟩ := main sF sX drawn d cs hre hcl hc
      rw [er] at hrun; cases hrun
    · obtain ⟨hcs, -, ⟨hcl, rfl⟩ | ⟨d0, c0, e, hcl0, hc0, -, hrun0, -⟩⟩ := hform
      · exact .inl (main sF sExec drawn d cs hre hcl hcs)
      · obtain ⟨u, er, -⟩ := main sF sX drawn d0 c0 hre hcl0 hc0
        rw [er] at hrun0; cases hrun0
  intro sF sX drawn d cs hre hcl hcs
  obtain ⟨b, hp⟩ := case_transfer I₀ rfl (real := Rat) (fun _ _ h => h) _ IsaWitness.Forms.Impl.Forms.Branch.BTI.data rfl
    w cf ⟨hint⟩ enc
    (fun p => ∃ b : Bool, p = Lead IsaWitness.Forms.Impl.Forms.Branch.BTI.form.seeIndex [4011] (IsaWitness.Forms.Impl.Forms.Branch.BTI.body b ⟨hint⟩))
    (by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc1
      · exact ⟨false, rfl⟩
      · rcases List.mem_cons.mp hc1 with rfl | hc2
        · exact ⟨true, rfl⟩
        · cases hc2)
    d hcl cs hcs
  rw [hp]
  obtain ⟨_, _, _, B⟩ := r.start
  let k := IsaWitness.Forms.Impl.Forms.Branch.BTI.form.seeIndex
  let z : State := bumpState 4011 { sX with regs := Register.SEE.set k sX.regs }
  let v : Bool := IsaWitness.Forms.Impl.Forms.Branch.BTI.compatible hint z.regs
  let y : State := { z with regs := Register.BTypeCompatible.set v z.regs }
  have e : (Lead k [4011] (IsaWitness.Forms.Impl.Forms.Branch.BTI.body b ⟨hint⟩)).run sX = .ok () { y with regs := Register.BTypeNext.set 0#2 y.regs } :=
    (show _ = (Pad b IsaWitness.Forms.Impl.Forms.Branch.BTI.clearNext).run y from rfl).trans
      ((pad_run fun _ => no_bti r bt hre k v (y := y) rfl).trans rfl)
  have bn : Register.BTypeNext.get y.regs = 0#2 := by
    have a1 : Agree [.field .BTypeNext] (seeReset s).regs sX.regs :=
      InstrFrame.reachExec_agree (by decide) hS4 (reachFetchHyp B.H) hre
    have := congrArg (fun q : Regs => Register.BTypeNext.get q) (a1 _ (List.mem_singleton.mpr rfl))
    simp [Loc.copy, Register.BTypeNext] at this
    exact this.symm.trans r.next
  have g : sX.regs.gpr = s.regs.gpr := gpr_of_projRegs
    (congrArg UserRegsSve.toUserRegs (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp B.H) hre).2.2.2.2.2.2.2.2)
  refine ⟨_, e, rfl, ?_⟩
  show Only30 s.regs.gpr sX.regs (Register.BTypeNext.set 0#2 y.regs)
  rw [next_zero bn]
  exact { pc := rfl, bt := rfl, el := rfl, sp := rfl, fl := ⟨rfl, rfl, rfl, rfl⟩, vec := fun _ => rfl, ex := ⟨rfl, rfl, rfl⟩,
          reb := agree_before (by decide +kernel) k v _, ti := rfl, bn := rfl, dit := rfl, ssbs := rfl, gpr := g,
          ker := agree_before (by decide +kernel) k v _ }

/-- **BTI** changes nothing that the program can see, if the step before was no indirect jump, or the page is not guarded. -/
theorem btiStep {s : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w) (bt : BranchOk s)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)) (hw : BtiWord w) :
    ∃ t, SysPost s t s.regs.gpr s.regs.PSTATE.DIT s.regs.PSTATE.SSBS ∧ Agree kernelLocs (seeReset s).regs (seeReset t).regs := by
  rcases hw with rfl | rfl | rfl | rfl
  · exact btiForm r bt sep 0#2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact btiForm r bt sep 1#2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact btiForm r bt sep 2#2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact btiForm r bt sep 3#2 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **NOP** keeps the key and the settings. (The check above can't say so: the form HINT also covers waiting instructions.) -/
theorem nopKeeps {s : State} {pc : BitVec 64} (r : Ready s pc 0xD503201F#32) (bt : BranchOk s)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)) :
    ∃ t, SysPost s t s.regs.gpr s.regs.PSTATE.DIT s.regs.PSTATE.SSBS ∧ Agree kernelLocs (seeReset s).regs (seeReset t).regs := by
  haveI := IsaWitness.Export.S3Fetch.facts
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  suffices main : ∀ sF sX drawn (d : DecodedForm fullInventory) (cs : Case d.witness.spec.Fields),
      ReachExec (seeReset s) sF sX drawn 0xD503201F#32 → classify fullInventory 0xD503201F#32 = some d → cs ∈ d.witness.spec.cases →
      ∃ u, (cs.prog Rat d.fields).run sX = .ok () u ∧ u.mem = sX.mem ∧ Only30 s.regs.gpr sX.regs u.regs by
    refine onlyLinkCycle r (by decide +kernel) sep _ (fun sF sX drawn d cs e s1 hre hcl hc hrun => ?_) fun sF sX sExec drawn d cs hre hform => ?_
    · obtain ⟨u, er, -⟩ := main sF sX drawn d cs hre hcl hc
      rw [er] at hrun; cases hrun
    · obtain ⟨hcs, -, ⟨hcl, rfl⟩ | ⟨d0, c0, e, hcl0, hc0, -, hrun0, -⟩⟩ := hform
      · exact .inl (main sF sExec drawn d cs hre hcl hcs)
      · obtain ⟨u, er, -⟩ := main sF sX drawn d0 c0 hre hcl0 hc0
        rw [er] at hrun0; cases hrun0
  intro sF sX drawn d cs hre hcl hcs
  obtain ⟨_, _, _, B⟩ := r.start
  have shape := CertiFFI.Card.Rules.Release.Export.Nop.nop_case (real := Rat) d hcl cs hcs
  have hb := site_bti hS4 IsaWitness.Forms.Impl.Forms.System.Hint.form.seeIndex B.H hre bt
  obtain ⟨t, go, regs, mem⟩ := btiShape_run _ _ _ _ shape sX (fun q e => by
    unfold btiFault at hb ⊢
    rw [e]
    exact hb)
  have g : sX.regs.gpr = s.regs.gpr := gpr_of_projRegs
    (congrArg UserRegsSve.toUserRegs (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp B.H) hre).2.2.2.2.2.2.2.2)
  refine ⟨t, go, mem, ?_⟩
  rw [show t.regs = Register.BTypeCompatible.set (Register.BTypeCompatible.get t.regs)
    (Register.SEE.set IsaWitness.Forms.Impl.Forms.System.Hint.form.seeIndex sX.regs) from by rw [← regs]; exact (btc_self _).symm]
  exact { pc := rfl, bt := rfl, el := rfl, sp := rfl, fl := ⟨rfl, rfl, rfl, rfl⟩, vec := fun _ => rfl, ex := ⟨rfl, rfl, rfl⟩,
          reb := agree_before (by decide +kernel) _ _ _, ti := rfl, bn := rfl, dit := rfl, ssbs := rfl, gpr := g,
          ker := agree_before (by decide +kernel) _ _ _ }

/-! ### Any run -/
def NopWord (w : BitVec 32) : Prop := w = 0xD503201F#32

/-- A word that a run may contain: it passes the check, or it is NOP, PACIASP, AUTIASP or BTI. -/
def KeyOk (w : BitVec 32) : Prop := KeepsKey w ∨ NopWord w ∨ BtiWord w ∨ signWord = w ∨ checkWord = w

/-- What a run records about a step (the machine's cycle, user mode at its end) is a user cycle of the known word. -/
theorem cycle_of_run {s t : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w) 
    (hsee : ∀ sF sX drawn (d : DecodedForm fullInventory) (cs : Case d.witness.spec.Fields) e s1,
      ReachExec (seeReset s) sF sX drawn w → classify fullInventory w = some d → cs ∈ d.witness.spec.cases →
      (cs.prog Rat d.fields).run sX = .error (.User e) s1 → IsSEE e = true → classifyAbove fullInventory (Register.SEE.get s1.regs) w ≠ none)
    (go : SailCycleV42 Rat s t) (el : t.regs.PSTATE.EL = 0#2) : UserCycle Rat fullInventory s t := by
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := IsaWitness.Release.s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  obtain ⟨c, acc, f, B⟩ := r.start
  have H := B.H
  have hIn : InScope (seeReset s) (seeReset s).regs._PC acc c := by cases H.tr <;> assumption
  have al : (seeReset s).regs._PC.toNat % 4 = 0 := by change s.regs._PC.toNat % 4 = 0; rw [r.atPC]; exact r.aligned
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset s) :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, al, H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, hIn⟩⟩
  obtain ⟨b0, b1, b2, b3, eq, code⟩ := r.code
  have fw : fetchWord? (seeReset s) (seeReset s).regs._PC = some w := by
    change fetchWord? (seeReset s) s.regs._PC = some w
    rw [r.atPC, ← eq]
    exact CertiFFI.Card.Rules.Release.Export.CodeFetchView.fetchWord_of_code code
  have hw0 : ∀ sF sX drawn w', ReachExec (seeReset s) sF sX drawn w' → w' = w := by
    rintro sF sX drawn w' ⟨s4, hRF, hF, -⟩
    obtain ⟨sF', h⟩ := IsaWitness.Cycle.Proof.S3V2.PartFetch.fetch_ok_of_reach H hRF fw sc
    rw [h] at hF; cases hF; rfl
  have user : Debug.UserCtx (seeReset s) :=
    ⟨H.ready.el0, H.ready.aarch64, H.ready.noAArch32Above, H.ready.securityEncoding, H.ready.aa64el0, H.ready.census.pmuCounters⟩
  obtain ⟨req, s1, hd, htpi, -⟩ := quiet_cycleTakePending user (noNmi_of_intCfg H.intCfg) r.quiet
  obtain ⟨t', hrunC, hout, -, -⟩ := s3_body_of_notTaken_proved Rat fullInventory (seeReset s) c acc H B.hcs B.hWR B.hRS hd htpi
  have same : t' = t := by
    have go' : (__TopLevel (real := Rat) () : SailM Unit) (seeReset s) = .ok () t := go
    rw [hrunC] at go'; cases go'; rfl
  subst same
  have hno : ¬ NoTargetRetryV2 Rat fullInventory (seeReset s) t' := by
    rintro ⟨sF, sX, drawn, w', d, cs, e, s1', e', tE, reach, cl, hc, _, hrun', see, above, _⟩
    have := hw0 sF sX drawn w' reach; subst this
    exact hsee sF sX drawn d cs e s1' reach cl hc hrun' see above
  have hout' : CycleOutcome Rat fullInventory (seeReset s) t' := hout.elim id fun h => absurd h hno
  exact userCycle_of_el0 hrunC hout' el

theorem step_keeps {s t : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w) (bt : BranchOk s)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)) (K : Signing (seeReset s).regs)
    (hw : KeyOk w) (go : SailCycleV42 Rat s t) (el : t.regs.PSTATE.EL = 0#2) : Agree kernelLocs (seeReset s).regs (seeReset t).regs := by
  rcases hw with ⟨c, nr⟩ | rfl | h | h
  · obtain ⟨_, _, _, B⟩ := r.start
    refine kernel_cycle B (keeps_avoids c) (cycle_of_run r (fun sF sX drawn d cs e s1 _ cl hc er see => ?_) go el)
    exfalso
    have hf : classifyForm w = some d.form := IsaWitness.Cycle.Proof.User.classify_form cl
    obtain ⟨f, W, hi, x⟩ := d
    have := CardNoRetry.noSee_of_nonRaiser (CardNoRetry.nonRaiser_of_word nr f hf) W cs x sX _ e hi hc er
    rw [this] at see; cases see
  · obtain ⟨t', post, ker⟩ := nopKeeps r bt sep
    have a := post.cycle.1
    have b : (__TopLevel (real := Rat) () : SailM Unit) (seeReset s) = .ok () t := go
    rw [a] at b; cases b
    exact ker
  · obtain ⟨t', post, ker⟩ := btiStep r bt sep h
    have a := post.cycle.1
    have b : (__TopLevel (real := Rat) () : SailM Unit) (seeReset s) = .ok () t := go
    rw [a] at b; cases b
    exact ker
  · refine pac_cycle r bt K h (cycle_of_run r (fun sF sX drawn d cs e s1 hre cl hc er see => ?_) go el)
    rcases h with rfl | rfl
    · obtain ⟨n, z, er', hz, -⟩ := first_pass d cl cs hc sX
      rw [er'] at er; cases er
      rw [hz, see_get]; exact second_pass
    · exfalso
      rcases check_word r bt K hre d cs cl hc with ⟨u, er', -⟩ | ⟨u, er', -⟩
      · rw [er'] at er; cases er
      · rw [er'] at er; cases er; cases see

theorem signing_keeps {a b : Regs} (h : Agree kernelLocs a b) (K : Signing a) : Signing b := by
  obtain ⟨f, -, -, -, free, -⟩ := same_kernel h
  exact ⟨(f _).trans K.pauth, (f _).trans K.published, (f _).trans K.qarma3, free K.free⟩

/-- **The key across a recorded path.** The settings for signing are as `Signing` says at the start, and at the place of every
step stands a word that passes the check or is NOP, PACIASP, AUTIASP or BTI: then the path changes neither the key nor the
settings. The path holds steps of the program only, in user mode; interrupts and system calls are not part of it. -/
theorem path_keeps {E : Env} {m : Nat} {k l : LinuxK} {s t : State} {xs : List RunStep} {ks os} (path : PathOf (cycleEdge m) k s xs ks os l t)
    (each : ∀ st ∈ xs, Within E st ∧ ∃ w, E.code st.pre.regs._PC w ∧ KeyOk w)
    (K : Signing (seeReset s).regs) : Agree kernelLocs (seeReset s).regs (seeReset t).regs := by
  revert K each
  induction path with
  | nil => intro _ _; exact TwoRunRegAgree.agree_refl _ _
  | cons pre one tail ih =>
    intro each K
    subst pre
    obtain ⟨-, -, -, -, -, go, -, el⟩ := one
    obtain ⟨⟨-, -, -, w, cur, -⟩, v, mem, ok⟩ := each _ (List.mem_cons_self ..)
    have wv : w = v := by
      obtain ⟨b0, b1, b2, b3, eq, code⟩ := cur.ready.code
      obtain ⟨img, hi, hw⟩ := (cur.image _ v mem).image
      obtain ⟨r0, r1, r2, r3, -⟩ := code
      have i0 := (hi 0 (by decide)).1
      have i1 := (hi 1 (by decide)).1
      have i2 := (hi 2 (by decide)).1
      have i3 := (hi 3 (by decide)).1
      rw [show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero, r0] at i0
      have e1 := r1.symm.trans i1
      have e2 := r2.symm.trans i2
      have e3 := r3.symm.trans i3
      cases i0; cases e1; cases e2; cases e3
      exact eq.symm.trans hw
    subst wv
    have A := step_keeps cur.ready cur.bt cur.sep K ok go el
    exact agree_comp A (ih (fun st h => each st (List.mem_cons_of_mem _ h)) (signing_keeps A K))

/-- The same for a run, if every place where it can execute holds such a word. -/
theorem run_keeps {E : Env} (words : ∀ p, E.region p → p ≠ E.ret → p.toNat % 4 = 0 → ∃ w, E.code p w ∧ KeyOk w) {n : Nat} {s t : State}
    (go : Run E n s t) (K : Signing (seeReset s).regs) : Agree kernelLocs (seeReset s).regs (seeReset t).regs := by
  obtain ⟨xs, ks, os, path, -, each⟩ := go.path 0 (OSWitness.Standard.v1QuietK 1 0)
  refine path_keeps path (fun st h => ⟨each st h, ?_⟩) K
  obtain ⟨out, inside, -, w, cur, -⟩ := each st h
  exact words _ inside out cur.ready.aligned

/-- `KeyOk` as a computation. -/
def keyCheck (w : BitVec 32) : Bool :=
  (writesOkL keepAll w &&
    ((candidates w).all fun f =>
      match fullInventory f with
      | none => true
      | some W => W.effects.calls.all fun k => decide (k ∈ pathCalls)) && CardNoRetry.NonRaiserWord w) ||
  decide (w ∈ [0xD503201F#32, 0xD503241F#32, 0xD503245F#32, 0xD503249F#32, 0xD50324DF#32, 0xD503233F#32, 0xD50323BF#32])

theorem keyOk_of_check {w : BitVec 32} (h : keyCheck w = true) : KeyOk w := by
  unfold keyCheck at h
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · simp only [Bool.and_eq_true] at h
    exact .inl ⟨⟨h.1.1, h.1.2⟩, h.2⟩
  · have mem := of_decide_eq_true h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl (.inl rfl)))
    · exact .inr (.inr (.inl (.inr (.inl rfl))))
    · exact .inr (.inr (.inl (.inr (.inr (.inl rfl)))))
    · exact .inr (.inr (.inl (.inr (.inr (.inr rfl)))))
    · exact .inr (.inr (.inr (.inl (by decide +kernel))))
    · exact .inr (.inr (.inr (.inr (by decide +kernel))))

/-- One kernel check for all words of a listing that a path executes. -/
theorem keyOk_of_all {words : Nat → BitVec 32} {idxs : List Nat} (h : idxs.all (fun i => keyCheck (words i)) = true)
    (i : Nat) (hi : i ∈ idxs) : KeyOk (words i) := keyOk_of_check (List.all_eq_true.mp h i hi)
end CertiFFI.Card.Walk.Pac
end
end
