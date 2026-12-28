/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3Pac.Body
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.C2
public import CertiFFI.Card.Bridge.Release.Instruction.Translation.TreeDisjoint
public import OSWitness.Deploy.Execution.Premises
public import IsaWitness.Release.Export.SveV1ClosedFacts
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
public import IsaWitness.ModelIface.Step.Export.Pac.Wrong

/-! PACIASP and AUTIASP in the form of the walk rules, and the empty signed function. -/
open IsaWitness.Release.Export.S3RebuildCfg (cfgAt_of_agree rebuildLocs)
open IsaWitness.ModelIface.Step.Pac (Gives NotTrapped Signs auth_only_signed gives_run keyA layout layout_same signedAt switchedOn)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp)
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## The empty function: PACIASP, AUTIASP, RET -/
@[expose] public noncomputable section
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
open IsaWitness.Release.Export.CodeFetchView
open OSWitness.Deploy.Execution.Assumptions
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
open IsaWitness.Release.Export.CardCycle
open CertiFFI.Card.Rules.Release.Export.CardProgress
open IsaWitness.Release.Export.CardNoRetryG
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




/-- The state after some steps: registers and memory as given, and the kernel's registers as at `s₀`. -/
def Here (s₀ : State) (g : Vector (BitVec 64) 31) (sp : BitVec 64) (fl : Option (BitVec 4)) (V : Bytes) (s : State) : Prop :=
  atState s₀ g sp fl V s ∧ Agree rebuildLocs (seeReset s₀).regs (seeReset s).regs ∧ Agree kernelLocs (seeReset s₀).regs (seeReset s).regs

theorem here_top {s₀ s : State} {g sp fl V} (h : Here s₀ g sp fl V s) : topBit s = topBit s₀ := by
  unfold topBit; rw [cfgAt_of_agree h.2.1]
theorem here_link {s₀ s : State} {g sp fl V} (h : Here s₀ g sp fl V s) (p y : BitVec 64) : linkAt s p y = linkAt s₀ p y := by
  unfold linkAt; rw [here_top h, signed_same h.2.2]
theorem here_signing {s₀ s : State} {g sp fl V} (h : Here s₀ g sp fl V s) (K : Signing (seeReset s₀).regs) : Signing (seeReset s).regs := by
  obtain ⟨f, -, -, -, free, -⟩ := same_kernel h.2.2
  exact ⟨(f _).trans K.pauth, (f _).trans K.published, (f _).trans K.qarma3, free K.free⟩

theorem here_next {E : Env} (good : E.Safe) {pc nextPC : BitVec 64} {w nextW : BitVec 32} {s₀ s t : State}
    {g g' : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)} {V : Bytes}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hnext : pc + 4#64 = nextPC)
    (atPC : s.regs._PC = pc) (cur : Cursor E.code s pc w) (h : Here s₀ g sp fl V s)
    (post : SysPost s t g' s.regs.PSTATE.DIT s.regs.PSTATE.SSBS) (ker : Agree kernelLocs (seeReset s).regs (seeReset t).regs) :
    Run E 1 s t ∧ At E nextPC t ∧ Here s₀ g' sp fl V t := by
  have hp : t.regs._PC = nextPC := by rw [post.pc, atPC, hnext]
  obtain ⟨sys, hAt'⟩ := stepSysNoWriteOfPost good mem nextMem atPC cur post hp
  have go := sys.toRun post.dit post.ssbs
  refine ⟨go, hAt', ⟨h.1.1.trans go.walk, post.gpr, post.sp.trans h.1.2.2.1,
    flagsMatch_of_eq h.1.2.2.2.1 post.flags.1 post.flags.2.1 post.flags.2.2.1 post.flags.2.2.2, ?_⟩,
    agree_comp h.2.1 post.agree, agree_comp h.2.2 ker⟩
  intro q hu
  rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, post.frame q hu.low, h.1.2.2.2.2 q hu]

theorem stepPaciasp {E : Env} (good : E.Safe) (det : CodeDet E.code) {pc nextPC : BitVec 64} {nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)} {V : Bytes}
    (mem : E.code pc signWord) (nextMem : E.code nextPC nextW) (hnext : pc + 4#64 = nextPC)
    (K : Signing (seeReset s₀).regs) (user : ∀ i, topBit s₀ ≤ i → (g[30]).getLsbD i = false) :
    Contract E pc nextPC (Here s₀ g sp fl V)
      (Here s₀ (g.setIfInBounds 30 (linkAt s₀ g[30] sp)) sp fl V) := by
  rintro s ⟨atPC, w', mem', cur⟩ h
  obtain rfl : w' = signWord := det pc w' signWord mem' mem
  have hg : s.regs.gpr = g := h.1.2.1
  have hs : s.regs.SP_EL0 = sp := h.1.2.2.1
  obtain ⟨t, post, ker⟩ := paciaspStep cur.ready rfl cur.sep (here_signing h K) (.inr cur.bt) (by rw [here_top h]; simp only [hg]; exact user)
  obtain ⟨go, at', here⟩ := here_next good mem nextMem hnext atPC cur h post ker
  refine ⟨1, t, go, at', ?_⟩
  simp only [here_link h, hg, hs] at here
  exact here

theorem stepAutiasp {E : Env} (good : E.Safe) (det : CodeDet E.code) {pc nextPC : BitVec 64} {nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp p : BitVec 64} {fl : Option (BitVec 4)} {V : Bytes}
    (mem : E.code pc checkWord) (nextMem : E.code nextPC nextW) (hnext : pc + 4#64 = nextPC)
    (K : Signing (seeReset s₀).regs) (user : ∀ i, topBit s₀ ≤ i → p.getLsbD i = false) (link : g[30] = linkAt s₀ p sp) :
    Contract E pc nextPC (Here s₀ g sp fl V) (Here s₀ (g.setIfInBounds 30 p) sp fl V) := by
  rintro s ⟨atPC, w', mem', cur⟩ h
  obtain rfl : w' = checkWord := det pc w' checkWord mem' mem
  have hg : s.regs.gpr = g := h.1.2.1
  have hs : s.regs.SP_EL0 = sp := h.1.2.2.1
  obtain ⟨t, post, ker⟩ := autiaspStep (p := p) cur.ready rfl cur.bt cur.sep (here_signing h K) (by rw [here_top h]; exact user)
    (by rw [here_link h, hs]; simp only [hg]; exact link)
  obtain ⟨go, at', here⟩ := here_next good mem nextMem hnext atPC cur h post ker
  refine ⟨1, t, go, at', ?_⟩
  simp only [hg] at here
  exact here

/-- **The empty function `paciasp; autiasp; ret`** returns to its caller with every register, the stack pointer and memory
as before, on a machine that meets `Signing`. -/
theorem emptyFunction {E : Env} (good : E.Safe) (det : CodeDet E.code) {pc back : BitVec 64} {backW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)} {V : Bytes}
    (c0 : E.code pc signWord) (c1 : E.code (pc + 4#64) checkWord) (c2 : E.code (pc + 4#64 + 4#64) 0xD65F03C0#32)
    (caller : E.code back backW) (lr : g[30] = back) (low : back.toNat < 2 ^ 55)
    (K : Signing (seeReset s₀).regs) (user : ∀ i, topBit s₀ ≤ i → back.getLsbD i = false) :
    Contract E pc back (Here s₀ g sp fl V) (atState s₀ g sp none V) := by
  have s1 := stepPaciasp (s₀ := s₀) (g := g) (sp := sp) (fl := fl) (V := V) good det c0 c1 rfl K (by rw [lr]; exact user)
  have s2 := stepAutiasp (s₀ := s₀) (g := g.setIfInBounds 30 (linkAt s₀ g[30] sp)) (sp := sp) (p := back) (fl := fl) (V := V) good det c1 c2 rfl K user
    (by simp [lr])
  have same : (g.setIfInBounds 30 (linkAt s₀ g[30] sp)).setIfInBounds 30 back = g := by
    ext i hi
    by_cases q : 30 = i
    · subst q; simp [lr]
    · simp [q]
  rw [same] at s2
  have s3 := OpStep.stepRet (s₀ := s₀) (g := g) (sp := sp) (fl := fl) (V := V) good det ⟨30#5⟩ c2 caller (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) low lr
  exact (s1.seq s2).seq (s3.conseq (fun _ h => h.1) fun _ h => h)
end CertiFFI.Card.Walk.Pac
end

/-! ## The wrong case for the call that AUTIASP makes -/
namespace CertiFFI.Card.Walk.Pac
set_option autoImplicit false
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.ModelIface.Step.S3Pac
variable [IsaWitness.ModelIface.Step.StepFacts] [hWpDet : IsaWitness.ModelIface.Arch.S3PacWpDet.Facts]
theorem autia_only_signed {t : State} {c : IsaWitness.Std.Translate.Cfg} (S : Signs t c) (cfg : IsaWitness.Std.ReadyBtiStep.ExecutionConfig t.regs)
    (free : NotTrapped t.regs) (x y : BitVec 64) (x55 : x.getLsbD 55 = false) :
    Gives (PacOp.auth .ia x y false).run t (fun v => (∀ i, 64 - c.txsz ≤ i → v.getLsbD i = false) → x = signedAt t.regs (64 - c.txsz) v y) := by
  change Gives (AuthIA x y false) t _
  rw [split_AuthIA]
  obtain ⟨s, r, h1, h2, h3⟩ := keyedPre_run 1323 1324 1325 (readReg Register.APIAKeyHi_EL1) (readReg Register.APIAKeyLo_EL1)
    (fun r => Register.APIAKeyHi_EL1.get r) (fun r => Register.APIAKeyLo_EL1.get r) (fun _ => rfl) (fun _ => rfl)
    _get_SCTLR_EL1_Type_EnIA _get_SCTLR_EL2_Type_EnIA _get_SCTLR_EL3_Type_EnIA t cfg
  rw [free.1, free.2] at r
  refine gives_run r ?_
  have A := auth_only_signed (layout_same (layout S) ⟨h1, h2, h3⟩) x y (keyA t.regs) 0#1 false x55
  intro v u go user
  have sw : ∀ e : BitVec 1, (e = 0#1 ∨ (e != 0#1) = true) := by decide
  rcases sw (if IsaWitness.Std.SimdAccess.hostAt t.regs then _get_SCTLR_EL2_Type_EnIA (Register.SCTLR_EL2.get t.regs)
    else _get_SCTLR_EL1_Type_EnIA (Register.SCTLR_EL1.get t.regs)) with e | e
  · have off : switchedOn t.regs = false := by unfold switchedOn; rw [e]; rfl
    rw [e] at go
    have : v = x := by cases go; rfl
    rw [this]; unfold signedAt; rw [off]; rfl
  · have on : switchedOn t.regs = true := e
    unfold signedAt; rw [on]
    refine A v u ?_ user
    rw [← go]
    have this : ((if IsaWitness.Std.SimdAccess.hostAt t.regs then _get_SCTLR_EL2_Type_EnIA (Register.SCTLR_EL2.get t.regs)
      else _get_SCTLR_EL1_Type_EnIA (Register.SCTLR_EL1.get t.regs)) == 0#1) = false := beq_eq_false_iff_ne.2 (bne_iff_ne.1 e)
    simp only [keyedTailF, keyedTail, this, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, pure, EStateM.pure]
    rfl
end CertiFFI.Card.Walk.Pac
