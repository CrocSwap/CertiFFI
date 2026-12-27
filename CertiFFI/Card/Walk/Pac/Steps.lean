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
public import CertiFFI.Card.Walk.Pac.Program

/-! PACIASP and AUTIASP as whole machine steps. -/
open IsaWitness.Release.Export.Walk (Ready)
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## The steps PACIASP and AUTIASP -/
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


theorem see_twice (a b : Int) (r : Regs) : Register.SEE.set a (Register.SEE.set b r) = Register.SEE.set a r := by
  have h : (r.bank_Int.set .SEE b).set .SEE a = r.bank_Int.set .SEE a := by
    funext x; by_cases hx : x = .SEE <;> simp [RegMap.set, hx]
  show ({ r with bank_Int := (r.bank_Int.set .SEE b).set .SEE a } : Regs) = { r with bank_Int := r.bank_Int.set .SEE a }
  rw [h]
theorem see_get (a : Int) (r : Regs) : Register.SEE.get (Register.SEE.set a r) = a := by
  show (r.bank_Int.set .SEE a) .SEE = a
  simp [RegMap.set]

/-- The library's `case_transfer`, for the second pass of the decoder. -/
theorem above_transfer {see : Int} (f : Form) (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (w : BitVec 32) (hcf : classifyFormAbove see w = some f) (x : D.Fields) (hx : D.encode x = w)
    (Q : Prog → Prop) (hprog : ∀ c ∈ D.cases, Q (c.prog Rat x))
    (d : DecodedForm fullInventory) (hd : classifyAbove fullInventory see w = some d)
    (c : Case d.witness.spec.Fields) (hc : c ∈ d.witness.spec.cases) : Q (c.prog Rat d.fields) := by
  unfold classifyAbove at hd
  rw [hcf] at hd
  dsimp only at hd
  split at hd
  · cases hd
  · rename_i W hinv
    split at hd
    · rename_i hm
      cases hd
      refine canon_transfer I₀ rfl f D hdata W hinv
        (fun F cs enc => Function.Injective enc → ∀ c ∈ cs, ∀ fl : F, enc fl = w → Q (Case.prog c Rat fl)) ?_
        W.spec.encode_inj c hc _ (Classical.choose_spec (W.spec.encode_onto _ hm.1 hm.2))
      intro hinj c0 hc0 fl hfl
      have e : fl = x := hinj (hfl.trans hx.symm)
      subst e
      exact hprog c0 hc0
    · cases hd

def signWord : BitVec 32 := 0xD503233F#32
def checkWord : BitVec 32 := 0xD50323BF#32
local notation "HintIndex" => IsaWitness.Forms.Impl.Forms.System.Hint.form.seeIndex

theorem second_pass : classifyAbove fullInventory HintIndex signWord ≠ none := by
  have hf : classifyFormAbove HintIndex signWord = some IsaWitness.Forms.Impl.Forms.System.PaciaHint.form := by decide +kernel
  unfold classifyAbove
  rw [hf]
  dsimp only
  split
  · rename_i h
    exact absurd h (by
      have : (fullInventory IsaWitness.Forms.Impl.Forms.System.PaciaHint.form).isSome = true := rfl
      intro k; rw [k] at this; cases this)
  · rw [dite_cond_eq_true (eq_true (by decide +kernel))]
    intro h; cases h

/-- The first pass of the decoder on PACIASP: the hint form refers to the signing form. -/
theorem first_pass (d : DecodedForm fullInventory) (hd : classify fullInventory signWord = some d)
    (cs : Case d.witness.spec.Fields) (hc : cs ∈ d.witness.spec.cases) (sX : State) :
    ∃ n z, (cs.prog Rat d.fields).run sX = .error (.User (.Error_See n)) z ∧ z.regs = Register.SEE.set HintIndex sX.regs ∧ z.mem = sX.mem ∧ z.tags = sX.tags := by
  obtain ⟨n, hp⟩ := case_transfer I₀ rfl (real := Rat) (fun _ _ h => h) _ IsaWitness.Forms.Impl.Forms.System.Hint.data rfl
    signWord (by decide +kernel) ⟨3#4, 1#3, by decide +kernel⟩ (by decide +kernel)
    (fun p => ∃ n, p = Lead HintIndex [4018] (.raise fun _ => .Error_See n))
    (by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc1
      · exact ⟨_, rfl⟩
      · rcases List.mem_cons.mp hc1 with rfl | hc2
        · exact ⟨_, rfl⟩
        · cases hc2)
    d hd cs hc
  rw [hp]
  exact ⟨n, _, rfl, rfl, rfl, rfl⟩

/-- **PACIASP**: writes the signed return address to X30 and nothing else the program can see. -/
theorem paciaspStep {s : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w) (enc : signWord = w)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)) (K : Signing (seeReset s).regs)
    (landing : s.regs.PSTATE.BTYPE ≠ 3#2 ∨ BranchOk s) (user : ∀ i, topBit s ≤ i → (s.regs.gpr[30]).getLsbD i = false) :
    ∃ t, SysPost s t (s.regs.gpr.setIfInBounds 30 (linkAt s s.regs.gpr[30] s.regs.SP_EL0)) s.regs.PSTATE.DIT s.regs.PSTATE.SSBS ∧
      Agree kernelLocs (seeReset s).regs (seeReset t).regs := by
  subst w
  refine onlyLinkCycle r (by decide +kernel) sep _ (fun sF sX drawn d cs e s1 hre hcl hc hrun => ?_) fun sF sX sExec drawn d cs hre hform => ?_
  · obtain ⟨n, z, er, hz, -⟩ := first_pass d hcl cs hc sX
    rw [er] at hrun; cases hrun
    rw [hz, see_get]; exact second_pass
  obtain ⟨hcs, -, ⟨hcl, rfl⟩ | ⟨d0, c0, e, hcl0, hc0, -, hrun0, -, habove, -⟩⟩ := hform
  · obtain ⟨n, z, er, -⟩ := first_pass d hcl cs hcs sExec
    exact .inr ⟨n, z, er⟩
  obtain ⟨n, z0, er, hz0, hm0, -⟩ := first_pass d0 hcl0 c0 hc0 sX
  rw [er] at hrun0; cases hrun0
  rw [hz0, see_get] at habove
  left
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
  have finish : ∀ (y : State) (b' : Bool), y.regs = Register.BTypeCompatible.set b' z.regs → y.mem = sX.mem →
      ∃ u, (SignProg).run y = .ok () u ∧ u.mem = sX.mem ∧
        Only30 (s.regs.gpr.setIfInBounds 30 (linkAt s s.regs.gpr[30] s.regs.SP_EL0)) sX.regs u.regs := by
    intro y b' hy hm
    rw [zr] at hy
    obtain ⟨c, hn, S, cfg, free, Q, hg, hs, hgX, -⟩ := reached r K hre k b' hy
    have E := IsaWitness.ModelIface.Step.Pac.pacia_call S cfg free s.regs.gpr[30] s.regs.SP_EL0 (by rw [← hn]; exact user)
    rw [signed_same Q, ← hn] at E
    obtain ⟨u, a, go, mem, e⟩ := sign_run (z := y) S.pauth (by simp only [hg, hs]; exact E)
    refine ⟨u, go, mem.trans hm, ?_⟩
    rw [e, hy, ← hgX]
    exact only30 k b' a _ sX.regs
  cases b
  · exact finish z (Register.BTypeCompatible.get z.regs) (btc_self _).symm hm0
  · obtain ⟨y, b', go, hy, hm, good, -⟩ := prepare_run (Pad true SignProg) z
    obtain ⟨u, ru, rest⟩ := finish y b' hy (hm.trans hm0)
    refine ⟨u, ?_, rest⟩
    refine (show _ = (Prepare (Pad true SignProg)).run z from rfl).trans (go.trans ((pad_run fun _ => ?_).trans ru))
    refine landing.elim (fun landing => ?_) fun bt => no_bti r bt hre k b' (zr ▸ hy)
    obtain ⟨-, -, -, -, -, -, -, -, -, ps⟩ := reached r K hre k b' (zr ▸ hy)
    unfold btiFault
    by_cases h0 : s.regs.PSTATE.BTYPE = 0#2
    · rw [ps, h0]; simp
    · have zp : z.regs.PSTATE = s.regs.PSTATE := by rw [← ps, hy]; rfl
      have : Register.BTypeCompatible.get y.regs = true := by
        rw [hy, good (by rw [zp]; exact landing) (by rw [zp]; exact h0)]; rfl
      rw [this]; simp

/-- **AUTIASP** on an address that PACIASP signed with the same stack pointer: X30 holds the old address again. -/
theorem autiaspStep {s : State} {pc : BitVec 64} {w : BitVec 32} (r : Ready s pc w) (enc : checkWord = w) (bt : BranchOk s)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)) (K : Signing (seeReset s).regs)
    {p : BitVec 64} (user : ∀ i, topBit s ≤ i → p.getLsbD i = false) (link : s.regs.gpr[30] = linkAt s p s.regs.SP_EL0) :
    ∃ t, SysPost s t (s.regs.gpr.setIfInBounds 30 p) s.regs.PSTATE.DIT s.regs.PSTATE.SSBS ∧
      Agree kernelLocs (seeReset s).regs (seeReset t).regs := by
  subst w
  suffices main : ∀ sF sX drawn (d : DecodedForm fullInventory) (cs : Case d.witness.spec.Fields),
      ReachExec (seeReset s) sF sX drawn checkWord → classify fullInventory checkWord = some d → cs ∈ d.witness.spec.cases →
      ∃ u, (cs.prog Rat d.fields).run sX = .ok () u ∧ u.mem = sX.mem ∧ Only30 (s.regs.gpr.setIfInBounds 30 p) sX.regs u.regs by
    refine onlyLinkCycle r (by decide +kernel) sep _ (fun sF sX drawn d cs e s1 hre hcl hc hrun => ?_) fun sF sX sExec drawn d cs hre hform => ?_
    · obtain ⟨u, er, -⟩ := main sF sX drawn d cs hre hcl hc
      rw [er] at hrun; cases hrun
    · obtain ⟨hcs, -, ⟨hcl, rfl⟩ | ⟨d0, c0, e, hcl0, hc0, -, hrun0, -⟩⟩ := hform
      · exact .inl (main sF sExec drawn d cs hre hcl hcs)
      · obtain ⟨u, er, -⟩ := main sF sX drawn d0 c0 hre hcl0 hc0
        rw [er] at hrun0; cases hrun0
  intro sF sX drawn d cs hre hcl hcs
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
  have hz : z.regs = Register.BTypeCompatible.set (Register.BTypeCompatible.get z.regs) z.regs := (btc_self _).symm
  obtain ⟨c, hn, S, cfg, free, Q, hg, hs, hgX, -⟩ := reached r K hre k _ hz
  have E := IsaWitness.ModelIface.Step.Pac.autia_call S cfg free p s.regs.SP_EL0 (by rw [← hn]; exact user)
  rw [signed_same Q, ← hn] at E
  obtain ⟨u, a, go, mem, e⟩ := check_run (z := z) S.pauth (by simp only [hg, hs]; rw [link]; exact E)
  refine ⟨u, ?_, mem, ?_⟩
  · refine (show _ = (Pad b CheckProg).run z from rfl).trans ((pad_run fun _ => ?_).trans go)
    obtain ⟨_, _, _, B⟩ := r.start
    exact site_bti IsaWitness.Export.S4.s4_fetchInstr k B.H hre bt
  · rw [e, hz, ← hgX]
    exact only30 k _ a _ sX.regs
end CertiFFI.Card.Walk.Pac
end
