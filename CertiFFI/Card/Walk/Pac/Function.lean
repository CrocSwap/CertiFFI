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
public import CertiFFI.Card.Walk.Pac.Keeps
public import CertiFFI.Card.Walk.Pac.Empty

/-! A signed function with any body that has a contract. -/
open IsaWitness.Release.Export.S3RebuildCfg (rebuildLocs)
open IsaWitness.Release.Export.SvebM1b (eretTop)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp)
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## A function that signs, with any body -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Pac
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Std.TwoRun
open IsaWitness.Std.Cycle.InstrFrame
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.S3RebuildMem
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export.SvebM1b (eretTop)
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Walk.Region
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

/-- `bti` as a step for the tool, in the form of the library's `stepNop`. It asks nothing about signing. -/
theorem stepBtiTimed {E : Env} (good : E.Safe) (det : CodeDet E.code) {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)} {V : Bytes}
    (x : IsaWitness.Forms.Impl.Forms.Branch.BTI.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (ne : w.extractLsb' 12 20 ≠ eretTop) (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some IsaWitness.Forms.Impl.Forms.Branch.BTI.form)
    (enc : IsaWitness.Forms.Impl.Forms.Branch.BTI.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp fl V) := by
  rintro s ⟨atPC, w', mem', cur⟩ hSt
  obtain rfl : w' = w := det pc w' w mem' mem
  obtain ⟨t, post, -⟩ := btiForm cur.ready cur.bt cur.sep x.hint cf enc ne
  have hp : t.regs._PC = nextPC := by rw [post.pc, atPC, hnext]
  obtain ⟨sys, hAt'⟩ := stepSysNoWriteOfPost good mem nextMem atPC cur post hp
  have go := sys.toRun post.dit post.ssbs
  refine ⟨t, .succ post.cycle (.zero _), go, hAt', hSt.1.trans go.walk, post.gpr.trans hSt.2.1, post.sp.trans hSt.2.2.1,
    flagsMatch_of_eq hSt.2.2.2.1 post.flags.1 post.flags.2.1 post.flags.2.2.1 post.flags.2.2.2, ?_⟩
  intro q hu
  rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, post.frame q hu.low, hSt.2.2.2.2 q hu]

theorem stepBti {E : Env} (good : E.Safe) (det : CodeDet E.code) {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)} {V : Bytes}
    (x : IsaWitness.Forms.Impl.Forms.Branch.BTI.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (ne : w.extractLsb' 12 20 ≠ eretTop) (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some IsaWitness.Forms.Impl.Forms.Branch.BTI.form)
    (enc : IsaWitness.Forms.Impl.Forms.Branch.BTI.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp fl V) (atState s₀ g sp fl V) :=
  Timed.forget (stepBtiTimed good det x mem nextMem ne hnext cf enc)

/-- At every place where a run in `E` can execute stands a word that keeps the key. That includes the caller's code in `E`. -/
def KeyText (E : Env) : Prop := ∀ p, E.region p → p ≠ E.ret → p.toNat % 4 = 0 → ∃ w, E.code p w ∧ KeyOk w

/-- `s` has the same key and settings as `s₀`. -/
def SameKey (s₀ s : State) : Prop :=
  Agree rebuildLocs (seeReset s₀).regs (seeReset s).regs ∧ Agree kernelLocs (seeReset s₀).regs (seeReset s).regs

/-- **A contract over such a text also keeps the key**: proofs made with the existing step rules need no change. -/
theorem contract_keeps {E : Env} (words : KeyText E) {a b : BitVec 64} {P Q : State → Prop} {s₀ : State}
    (K : Signing (seeReset s₀).regs) (c : Contract E a b P Q) :
    Contract E a b (fun s => P s ∧ SameKey s₀ s) (fun t => Q t ∧ SameKey s₀ t) := by
  rintro s here ⟨p, k1, k2⟩
  obtain ⟨n, t, go, there, q⟩ := c s here p
  exact ⟨n, t, go, there, q, agree_comp k1 go.agree, agree_comp k2 (run_keeps words go (signing_keeps k2 K))⟩

/-- **A signed function with any body.** `paciasp; body; autiasp; ret`: the body is any code with a contract that brings
back X30 and the stack pointer (it may store X30 on the stack and load it again). Then the function returns to its caller.
The body may use that the key is unchanged, so it may itself call functions that sign (`signedFunction` has this form again).
Asked for: the text holds only words of `KeyText`, the settings of `Signing`, and a return address without high bits. -/
theorem signedFunction {E : Env} (good : E.Safe) (det : CodeDet E.code) (words : KeyText E) {pc stop back : BitVec 64} {bodyW backW : BitVec 32}
    {s₀ : State} {g g' : Vector (BitVec 64) 31} {sp : BitVec 64} {fl fl' : Option (BitVec 4)} {V V' : Bytes}
    (c0 : E.code pc signWord) (c1 : E.code (pc + 4#64) bodyW)
    (body : Contract E (pc + 4#64) stop (fun s => atState s₀ (g.setIfInBounds 30 (linkAt s₀ back sp)) sp fl V s ∧ SameKey s₀ s) (atState s₀ g' sp fl' V'))
    (kept : g'[30] = linkAt s₀ back sp)
    (c2 : E.code stop checkWord) (c3 : E.code (stop + 4#64) 0xD65F03C0#32)
    (caller : E.code back backW) (lr : g[30] = back) (low : back.toNat < 2 ^ 55)
    (K : Signing (seeReset s₀).regs) (user : ∀ i, topBit s₀ ≤ i → back.getLsbD i = false) :
    Contract E pc back (fun s => atState s₀ g sp fl V s ∧ SameKey s₀ s)
      (fun t => atState s₀ (g'.setIfInBounds 30 back) sp none V' t ∧ SameKey s₀ t) := by
  have s1 := stepPaciasp (s₀ := s₀) (g := g) (sp := sp) (fl := fl) (V := V) good det c0 c1 rfl K (by rw [lr]; exact user)
  rw [lr] at s1
  have s2 := contract_keeps words K body
  have s3 := stepAutiasp (s₀ := s₀) (g := g') (sp := sp) (p := back) (fl := fl') (V := V') good det c2 c3 rfl K user kept
  have s4 := contract_keeps words K (OpStep.stepRet (s₀ := s₀) (g := g'.setIfInBounds 30 back) (sp := sp) (fl := fl') (V := V') good det ⟨30#5⟩ c3 caller
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) low (by simp))
  exact (s1.seq ((s2.conseq (fun _ h => ⟨h, h.2⟩) fun _ h => h).seq s3)).seq s4
end CertiFFI.Card.Walk.Pac
end
