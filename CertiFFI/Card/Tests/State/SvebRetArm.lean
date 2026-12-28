/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SvebRetArm
public import CertiFFI.Card.Tests.State.CycleKeepsUserSplitPLWitness

open IsaWitness.Release.Export.SvebM1b (site_bti)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms.Impl
set_option autoImplicit false

section witness
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open CertiFFI.Card.Tests.State.W11 IsaWitness.ModelIface.Arch.S3Fetch
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

/-- **Satisfiability of `ret_arm`'s RET premise.** At the W11 start state (its cycle-start bundle
from the L1 premise groups) PSTATE.BTYPE is 0, so no BTI fault arises at any SEE-set executing
state of any word: `ret_arm`'s `hbti` holds there (`site_bti`). -/
theorem ret_bti_witness [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG IsaWitness.Release.Export.FormInventory.fullInventory
        IsaWitness.Release.Export.FormInventory.fullInventory st c acc ∧
      ∀ (w : BitVec 32) (see : Int) (s0 : State), (∃ sF drawn, ReachExec st sF s0 drawn w) →
        ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := by
  obtain ⟨c, acc, run, good, ls⟩ := fetch
  have start : OSWitness.Deploy.Execution.Assumptions.L1CycleStartPremises357S
      IsaWitness.Release.Export.FormInventory.fullInventory
      IsaWitness.Release.Export.FormInventory.fullInventory st c acc :=
    ⟨chip, maintained, code good ls, run⟩
  have H := OSWitness.Deploy.Execution.Proof.l1CycleStart357S_toS3HypFullG start
  refine ⟨c, acc, H, fun w see s0 ⟨sF, drawn, reach⟩ s' hs' => ?_⟩
  have hb := site_bti hS4 see H reach (.inl rfl)
  have : btiFault s' = btiFault { s0 with regs := Register.SEE.set see s0.regs } := by
    unfold btiFault; rw [hs']
  rw [this]; exact hb
end witness

end CertiFFI.Card.Rules.Release.Export.SvebM1b
