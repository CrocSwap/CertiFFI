/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.BranchDefs
public import CertiFFI.Card.Rules.Release.Export.LineCert.Defs
public import IsaWitness.Release.Export.KitBranchStep
public import IsaWitness.Release.Export.KitBranchFrame
/-!
# `Release.TwoRun.CalleeSummary.Step.Branch`: direct-branch steps of a trace (D2309 B3)

The LineCert wrappers of `KitBranchStep` that a fixed-trace callee run (`CalleeSummary.Trace`)
needs, in the style of `LineCert.Bl`: from `Ready k (seeReset s)` at an index whose word is the
branch, one user cycle lands at the branch's successor with the GPR file kept.

* `bStep` (`B imm26`): the target.
* `bcondStep` (`B.cond`): the target if `cond` holds of `s`'s PSTATE, else `PC + 4`.
* `cbzStep` (`CBZ`): the target if the operand is zero, else `PC + 4`.

The sites (`siteB`, `siteBcond`, `siteCbz`) are `siteBl`'s: no BTI fault at the SEE-set reach
states of the form.
-/
open IsaWitness.Release.Export.KitBranch (b_gpr_K bcond_gpr_K bcond_userV1_K cbz_gpr_K)
open IsaWitness.Release.Export.SvebM1b (UserKeptV1 kit_hend_of)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.KitBranch

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
open CertiFFI.Card.Rules.Release.Export.LineCert
set_option linter.unusedSectionVars false
set_option autoImplicit false

section Branch
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
  (words : Nat → BitVec 32) (Site : Nat → State → Prop)

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

/-- **The B step** at index `k`: the target, the GPR file kept. -/
theorem bStep (k : Nat) (x : BitVec 26) (s t : State)
    (hcf : classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.Branch.B.form)
    (hx : IsaWitness.Forms.Impl.Forms.Branch.B.encode x = words k)
    (hsb : ∀ u, Site k u → siteB (words k) u)
    (hlow : (IsaWitness.Forms.Impl.Forms.Branch.B.target x s.regs).toNat < 2 ^ 55)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    t.regs._PC = IsaWitness.Forms.Impl.Forms.Branch.B.target x s.regs ∧
      t.regs.gpr = s.regs.gpr := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨hpc, hg, -, -⟩ := b_gpr_K I hI hCL hS4 hP hClean hDraws H hcyc hel (words k) hf hcf x hx
    (hsb _ hsite) hlow hend
  exact ⟨hpc, hg⟩

/-- **The B.cond step** at index `k`: the target if `cond` holds, else `PC + 4`; GPRs kept. -/
theorem bcondStep (k : Nat) (x : IsaWitness.Forms.Impl.Forms.Branch.BCond.Fields) (s t : State)
    (hcf : classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.Branch.BCond.form)
    (hx : IsaWitness.Forms.Impl.Forms.Branch.BCond.encode x = words k)
    (hsb : ∀ u, Site k u → siteBcond (words k) u)
    (hlow : (IsaWitness.Forms.Impl.Forms.Branch.Cond.target x.imm19 s.regs).toNat < 2 ^ 55)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    t.regs._PC = (if IsaWitness.Forms.Impl.Forms.Conditional.holds x.cond s.regs.PSTATE then
        IsaWitness.Forms.Impl.Forms.Branch.Cond.target x.imm19 s.regs else s.regs._PC + 4#64) ∧
      t.regs.gpr = s.regs.gpr := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨hpc, hg, -, -⟩ := bcond_gpr_K I hI hCL hS4 hP hClean hDraws H hcyc hel (words k) hf hcf
    x hx (hsb _ hsite) hlow hend
  exact ⟨hpc, hg⟩

/-- **The B.cond step with its frames** at index `k`: `bcondStep`, the user registers kept
(`UserKeptV1`), and the executing state's reach with `t`'s memory. -/
theorem bcondStepF (k : Nat) (x : IsaWitness.Forms.Impl.Forms.Branch.BCond.Fields) (s t : State)
    (hcf : classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.Branch.BCond.form)
    (hx : IsaWitness.Forms.Impl.Forms.Branch.BCond.encode x = words k)
    (hsb : ∀ u, Site k u → siteBcond (words k) u)
    (hlow : (IsaWitness.Forms.Impl.Forms.Branch.Cond.target x.imm19 s.regs).toNat < 2 ^ 55)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    t.regs._PC = (if IsaWitness.Forms.Impl.Forms.Conditional.holds x.cond s.regs.PSTATE then
        IsaWitness.Forms.Impl.Forms.Branch.Cond.target x.imm19 s.regs else s.regs._PC + 4#64) ∧
      t.regs.gpr = s.regs.gpr ∧ UserKeptV1 s.regs t.regs ∧
      ∃ sExec, (∃ sF drawn, ReachExec (seeReset s) sF sExec drawn (words k)) ∧
        t.mem = sExec.mem := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨hpc, hg, -, hm⟩ := bcond_gpr_K I hI hCL hS4 hP hClean hDraws H hcyc hel (words k) hf hcf
    x hx (hsb _ hsite) hlow hend
  have hu := bcond_userV1_K I hI hCL hS4 hP hClean hDraws H hcyc hel (words k) hf hcf x hx
    (hsb _ hsite) hend
  exact ⟨hpc, hg, hu, hm⟩

/-- **The CBZ step** at index `k`: the target if the operand is zero, else `PC + 4`; GPRs kept. -/
theorem cbzStep (k : Nat) (x : IsaWitness.Forms.Impl.Forms.Branch.CBZ.Fields) (s t : State)
    (hcf : classifyForm (words k) = some IsaWitness.Forms.Impl.Forms.Branch.CBZ.form)
    (hx : IsaWitness.Forms.Impl.Forms.Branch.CBZ.encode x = words k)
    (hsb : ∀ u, Site k u → siteCbz (words k) u)
    (hlow : (IsaWitness.Forms.Impl.Forms.Branch.Compare.target x.imm19 s.regs).toNat < 2 ^ 55)
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    t.regs._PC = (if IsZero (IsaWitness.Forms.Impl.Forms.Branch.Compare.operand x.sf x.Rt.toNat
        s.regs) then IsaWitness.Forms.Impl.Forms.Branch.Compare.target x.imm19 s.regs
        else s.regs._PC + 4#64) ∧
      t.regs.gpr = s.regs.gpr := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨hpc, hg, -, -⟩ := cbz_gpr_K I hI hCL hS4 hP hClean hDraws H hcyc hel (words k) hf hcf
    x hx (hsb _ hsite) hlow hend
  exact ⟨hpc, hg⟩

end Branch
end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
