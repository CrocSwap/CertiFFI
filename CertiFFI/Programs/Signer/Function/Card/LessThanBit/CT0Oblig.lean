/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Labels

/-!
# `LessThanBit.CT0Oblig`: the per-index labels of the CT0 chain and the delegated obligations

Labels (tworun's O9b design):
* `ltbLab … k` (in `CT0`): the cycle-boundary label before word `k`.
* `ltbL0 … k`: the post-`seeReset` start label of word `k`'s instruction step: the `aluLab` of
  `ltbPub k` (inv `NoBti`, from `ProfInv`) with `LtbScope k ∧ SEE = -1`.
* `ltbE … k`: the end label of word `k`'s step: `ltbPub (k + 1)` with the PC-free `LtbCore`.
  A single-run fact (`O13a`) upgrades it to `ltbLab (k + 1)` (`StepPair.upgrade`).

Obligations, stated as `Prop`s (no proofs here):
* `O3Stmt` (hsee): the SEE reset maps related boundary pairs to related start pairs.
* `O13aStmt`: each run's cycle from `LtbScope k` ends in `LtbScope (k + 1)` (words 0..33), and
  word 34 (`RET`) ends in `LtbCore` with PC = the entry `x30`.
* `O13bStmt`: related start pairs agree on every walk-read register (`WalkRegsEq`), for the fetch
  (launch-1's weak form).
-/

@[expose] public section
open Sail ArmFull IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Std.UserView IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
set_option autoImplicit false

variable (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs)

/-- The PC-free part of the scope: `LtbScope` without the PC and the entry-only `x0`/`x1`. -/
def LtbCore (s : State) : Prop :=
  CodeImage base s ∧ WalkBase r0 s ∧ LimbPAs pa sec s ∧ LimbPAs pb sec s ∧
  Debug.Off s ∧ Debug.UserCtx s ∧ featureAt s.regs .FEAT_NMI = false ∧
  IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs ∧
  featureAt s.regs .FEAT_TME = false ∧ BttNotReset s.regs ∧ EdesrZero s.regs ∧
  FetchReady (fun p => ¬ sec p) s ∧ IsaWitness.Forms.TwoRun.ProfInv s.regs ∧
  featureAt s.regs .FEAT_PMUv3_ICNTR = false

/-- The post-`seeReset` start label of word `k`'s instruction step. -/
noncomputable def ltbL0 (k : Nat) : SLab where
  lab := IsaWitness.Forms.TwoRun.aluLab (ltbPub k) (fun p => ¬ sec p)
  sinv := fun s => LtbScope base pa pb sec r0 k s ∧ Register.SEE.get s.regs = -1

/-- The end label of word `k`'s instruction step (PC-free). -/
noncomputable def ltbE (k : Nat) : SLab where
  lab := (ltbLab base pa pb sec r0 (k + 1)).lab
  sinv := LtbCore base pa pb sec r0

/-- **O3 (hsee).** -/
def O3Stmt : Prop :=
  ∀ k, k < 35 → ∀ s s' : State, SLow (ltbLab base pa pb sec r0 k) s s' →
    SLow (ltbL0 base pa pb sec r0 k) (seeReset s) (seeReset s')

/-- **O13a (single-run scope closure, incl. the `WalkBase` census).** -/
def O13aStmt (real : Type) [SailReal real] (inv : InventoryWitnesses) : Prop :=
  (∀ k, k < 34 → ∀ s t : State, LtbScope base pa pb sec r0 k s → UserCycle real inv s t →
    LtbScope base pa pb sec r0 (k + 1) t) ∧
  (∀ s t : State, LtbScope base pa pb sec r0 34 s → UserCycle real inv s t →
    LtbCore base pa pb sec r0 t ∧ t.regs._PC = s.regs.gpr[30])

/-- **O13b (walk agreement of related start pairs).** -/
def O13bStmt : Prop :=
  ∀ k, k < 35 → ∀ s s' : State, SLow (ltbL0 base pa pb sec r0 k) s s' →
    IsaWitness.ModelIface.Step.TwoRun.WalkCongr.WalkRegsEq s.regs s'.regs

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
