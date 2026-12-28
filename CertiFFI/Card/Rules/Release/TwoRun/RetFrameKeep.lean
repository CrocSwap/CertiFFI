/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunRetFrameKeep
public import IsaWitness.Release.Export.TwoRunRetFrameKeepDefs
public import IsaWitness.Release.Export.TwoRunRetWordInv
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.ReadyCfgFrame
public import CertiFFI.Card.Rules.Release.TwoRun.ViewKeep
public import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
public import IsaWitness.ModelIface.Arch.Export.QuietPoll

/-! # `Release.TwoRun.RetFrameKeep`: frames along a `RET` step (D2122 E-ret, E-frame for `RetFrame`)

`RetFrame s t` changes registers only on `retFp`, keeps memory and gives `StepReady t`. Along it:
* `retFrame_agree`: `s` and `t` agree on every location list disjoint from `retFp` (the card
  checks the disjointness by `decide`);
* `featureAt`, `ProfInv`, `ProfOffInv`, implementation parameters, census and `QuietPend` are
  kept (none reads a `retFp` location);
* `cfgAt` is kept (`rebuildLocs` avoids `retFp`), hence `ViewKeep s t` (code, read and leaf views);
* `PSTATE`, `BrbeOffR` and every register bank entry off `retFp` are kept;
* the `StepReady` facts of `t` (`Debug.Off`, `Debug.UserCtx`, `BttNotReset`, `EdesrZero`,
  `EmulatorTerminationOff`).
`retBase_stepInv`: the readiness base `RetBase` alone is a closure record; `RetStepInv.and` conjoins
a part kept along `RetFrame`; `RetStepInv.of_parts` builds the record from card-level parts.
Not a CT0 claim.
-/

open IsaWitness.Release.TwoRun.RetWord (retFrame_cfgAt)
@[expose] public section
open Sail ArmFull IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.UserView (StepReady)
namespace CertiFFI.Card.Rules.Release.TwoRun.RetWord
open IsaWitness.Release.TwoRun.RetWord
open IsaWitness.Release.TwoRun
set_option autoImplicit false

local macro "retfp_cases" : tactic => `(tactic| (
  simp only [Indep, retFp, CycleAmbient, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true]
  and_intros))

variable {s t : State}

/-! ## Register banks off `retFp` -/

section Banks
variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]

end Banks

theorem retFrame_viewKeep [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts] (h : RetFrame s t) :
    CertiFFI.Card.Rules.Release.TwoRun.ViewKeep.ViewKeep s t :=
  CertiFFI.Card.Rules.Release.TwoRun.ViewKeep.viewKeep_of_cfg_mem (retFrame_cfgAt h) h.1

/-! ## The readiness base -/

end CertiFFI.Card.Rules.Release.TwoRun.RetWord
