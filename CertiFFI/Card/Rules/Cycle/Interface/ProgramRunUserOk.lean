/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunUser
public import IsaWitness.Cycle.Interface.UserCycleOk

@[expose] public noncomputable section

set_option autoImplicit false

namespace CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle.Proof

/-- **M1a (P5) statement**: `CycleKeepsUser` with `FormAvoidsOk S P`. `SEE ∉ cfgLocs`. The export
fixes `P` (the three debug counts `≠ -1`, since `DebugResourcesWellFormed` admits `-1`;
and no transaction, `¬FEAT_TME ∨ TSTATE.depth = 0`), with `PDetermined P cfgLocs`. Halting debug
events are framed by `CallOkUnder`'s error clause, not excluded by `P` (EDSCR is not in
`cfgLocs`). `P` is assumed at `seeReset s` and
concluded at `seeReset t`, so a card chains it with `CycleReadyKept`; the proof carries it to every
call site by the frame on its determining locations. -/
def CycleKeepsUserOk (canon : InventoryWitnesses) (S : ∀ {α : Type}, State → Call α → Prop)
    (P : State → Prop) (cfgLocs : List Loc) : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
    (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) (t : State) (w : BitVec 32)
    (sF : State),
    S3HypFullG canon inv (seeReset s) c acc → CfgScope (seeReset s) →
    WitnessedRetry inv (seeReset s) c acc → S3RunScope real S inv (seeReset s) →
    S3RetryScope real S inv (seeReset s) →
    __FetchInstr (seeReset s).regs._PC (seeReset s) = .ok (.__A64, w) sF →
    FormAvoidsOk S P inv cfgLocs w → CycleReadyKept (seeReset s) → P (seeReset s) →
    UserCycle real inv s t → CycleReadyKept (seeReset t) ∧ P (seeReset t)

/-- Non-vacuity of `CycleKeepsUserOk canon S P cfgLocs` at the card's `real`: some SEE-reset state
meets every hypothesis, the run scopes included (reviewer-2), for a word whose forms meet
`FormAvoidsOk S P`. -/
def CycleKeepsUserOkWitness (real : Type) [SailReal real] (canon : InventoryWitnesses)
    (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop) (cfgLocs : List Loc) : Prop :=
  ∃ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (w : BitVec 32) (sF : State),
    S3HypFullG canon inv (seeReset s) c acc ∧ CfgScope (seeReset s) ∧
    WitnessedRetry inv (seeReset s) c acc ∧ S3RunScope real S inv (seeReset s) ∧
    S3RetryScope real S inv (seeReset s) ∧
    __FetchInstr (seeReset s).regs._PC (seeReset s) = .ok (.__A64, w) sF ∧
    FormAvoidsOk S P inv cfgLocs w ∧ CycleReadyKept (seeReset s) ∧ P (seeReset s)

end CertiFFI.Card.Rules.Std.Cycle
