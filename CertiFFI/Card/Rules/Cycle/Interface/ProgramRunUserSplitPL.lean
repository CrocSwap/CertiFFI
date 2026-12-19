/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunUserSplitP
public import IsaWitness.Cycle.Interface.UserCycleSplitPL

@[expose] public noncomputable section

set_option autoImplicit false

namespace CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle.Proof

/-- **M1a (P5) statement**, E1 over lawful carriers: `CycleKeepsUserSplitP` with `FormAvoidsOkPL`.
`cfgLocs` does not occur in the body; it names the cycle frame the export proof uses
(`PDetermined Pcfg cfgLocs`). -/
def CycleKeepsUserSplitPL (canon : InventoryWitnesses)
    (S Scall : ∀ {α : Type}, State → Call α → Prop) (Pcfg Pcall : State → Prop)
    (_cfgLocs avoidLocs : List Loc) : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
    (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) (t : State) (w : BitVec 32)
    (sF : State),
    S3HypFullG canon inv (seeReset s) c acc → CfgScope (seeReset s) →
    WitnessedRetry inv (seeReset s) c acc → S3RunScope real S inv (seeReset s) →
    S3RetryScope real S inv (seeReset s) →
    __FetchInstr (seeReset s).regs._PC (seeReset s) = .ok (.__A64, w) sF →
    FormAvoidsOkPL Scall Pcall inv avoidLocs w → CycleReadyKept (seeReset s) →
    Pcfg (seeReset s) → UserCycle real inv s t → CycleReadyKept (seeReset t) ∧ Pcfg (seeReset t)

/-- Non-vacuity of `CycleKeepsUserSplitPL` at the card's `real`: as
`CycleKeepsUserSplitPWitness`, with `FormAvoidsOkPL`. -/
def CycleKeepsUserSplitPLWitness (real : Type) [SailReal real] (canon : InventoryWitnesses)
    (S Scall : ∀ {α : Type}, State → Call α → Prop) (Pcfg Pcall : State → Prop)
    (avoidLocs : List Loc) : Prop :=
  ∃ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (w : BitVec 32) (sF : State),
    S3HypFullG canon inv (seeReset s) c acc ∧ CfgScope (seeReset s) ∧
    WitnessedRetry inv (seeReset s) c acc ∧ S3RunScope real S inv (seeReset s) ∧
    S3RetryScope real S inv (seeReset s) ∧
    __FetchInstr (seeReset s).regs._PC (seeReset s) = .ok (.__A64, w) sF ∧
    FormAvoidsOkPL Scall Pcall inv avoidLocs w ∧ CycleReadyKept (seeReset s) ∧ Pcfg (seeReset s)

end CertiFFI.Card.Rules.Std.Cycle
