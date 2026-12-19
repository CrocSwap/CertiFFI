/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunS3
public import IsaWitness.Cycle.Interface.UserCycle

@[expose] public noncomputable section

set_option autoImplicit false

namespace CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle.Proof

/-- Non-vacuity of `CycleKeepsUser canon S cfgLocs`: some SEE-reset state meets its hypotheses
for some fetched word whose forms avoid `cfgLocs` (e.g. the ADD pilot). Proved alongside the
final `cycleKeepsUser` at the release `cfgLocs`. -/
def CycleKeepsUserWitness (canon : InventoryWitnesses) (cfgLocs : List Loc) : Prop :=
  ∃ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (w : BitVec 32) (sF : State),
    S3HypFullG canon inv (seeReset s) c acc ∧ CfgScope (seeReset s) ∧
    WitnessedRetry inv (seeReset s) c acc ∧
    __FetchInstr (seeReset s).regs._PC (seeReset s) = .ok (.__A64, w) sF ∧
    FormAvoids inv cfgLocs w ∧ CycleReadyKept (seeReset s)

/-- `n` consecutive steps of a step relation. With `UserCycle`, consecutive cycles chain through
the D306 SEE reset, as CT's `BoundaryRun` does. -/
inductive RunG (step : State → State → Prop) : Nat → State → State → Prop where
  | zero (s : State) : RunG step 0 s s
  | succ {n : Nat} {s u t : State} : step s u → RunG step n u t → RunG step (n + 1) s t

/-- Step safety for a code region, for a step relation. -/
def StepSafeG (step : State → State → Prop) (I : BitVec 64 → State → Prop)
    (inRegion : BitVec 64 → Prop) (rank : BitVec 64 → State → Nat) (ret : BitVec 64) : Prop :=
  ∀ pc s t, inRegion pc → s.regs._PC = pc → I pc s → step s t →
    I t.regs._PC t ∧
      (t.regs._PC = ret ∨ (inRegion t.regs._PC ∧ rank t.regs._PC t < rank pc s))

/-- Step progress under an oracle `Q`, for a step relation. -/
def StepProgG (step : State → State → Prop) (I : BitVec 64 → State → Prop)
    (inRegion : BitVec 64 → Prop) (Q : State → Prop) : Prop :=
  ∀ pc s, inRegion pc → s.regs._PC = pc → I pc s → Q s → ∃ t, step s t

/-- Steps keep the oracle `Q`. -/
def OracleKeptG (step : State → State → Prop) (Q : State → Prop) : Prop :=
  ∀ s t, step s t → Q s → Q t

/-- Step facts (safety with progress) for a step relation. -/
def StepFactsG (step : State → State → Prop) (I : BitVec 64 → State → Prop)
    (inRegion : BitVec 64 → Prop) (rank : BitVec 64 → State → Nat) (ret : BitVec 64) : Prop :=
  ∀ pc s, inRegion pc → s.regs._PC = pc → I pc s →
    ∃ t, step s t ∧ I t.regs._PC t ∧
      (t.regs._PC = ret ∨ (inRegion t.regs._PC ∧ rank t.regs._PC t < rank pc s))

/-- **M1b (entry to return), for a step relation.** -/
def EntryToReturnG : Prop :=
  ∀ (step : State → State → Prop) (I : BitVec 64 → State → Prop)
    (inRegion : BitVec 64 → Prop) (rank : BitVec 64 → State → Nat) (ret : BitVec 64) (s : State),
    StepFactsG step I inRegion rank ret → inRegion s.regs._PC → I s.regs._PC s →
    ∃ n t, RunG step n s t ∧ t.regs._PC = ret ∧ I ret t

/-- The split gives the step facts for `I ∧ Q`, for a step relation. -/
def StepSplitG : Prop :=
  ∀ (step : State → State → Prop) (I : BitVec 64 → State → Prop)
    (inRegion : BitVec 64 → Prop) (rank : BitVec 64 → State → Nat) (ret : BitVec 64)
    (Q : State → Prop),
    StepSafeG step I inRegion rank ret → StepProgG step I inRegion Q → OracleKeptG step Q →
    StepFactsG step (fun pc s => I pc s ∧ Q s) inRegion rank ret

end CertiFFI.Card.Rules.Std.Cycle
