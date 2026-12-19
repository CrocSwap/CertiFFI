/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRun
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.V2

@[expose] public noncomputable section

set_option autoImplicit false

namespace CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle.Proof


/-- **M1a (P5) statement.** For the configuration-location list `cfgLocs` fixed by P5, the
canonical inventory `canon` and the run scope `S` (as in `S3ClassifiedV2G canon S`; proved at
`s3Canon` and `LandScopeQ357S`): under exactly the hypotheses a card passes to S3 for this cycle
(`S3HypFullG`, `CfgScope`, `WitnessedRetry`, `S3RunScope`), a cycle whose fetched word's forms
avoid `cfgLocs` keeps `CycleReadyKept` (the caller, D1746). -/
def CycleKeepsS3 (canon : InventoryWitnesses) (S : ∀ {α : Type}, State → Call α → Prop)
    (cfgLocs : List Loc) : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
    (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) (t : State) (w : BitVec 32)
    (sF : State),
    S3HypFullG canon inv s c acc → CfgScope s → WitnessedRetry inv s c acc →
    S3RunScope real S inv s →
    __FetchInstr s.regs._PC s = .ok (.__A64, w) sF →
    FormAvoids inv cfgLocs w → CycleReadyKept s → InstrCycle real inv s t → CycleReadyKept t

/-- Step safety for a code region (M1b', D1746): every `.instr` cycle from an invariant state at a
region PC reaches an invariant state at `ret`, or at a region PC with a smaller rank. No
existential: the join follows the real run's own cycles, so no interrupt oracle is needed. -/
def StepSafe (real : Type) [SailReal real] (inv : InventoryWitnesses)
    (I : BitVec 64 → State → Prop) (inRegion : BitVec 64 → Prop)
    (rank : BitVec 64 → State → Nat) (ret : BitVec 64) : Prop :=
  ∀ pc s t, inRegion pc → s.regs._PC = pc → I pc s → InstrCycle real inv s t →
    I t.regs._PC t ∧ (t.regs._PC = ret ∨ (inRegion t.regs._PC ∧ rank t.regs._PC t < rank pc s))

/-- Step progress under an oracle `Q` (for the card: no interrupt over the choice state): an
invariant state at a region PC has a next `.instr` cycle. -/
def StepProg (real : Type) [SailReal real] (inv : InventoryWitnesses)
    (I : BitVec 64 → State → Prop) (inRegion : BitVec 64 → Prop) (Q : State → Prop) : Prop :=
  ∀ pc s, inRegion pc → s.regs._PC = pc → I pc s → Q s → ∃ t, InstrCycle real inv s t

/-- `.instr` cycles keep the oracle `Q` (the choice state is not changed by a cycle). -/
def OracleKept (real : Type) [SailReal real] (inv : InventoryWitnesses) (Q : State → Prop) :
    Prop :=
  ∀ s t, InstrCycle real inv s t → Q s → Q t

/-- The split implies the step facts of `EntryToReturn` for `I ∧ Q` (`stepSplitGivesFacts`). -/
def StepSplitGivesFacts : Prop :=
  ∀ (real : Type) [SailReal real] (inv : InventoryWitnesses) (I : BitVec 64 → State → Prop)
    (inRegion : BitVec 64 → Prop) (rank : BitVec 64 → State → Nat) (ret : BitVec 64)
    (Q : State → Prop),
    StepSafe real inv I inRegion rank ret → StepProg real inv I inRegion Q →
    OracleKept real inv Q → StepFacts real inv (fun pc s => I pc s ∧ Q s) inRegion rank ret

end CertiFFI.Card.Rules.Std.Cycle
