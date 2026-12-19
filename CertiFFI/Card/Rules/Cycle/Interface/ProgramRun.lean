/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.InstrCycle

@[expose] public noncomputable section

set_option autoImplicit false

namespace CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle.Proof

/-- `n` consecutive `.instr` cycles. -/
inductive InstrRun (real : Type) [SailReal real] (inv : InventoryWitnesses) :
    Nat → State → State → Prop where
  | zero (s : State) : InstrRun real inv 0 s s
  | step {n : Nat} {s u t : State} : InstrCycle real inv s u → InstrRun real inv n u t →
      InstrRun real inv (n + 1) s t

/-- **M1a (P5) statement.** For every configuration-location list `cfgLocs` fixed by P5: a cycle
whose fetched word's form avoids `cfgLocs` keeps `CycleReadyKept`. -/
def CycleKeeps (cfgLocs : List Loc) : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s t : State)
    (w : BitVec 32) (sF : State),
    __FetchInstr s.regs._PC s = .ok (.__A64, w) sF →
    FormAvoids inv cfgLocs w → CycleReadyKept s → InstrCycle real inv s t → CycleReadyKept t

/-- Per-PC step facts for a code region: from an invariant state at a region PC, one `.instr`
cycle reaches an invariant state at `ret`, or at a region PC with a smaller rank of (PC, state).
`ret` is intended to lie outside the region. -/
def StepFacts (real : Type) [SailReal real] (inv : InventoryWitnesses)
    (I : BitVec 64 → State → Prop)
    (inRegion : BitVec 64 → Prop) (rank : BitVec 64 → State → Nat) (ret : BitVec 64) : Prop :=
  ∀ pc s, inRegion pc → s.regs._PC = pc → I pc s →
    ∃ t, InstrCycle real inv s t ∧ I t.regs._PC t ∧
      (t.regs._PC = ret ∨ (inRegion t.regs._PC ∧ rank t.regs._PC t < rank pc s))

/-- **M1b (entry to return) statement.** Step facts over a region chain from the entry to `ret`:
some run of `.instr` cycles ends at `ret` with the return invariant. -/
def EntryToReturn : Prop :=
  ∀ (real : Type) [SailReal real] (inv : InventoryWitnesses) (I : BitVec 64 → State → Prop)
    (inRegion : BitVec 64 → Prop) (rank : BitVec 64 → State → Nat) (ret : BitVec 64)
    (s : State),
    StepFacts real inv I inRegion rank ret → inRegion s.regs._PC → I s.regs._PC s →
    ∃ n t, InstrRun real inv n s t ∧ t.regs._PC = ret ∧ I ret t

end CertiFFI.Card.Rules.Std.Cycle
