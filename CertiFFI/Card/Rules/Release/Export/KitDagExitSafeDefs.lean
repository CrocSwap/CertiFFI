/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitDagExitDefs
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public section

namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std
set_option autoImplicit false

/-- The forward-branch invariant with exits: at body index `k` the body invariant, at an exit PC
that exit's predicate. -/
def LineIX (base : BitVec 64) (n : Nat) (exits : List (BitVec 64 × (State → Prop)))
    (Inv : Nat → State → Prop) (pc : BitVec 64) (s : State) : Prop :=
  (∃ k, k < n ∧ pc = base + BitVec.ofNat 64 (4 * k) ∧ Inv k s) ∨ ExitAt exits pc s

/-- Step safety for a code region with an exit list (`StepSafeG` with `ExitAt exits` for
`= ret`). -/
def StepSafeX (step : State → State → Prop) (I : BitVec 64 → State → Prop)
    (inRegion : BitVec 64 → Prop) (rank : BitVec 64 → State → Nat)
    (exits : List (BitVec 64 × (State → Prop))) : Prop :=
  ∀ pc s t, inRegion pc → s.regs._PC = pc → I pc s → step s t →
    I t.regs._PC t ∧
      (ExitAt exits t.regs._PC t ∨ (inRegion t.regs._PC ∧ rank t.regs._PC t < rank pc s))

end CertiFFI.Card.Rules.Release.Export.SvebM1b
