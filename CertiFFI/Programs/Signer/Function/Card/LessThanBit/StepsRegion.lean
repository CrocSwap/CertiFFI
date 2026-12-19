/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Base.Interface.TwoRun

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- A run whose every state before the last has its PC in the region: the run up to (and
including) the first step that leaves the region. -/
inductive RunIn (step : State → State → Prop) (inRegion : BitVec 64 → Prop) :
    Nat → State → State → Prop where
  | zero (s : State) : RunIn step inRegion 0 s s
  | succ {n : Nat} {s u t : State} : inRegion s.regs._PC → step s u → RunIn step inRegion n u t →
      RunIn step inRegion (n + 1) s t

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
