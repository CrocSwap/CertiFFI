/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.BaseDefs

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.RCSpec
set_option autoImplicit false

open Header

inductive IncExit where
  | count (value : BitVec 32)
  | atomicSubtract (amount : Nat)
  | huge (amount : Nat)
  deriving DecidableEq, Repr

def incRefN (rc : BitVec 32) (amount : Nat) : IncExit :=
  if amount > incMax then .huge amount
  else if 0 < rc.toNat ∧ rc.toNat < 2^31 then .count (rc + BitVec.ofNat 32 amount)
  else if sticky.toNat < rc.toNat then .atomicSubtract amount
  else .count rc

inductive DecExit where
  | count (value : BitVec 32)
  | cold
  deriving DecidableEq, Repr

def decRef (rc : BitVec 32) : DecExit :=
  if 1 < rc.toNat ∧ rc.toNat < 2^31 then .count (rc - 1#32)
  else if rc ≠ 0#32 then .cold
  else .count rc

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.RCSpec
