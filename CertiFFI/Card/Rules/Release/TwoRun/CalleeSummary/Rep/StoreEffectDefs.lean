/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.BaseDefs

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
universe u

/-- A concrete executed store's byte effect, without a logical heap reply. -/
structure StoreEffect (bytes : Nat) (base : BitVec 64) (value : BitVec (bytes * 8))
    (before after : Mach) : Prop where
  bounds : base.toNat + bytes ≤ 2^64
  memory : after.mem = writeLE before.mem base bytes value

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
