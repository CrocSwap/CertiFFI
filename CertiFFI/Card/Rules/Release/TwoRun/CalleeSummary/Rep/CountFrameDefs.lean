/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.HeapDefs

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
universe u

/-- Internal memory-effect interface, discharged by an executed count store.
It contains no heap-representation or logical ownership conclusion. -/
structure CountStore (base : BitVec 64) (count : BitVec 32)
    (before after : Mach) : Prop where
  bounds : base.toNat + 4 ≤ 2^64
  memory : after.mem = writeLE before.mem base 4 count

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
