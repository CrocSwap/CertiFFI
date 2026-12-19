/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.HeapDefs

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
universe u

/-- Bytes may change only inside the named write footprint. -/
def MemoryFrame (regions : List Region) (before after : Mach) : Prop :=
  ∀ address, (∀ region, region ∈ regions → ¬InRegion region.base region.bytes address) →
    after.mem address = before.mem address

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
