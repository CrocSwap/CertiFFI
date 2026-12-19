/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.MemoryFrame

@[expose] public section
/-! Port of lean-runtime cfc6ef4c Representation/AllocationEffects for warm allocation. -/
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true

/-- Internal primitive effects of a raw small allocation. This is never an
entry resource: a fetched producer must derive it from the represented pool.
It assumes neither a returned heap relation nor a source constructor value. -/
structure AllocationEffects (page base : BitVec 64) (tail : List (BitVec 64))
    (used : Nat) (request : AllocRequest) (before after : Mach) : Prop where
  count : (Header.read base after).rc = 0#32
  size : (Header.read base after).size = BitVec.ofNat 16 request.layout.bytes
  other : (Header.read base after).other = 0#8
  tag : (Header.read base after).tag = 0#8
  head : readLE after.mem (page + 8#64) 8 = tail.headD 0#64
  used : (readLE after.mem (page + 16#64) 4).toNat = used + 1
  frame : MemoryFrame [⟨base, 8⟩, ⟨page + 8#64, 12⟩] before after
  result : after.gpr.get ⟨0, by decide⟩ = base

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
