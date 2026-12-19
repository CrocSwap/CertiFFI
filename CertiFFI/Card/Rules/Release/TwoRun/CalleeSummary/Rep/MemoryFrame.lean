/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.MemoryFrameDefs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.Heap
/-!
# `CalleeSummary.Rep.MemoryFrame`

Ported from lean-runtime cfc6ef4c `Representation/MemoryFrame.lean` (D2309).
-/
public section

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
universe u

namespace MemoryFrame

theorem read_frame (regions : List Region) (before after : Mach)
    (frame : MemoryFrame regions before after) (address : BitVec 64) (size : Nat)
    (bounds : address.toNat + size ≤ 2^64)
    (apart : ∀ region, region ∈ regions → (Region.mk address size).Disjoint region) :
    readLE after.mem address size = readLE before.mem address size := by
  apply readLE_congr
  intro j hj
  have addr := toNat_add_ofNat (a := address) (j := j) (by omega)
  apply frame
  intro region member inside
  have disjoint := apart region member
  unfold Region.Disjoint at disjoint
  unfold InRegion at inside
  simp only at disjoint
  rw [addr] at inside
  omega

end MemoryFrame

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
