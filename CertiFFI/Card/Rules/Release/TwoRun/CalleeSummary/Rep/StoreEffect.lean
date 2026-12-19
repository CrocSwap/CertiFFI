/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.StoreEffectDefs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.MemoryFrame
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.Separation
/-!
# `CalleeSummary.Rep.StoreEffect`

Ported from lean-runtime cfc6ef4c `Representation/StoreEffect.lean` (D2309).
-/
public section

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
universe u

namespace StoreEffect

theorem readback {bytes : Nat} {base : BitVec 64} {value : BitVec (bytes * 8)}
    {before after : Mach} (store : StoreEffect bytes base value before after) :
    readLE after.mem base bytes = value := by
  rw [store.memory]
  exact readLE_writeLE _ _ _ _ store.bounds

theorem frame {bytes : Nat} {base : BitVec 64} {value : BitVec (bytes * 8)}
    {before after : Mach} (store : StoreEffect bytes base value before after) :
    MemoryFrame [⟨base, bytes⟩] before after := by
  intro address outside
  have h := outside ⟨base, bytes⟩ List.mem_cons_self
  unfold InRegion at h
  simp only at h
  have apart : address.toNat < base.toNat ∨ base.toNat + bytes ≤ address.toNat := by omega
  rw [store.memory]
  rcases apart with left | right
  · exact writeLE_out _ _ _ _ (Or.inl left)
  · exact writeLE_out _ _ _ _ (Or.inr right)

theorem read_frame {bytes : Nat} {base : BitVec 64} {value : BitVec (bytes * 8)}
    {before after : Mach} (store : StoreEffect bytes base value before after)
    (size : Nat) (address : BitVec 64) (bounds : address.toNat + size ≤ 2^64)
    (apart : (Region.mk address size).Disjoint ⟨base, bytes⟩) :
    readLE after.mem address size = readLE before.mem address size := by
  apply MemoryFrame.read_frame [⟨base, bytes⟩] before after store.frame address size bounds
  intro region member
  have same : region = ⟨base, bytes⟩ := by simpa using member
  subst region
  exact apart

theorem extent_read {bytes : Nat} {base : BitVec 64} {value : BitVec (bytes * 8)}
    {before after : Mach} (store : StoreEffect bytes base value before after)
    (region : Region) (bounds : region.WellFormed) (apart : region.Disjoint ⟨base, bytes⟩)
    (offset size : Nat) (positive : 0 < size) (fits : offset + size ≤ region.bytes) :
    readLE after.mem (region.base + BitVec.ofNat 64 offset) size =
      readLE before.mem (region.base + BitVec.ofNat 64 offset) size := by
  have contains := region.slice_contains bounds offset size positive fits
  have addr := CountStore.offset_toNat region.base region.bytes offset bounds (by omega)
  apply store.read_frame
  · rw [addr]; exact Nat.le_trans (by omega) bounds
  · exact Region.disjoint_subregions region ⟨base, bytes⟩ _ _ apart contains
      ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem extent_byte {bytes : Nat} {base : BitVec 64} {value : BitVec (bytes * 8)}
    {before after : Mach} (store : StoreEffect bytes base value before after)
    (region : Region) (apart : region.Disjoint ⟨base, bytes⟩)
    (address : BitVec 64) (inside : InRegion region.base region.bytes address) :
    after.mem address = before.mem address := by
  apply store.frame address
  intro write member
  have same : write = ⟨base, bytes⟩ := by simpa using member
  subst write
  exact region.byte_not_inside _ apart address inside

end StoreEffect

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
