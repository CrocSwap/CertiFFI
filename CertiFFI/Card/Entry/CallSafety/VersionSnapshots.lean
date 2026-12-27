/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Versions
public import CertiFFI.Card.Walk.OpStep

/-! Recover byte contents from a reached snapshot, and transport existing
read obligations when just the byte view changes. All addresses exposed
to a state projection must be in its untagged range. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Versions
open CertiFFI.Card.Walk (Bytes)
open CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export KitMem
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

variable {s₀ s : State} {t : StateSnap} {p : BitVec 64} {n : Nat} {V U : Bytes}
  {f : Nat → BitVec 8} {d : BitVec (n * 8)}

theorem storeReg (g : Vector (BitVec 64) 31) (r : BitVec 5) (hr : r.toNat < 31) :
    IsaWitness.Forms.Impl.LdstKit.storeData 64 r (KitL1.onGpr g) = g[r.toNat] := by
  simp [IsaWitness.Forms.Impl.LdstKit.storeData, KitL1.onGpr, Nat.ne_of_lt hr, hr]

/-- The actual entry and return sites can use the same projection. -/
theorem atSnap_iff (reached : atSnap s₀ t s) (low : p.toNat + n ≤ 2^55) :
    View t.V p n f ↔ View (el0ReadByte? (seeReset s)) p n f := by
  have atByte (i : Nat) (hi : i < n) :
      el0ReadByte? (seeReset s) (p + BitVec.ofNat 64 i) = t.V (p + BitVec.ofNat 64 i) := by
    apply reached.2.2.2.2
    apply CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact ⟨fun h i hi => (atByte i hi).trans (h i hi),
    fun h i hi => (atByte i hi).symm.trans (h i hi)⟩

theorem presentAtSnap (reached : atSnap s₀ t s) (low : p.toNat + n ≤ 2^55)
    (present : Present (el0ReadByte? (seeReset s)) p n) : Present t.V p n := by
  intro i hi
  rw [← reached.2.2.2.2]
  · exact present i hi
  · apply CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

theorem wordView.ofReadOK (h : ReadOK s₀ V p n d) : wordView V p n d := h.bytes

theorem wordView.carry (h : wordView V p n d) (same : SameOn V U p n) :
    wordView U p n d :=
  View.carry h same

theorem wordView.readOK (h : wordView V p n d)
    (normal : ∀ i < n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf
      (seeReset s₀) (p + BitVec.ofNat 64 i))
    (low : p.toNat + n ≤ 2^55) : ReadOK s₀ V p n d :=
  ⟨h, normal, low⟩

theorem SameOn.readOK (same : SameOn V U p n) (h : ReadOK s₀ V p n d) :
    ReadOK s₀ U p n d :=
  ⟨(wordView.ofReadOK h).carry same, h.normal, h.low⟩

theorem readAt {q : BitVec 64} (h : ReadOK s₀ V p n d) (eq : q = p) :
    ReadOK s₀ V q n d := eq.symm ▸ h

variable {x : BitVec (16*8)}

def pairLo (_ : ReadOK s₀ V p 16 x) : BitVec 64 := x.extractLsb' 0 64
def pairHi (_ : ReadOK s₀ V p 16 x) : BitVec 64 := x.extractLsb' 64 64

/-- Both lane witnesses come from one load at the specified address.
The opcode determines whether an alignment obligation is needed. -/
theorem asPair (h : ReadOK s₀ V p 16 x) :
    ReadOK s₀ V p 16 (SvebM1b.pair16 (pairLo h) (pairHi h)) := by
  have eq : SvebM1b.pair16 (pairLo h) (pairHi h) = x :=
    BitVec.extractLsb'_append_extractLsb' (w := 64) (len := 64) (x := x)
  rw [eq]
  exact h

end CertiFFI.Card.Entry.CallSafety.Versions
end
