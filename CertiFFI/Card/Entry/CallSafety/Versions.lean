/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Table

/-! Byte contents on a particular snapshot. A view asserts presence and
value, independently of mapping, permissions and alignment. An effect
limits what can change but supplies no contents for its destination. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.Versions
open CertiFFI.Card.Walk (Bytes patch)
set_option autoImplicit false

def View (V : Bytes) (p : BitVec 64) (n : Nat) (f : Nat → BitVec 8) : Prop :=
  ∀ i < n, V (p + BitVec.ofNat 64 i) = some (f i)

def wordView (V : Bytes) (p : BitVec 64) (n : Nat) (d : BitVec (n * 8)) : Prop :=
  View V p n (fun i => d.extractLsb' (8 * i) 8)

def SameOn (V U : Bytes) (p : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, U (p + BitVec.ofNat 64 i) = V (p + BitVec.ofNat 64 i)

/-- Only addresses in the first interval may change. -/
def Effect (V U : Bytes) (p : BitVec 64) (n : Nat) : Prop :=
  ∀ q, n ≤ (q - p).toNat → U q = V q

def Apart (p : BitVec 64) (n : Nat) (q : BitVec 64) (m : Nat) : Prop :=
  ∀ i < m, n ≤ (q + BitVec.ofNat 64 i - p).toNat

variable {V U T : Bytes} {p q : BitVec 64} {n m : Nat} {f g : Nat → BitVec 8}

/-- A closed separation certificate for fixed signed offsets from a shared
root. Only the relative distance is checked. No bound on the root is
needed for this modular calculation. -/
theorem Apart.offset {base : BitVec 64} (dst : Int) (n : Nat) (src : Int) (m : Nat)
    (check : let d := (BitVec.ofInt 64 src - BitVec.ofInt 64 dst).toNat
             n ≤ d ∧ d + m ≤ 2^64) :
    Apart (base + BitVec.ofInt 64 dst) n (base + BitVec.ofInt 64 src) m := by
  intro i hi
  have diff (a b j : BitVec 64) : base + a + j - (base + b) = a - b + j := by
    rw [← BitVec.sub_sub, BitVec.add_assoc, BitVec.add_comm base, BitVec.add_sub_cancel,
      BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm j, ← BitVec.add_assoc,
      BitVec.add_neg_eq_sub]
  dsimp only at check
  rw [diff, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem SameOn.refl (V : Bytes) (p : BitVec 64) (n : Nat) : SameOn V V p n :=
  fun _ _ => rfl

theorem SameOn.trans (h : SameOn V U p n) (k : SameOn U T p n) : SameOn V T p n :=
  fun i hi => (k i hi).trans (h i hi)

theorem SameOn.slice (h : SameOn V U p n) (off len : Nat) (fit : off + len ≤ n) :
    SameOn V U (p + BitVec.ofNat 64 off) len := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

theorem Effect.keep (h : Effect V U p n) (sep : Apart p n q m) : SameOn V U q m :=
  fun i hi => h _ (sep i hi)

theorem Effect.ofPatch (V : Bytes) (p : BitVec 64) (n : Nat) (f : Nat → BitVec 8) :
    Effect V (patch V p n f) p n := by
  intro a ha
  exact ite_eq_right (Nat.not_lt.mpr ha)

theorem View.carry (h : View V p n f) (same : SameOn V U p n) : View U p n f :=
  fun i hi => (same i hi).trans (h i hi)

theorem View.slice (h : View V p n f) (off len : Nat) (fit : off + len ≤ n) :
    View V (p + BitVec.ofNat 64 off) len (fun i => f (off + i)) := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

theorem View.ofPatch (V : Bytes) (p : BitVec 64) (n : Nat) (f : Nat → BitVec 8)
    (size : n ≤ 2^64) : View (patch V p n f) p n f := by
  intro i hi
  have off : (p + BitVec.ofNat 64 i - p).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [patch, off, ite_eq_left hi]

theorem wordView.ofPatch (V : Bytes) (p : BitVec 64) (n : Nat) (d : BitVec (n*8))
    (size : n ≤ 2^64) :
    wordView (patch V p n (fun i => d.extractLsb' (8 * i) 8)) p n d :=
  View.ofPatch V p n _ size

theorem Effect.ofWord (V : Bytes) (p : BitVec 64) (n : Nat) (d : BitVec (n*8)) :
    Effect V (patch V p n (fun i => d.extractLsb' (8 * i) 8)) p n :=
  Effect.ofPatch V p n _

theorem View.agree (h : View V p n f) (k : View V p n g) (i : Nat) (hi : i < n) :
    f i = g i :=
  Option.some.inj ((h i hi).symm.trans (k i hi))

theorem View.map_eq (h : View V p n f) (eq : ∀ i < n, f i = g i) : View V p n g := by
  intro i hi
  rw [← eq i hi]
  exact h i hi

/-- Select a little-endian subword, including an individual paired-store lane. -/
theorem wordView.lane {d : BitVec (n*8)} (h : wordView V p n d)
    (off len : Nat) (fit : off + len ≤ n) :
    wordView V (p + BitVec.ofNat 64 off) len (d.extractLsb' (8*off) (len*8)) := by
  apply (View.slice h off len fit).map_eq
  intro i hi
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', (show 8 * i + j < len * 8 by omega),
    decide_true, Bool.true_and, Nat.mul_add, Nat.add_assoc]

theorem wordView.atOffset {d : BitVec (n*8)} {base : BitVec 64} {off : Int}
    (h : wordView V p n d) (addr : p = base + BitVec.ofInt 64 off)
    (k len : Nat) (fit : k + len ≤ n) {x : BitVec (len*8)}
    (eq : d.extractLsb' (8*k) (len*8) = x) :
    wordView V (base + BitVec.ofInt 64 (off + k)) len x := by
  rw [BitVec.ofInt_add, BitVec.ofInt_natCast, ← BitVec.add_assoc, ← addr, ← eq]
  exact h.lane k len fit

theorem Effect.atAddr (h : Effect V U p n) (addr : p = q) : Effect V U q n :=
  addr ▸ h

theorem View.append (left : View V p n f) (right : View V (p + BitVec.ofNat 64 n) m g) :
    View V p (n + m) (fun i => if i < n then f i else g (i - n)) := by
  intro i hi
  by_cases lo : i < n
  · simp only [ite_eq_left lo]
    exact left i lo
  · simp only [ite_eq_right lo]
    have r := right (i - n) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega : n ≤ i)] at r
    exact r

theorem SameOn.append (left : SameOn V U p n) (right : SameOn V U (p + BitVec.ofNat 64 n) m) :
    SameOn V U p (n + m) := by
  intro i hi
  by_cases lo : i < n
  · exact left i lo
  · have r := right (i - n) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega : n ≤ i)] at r
    exact r

/-- Frame and returned contents refer to the same post-state. Any
snapshot satisfying both is exactly the indicated byte patch. -/
theorem Effect.eq_patch (h : Effect V U p n) (out : View U p n f) :
    U = patch V p n f := by
  funext a
  unfold patch
  by_cases hit : (a - p).toNat < n
  · rw [ite_eq_left hit]
    have atByte := out _ hit
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at atByte
    exact atByte
  · rw [ite_eq_right hit]
    exact h a (Nat.le_of_not_lt hit)

/-- The previous value is captured before the update. This also works
when the input and output bases coincide or overlap only in part. -/
theorem View.update (old : View V q m g) (frame : Effect V U p n) (out : View U p n f) :
    View U q m (fun i =>
      let j := (q + BitVec.ofNat 64 i - p).toNat
      if j < n then f j else g i) := by
  intro i hi
  rw [frame.eq_patch out]
  simp only [patch]
  split
  · rfl
  · exact old i hi

/-- Exclude a stale snapshot as soon as any of the observed bytes differs. -/
theorem View.changed (old : View V p n f) (now : View U p n g)
    (i : Nat) (hi : i < n) (changed : f i ≠ g i) : ¬ SameOn V U p n :=
  fun same => changed ((old.carry same).agree now i hi)

end CertiFFI.Card.Entry.CallSafety.Versions
end
