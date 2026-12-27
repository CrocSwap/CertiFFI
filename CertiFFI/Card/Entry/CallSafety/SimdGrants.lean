/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SimdAccessWindow
public import CertiFFI.Card.Walk.VectorLoad
public import CertiFFI.Card.Walk.VectorStoreSite

/-! Keep the recorded alignment on the whole span. Component accesses
need only byte alignment in Normal memory. A single wide read fixes the
order of the two component values. Pair stores need the per-byte grant
because the first store must exclude aliases into the second component. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.SimdAccess
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Interrupt IsaWitness.Std
set_option autoImplicit false

variable {P : BitVec 64 → Prop} {p : BitVec 64} {s : State} {E : Env}
  {V : Bytes} {n align : Nat}

theorem read (_span : SpanAt P p n align) {d : BitVec (n*8)} (perm : ReadOK s V p n d) :
    Simd.ReadGrant s V p n d :=
  perm

theorem write (_span : SpanAt P p n align) (perm : WriteNormalOK E s p n) :
    Simd.WriteGrant E s p n :=
  perm

/-- Two adjacent scalar spans cover a vector transfer with byte alignment. -/
theorem spanAppend {m b : Nat} (lower : SpanAt P p n align)
    (upper : SpanAt P (p + BitVec.ofNat 64 n) m b) : SpanAt P p (n+m) 1 := by
  refine ⟨?_, Nat.mod_one _, ?_⟩
  · have low := lower.low
    have high := upper.low
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^64 by omega),
      Nat.mod_eq_of_lt (show p.toNat + n < 2^64 by omega)] at high
    omega
  · intro i lt
    by_cases low : i < n
    · exact lower.covers i low
    · obtain ⟨j,hj,rfl⟩ : ∃ j < m, i = n+j := ⟨i-n,by omega,by omega⟩
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact upper.covers j hj

private theorem parts (span : SpanAt P p (n+n) align) :
    SpanAt P p n 1 ∧ SpanAt P (p + BitVec.ofNat 64 n) n 1 :=
  ⟨span.narrow 0 (by omega) (by simp) (Nat.mod_one _),
    span.narrow n (by omega) rfl (Nat.mod_one _)⟩

theorem pairRead (span : SpanAt P p (n+n) align) {d : BitVec ((n+n)*8)}
    (perm : ReadOK s V p (n+n) d) :
    Simd.ReadGrant s V p n (d.extractLsb' 0 (n*8)) ∧
    Simd.ReadGrant s V (p + BitVec.ofNat 64 n) n (d.extractLsb' (8*n) (n*8)) := by
  have normal : Access.Normal s p (n+n) := ⟨perm.low,perm.normal⟩
  have view : Versions.wordView V p (n+n) d := perm.bytes
  obtain ⟨lo,hi⟩ := parts span
  refine ⟨read lo ⟨?_,fun j hj => perm.normal j (by omega),lo.low⟩,
    read hi ⟨view.lane n n (by omega),(normal.sub n n (by omega)).normal,hi.low⟩⟩
  have h := view.lane 0 n (by omega)
  change Versions.wordView V p n (d.extractLsb' 0 (n*8))
  simpa using h

theorem pairWrite (span : SpanAt P p (n+n) align) (perm : Access.WriteGrant E s p (n+n)) :
    Simd.WriteGrant E s p n ∧ Simd.WriteGrant E s (p + BitVec.ofNat 64 n) n := by
  obtain ⟨lo,hi⟩ := parts span
  refine ⟨write lo ?_,write hi (perm.sub n n (by omega)).writeNormalOK⟩
  simpa using (perm.sub 0 n (by omega)).writeNormalOK

end CertiFFI.Card.Entry.CallSafety.SimdAccess
end
