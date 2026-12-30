/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunEntryCallSafetyWorksRules
public import CertiFFI.Card.Entry.CallSafety.Works
public import CertiFFI.Card.Entry.CallSafety.StoreListWords
public import CertiFFI.Card.Entry.CallSafety.VersionSnapshots
public import CertiFFI.Card.Walk.WordResult

/-! What a run of a function that writes structs and arrays may do, and what the memory holds after each store. These are the rules with which a proof of
`Works` is built. They say nothing by themselves: `Works` is the claim. -/
@[expose] public noncomputable section
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory

/-! ## 1. Reading from a block that the caller gives
Field number k of a block with contents `x` is at `(h.holds r).2 ... .2.1 i hi` with k times `.2`; `i` counts inside a field with
several elements, and is 0 for a plain field. -/
variable {b : Block} {E : Env} {s : State} {V U : Bytes}

/-- What the block holds at the call. -/
theorem BlockGiven.holds {x : Contents b.parts} (h : BlockGiven b E s x) (r : b.use = .read ∨ b.use = .update) :
    Holds (memory s) (b.base s) b.parts x := (h.read r).2.1

/-- The permission for a load of `n` bytes at `off`, if the memory `V` of this moment holds `d` there. After a store, the value comes from
`BlockHolds.parts` (part 3). -/
theorem BlockGiven.loadNow {x : Contents b.parts} (h : BlockGiven b E s x) (r : b.use = .read ∨ b.use = .update) {off n : Nat}
    {d : BitVec (n * 8)} (fit : off + n ≤ b.size) (v : Versions.wordView V (b.base s + BitVec.ofNat 64 off) n d) :
    ReadOK s V (b.base s + BitVec.ofNat 64 off) n d :=
  ((h.read r).1.sub off n fit).readOK v

/-- The permission for a store of `n` bytes at `off`. -/
theorem BlockGiven.store {x : Contents b.parts} (h : BlockGiven b E s x) (w : b.use ≠ .read) {off n : Nat} (fit : off + n ≤ b.size) :
    WriteNormalOK E s (b.base s + BitVec.ofNat 64 off) n :=
  ((h.write w).sub off n fit).writeNormalOK

/-- The access lies in the areas of the claim and is aligned. `al` is the alignment of the instruction (`width` of the listing). -/
theorem BlockGiven.span {x : Contents b.parts} (h : BlockGiven b E s x) {all : List Area} {w : Bool}
    (mem : (⟨w, b.base s, b.size⟩ : Area) ∈ all) {off n al : Nat} (fit : off + n ≤ b.size) (unit : b.align % al = 0)
    (lane : off % al = 0) : CertiFFI.Card.Interrupt.SpanAt (InAreas all) (b.base s + BitVec.ofNat 64 off) n al := by
  have top := h.low
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · have dvd : al ∣ (b.base s).toNat := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero unit) (Nat.dvd_of_mod_eq_zero h.aligned)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
      Nat.mod_eq_of_lt (by omega : (b.base s).toNat + off < 2^64)]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add dvd (Nat.dvd_of_mod_eq_zero lane))
  · intro j hj
    exact ⟨_, mem, off + j, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj off) fit, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩

private theorem piece {N : Nat} (z : BitVec N) (o w j : Nat) (h : 8 * j + 8 ≤ w) :
    (z.extractLsb' (8 * o) w).extractLsb' (8 * j) 8 = z.extractLsb' (8 * (o + j)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_extractLsb', show 8 * j + k < w by omega, decide_true, Bool.true_and, Nat.mul_add, Nat.add_assoc]

/-- Two neighbouring fields of `n` and `m` bytes, read as one number `d` of `k` bytes. The lower address holds the lower bits. -/
theorem wordView_join {p : BitVec 64} {n m k : Nat} (sum : n + m = k) {d : BitVec (k * 8)}
    (lo : Versions.wordView V p n (d.extractLsb' 0 (n * 8)))
    (hi : Versions.wordView V (p + BitVec.ofNat 64 n) m (d.extractLsb' (8 * n) (m * 8))) : Versions.wordView V p k d := by
  subst sum
  refine Versions.View.map_eq (Versions.View.append lo hi) ?_
  intro i hi
  by_cases low : i < n
  · rw [ite_eq_left low]
    have e := piece d 0 (n * 8) i (by omega)
    rw [Nat.mul_zero, Nat.zero_add] at e
    exact e
  · rw [ite_eq_right low]
    have e := piece d n (m * 8) (i - n) (by omega)
    rw [Nat.add_sub_of_le (by omega : n ≤ i)] at e
    exact e

/-- Two neighbouring fields of 32 bits as `ldp w, w` loads them. -/
theorem two_words {p : BitVec 64} {x y : BitVec 32} (lo : Versions.wordView V p 4 x)
    (hi : Versions.wordView V (p + BitVec.ofNat 64 4) 4 y) : Versions.wordView V p 8 (Pair32.pair8 x y) := by
  have a : (Pair32.pair8 x y).extractLsb' 0 32 = x := by
    show (y ++ x).extractLsb' 0 32 = x
    exact BitVec.extractLsb'_append_eq_right
  have b : (Pair32.pair8 x y).extractLsb' 32 32 = y := by
    show (y ++ x).extractLsb' 32 32 = y
    exact BitVec.extractLsb'_append_eq_left
  refine wordView_join (n := 4) (m := 4) rfl ?_ ?_
  · show Versions.wordView V p 4 ((Pair32.pair8 x y).extractLsb' 0 32)
    rw [a]; exact lo
  · show Versions.wordView V (p + BitVec.ofNat 64 4) 4 ((Pair32.pair8 x y).extractLsb' 32 32)
    rw [b]; exact hi

/-! ## 2. The contents of a block after a store
`Versions.Effect V U p n`: from memory `V` to memory `U` only the `n` bytes from `p` on may change. For the memory that a store rule gives,
`Versions.Effect.ofWord` proves it, and `Versions.wordView.ofPatch` proves that these bytes hold the stored number. -/

/-- Every part ends inside the block. The header check demands more than this. For a concrete block: `by decide`. -/
abbrev Inside (size : Nat) (ps : List Part) : Prop := ∀ p ∈ ps, p.offset + p.size * p.count ≤ size

theorem element_inside {size : Nat} {p : Part} (h : p.offset + p.size * p.count ≤ size) {i : Nat} (hi : i < p.count) :
    p.offset + p.size * i + p.size ≤ size := by
  have m : p.size * (i + 1) ≤ p.size * p.count := Nat.mul_le_mul_left _ hi
  rw [Nat.mul_add, Nat.mul_one] at m
  omega

/-- Byte `j` of a block is not among the `n` bytes from `off` on, also counted modulo 2^64. -/
theorem far (base : BitVec 64) {off n j size : Nat} (fit : off + n ≤ size) (hj : j < size) (small : size ≤ 2^55)
    (away : j < off ∨ off + n ≤ j) : n ≤ (base + BitVec.ofNat 64 j - (base + BitVec.ofNat 64 off)).toNat := by
  have eq : base + BitVec.ofNat 64 j - (base + BitVec.ofNat 64 off) = BitVec.ofNat 64 j - BitVec.ofNat 64 off := by
    rw [← BitVec.sub_sub, BitVec.add_comm base, BitVec.add_sub_cancel]
  rw [eq, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Two ranges of one block that do not overlap. -/
theorem apart_within (base : BitVec 64) {off n k m size : Nat} (fit : off + n ≤ size) (fit' : k + m ≤ size) (small : size ≤ 2^55)
    (away : k + m ≤ off ∨ off + n ≤ k) : Versions.Apart (base + BitVec.ofNat 64 off) n (base + BitVec.ofNat 64 k) m := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact far base fit (by omega) small (by omega)

/-- `y` are the contents `x` after a store of the number `d` into the `n` bytes from `off` on. Each element
1. lies outside of these bytes and is as before, or
2. lies inside and is its piece of `d`, or
3. contains them: these bytes of it are `d`, and its other bytes are as before.
A store that hits a part of one element AND a byte outside of this element is not covered.
Build it from the first field to the last, one rule for each: `miss` (not touched), `field` (exactly this one), `hit` (part of a wider store),
`element` (one of several), `part` (some bytes of this one). End with `trivial`. -/
def Updated (off n : Nat) (d : BitVec (n * 8)) : (ps : List Part) → Contents ps → Contents ps → Prop
  | [], _, _ => True
  | p :: ps, x, y => (∀ i (hi : i < p.count),
      ((p.offset + p.size * i + p.size ≤ off ∨ off + n ≤ p.offset + p.size * i) ∧ y.1[i] = x.1[i]) ∨
      (off ≤ p.offset + p.size * i ∧ p.offset + p.size * i + p.size ≤ off + n ∧
        y.1[i] = d.extractLsb' (8 * (p.offset + p.size * i - off)) (p.size * 8)) ∨
      (p.offset + p.size * i ≤ off ∧ off + n ≤ p.offset + p.size * i + p.size ∧
        (∀ j < n, (y.1[i]).extractLsb' (8 * (off - (p.offset + p.size * i) + j)) 8 = d.extractLsb' (8 * j) 8) ∧
        ∀ j < p.size, j < off - (p.offset + p.size * i) ∨ off - (p.offset + p.size * i) + n ≤ j →
          (y.1[i]).extractLsb' (8 * j) 8 = (x.1[i]).extractLsb' (8 * j) 8)) ∧ Updated off n d ps x.2 y.2

/-- A field, with any number of elements, that the store does not touch. -/
theorem Updated.miss {off n : Nat} {d : BitVec (n * 8)} {o z c : Nat} {r : Ranges} {ps : List Part} {x : Vector (BitVec (z * 8)) c}
    {xs ys : Contents ps} (away : o + z * c ≤ off ∨ off + n ≤ o) (rest : Updated off n d ps xs ys) :
    Updated off n d (⟨o, z, c, r⟩ :: ps) (x, xs) (x, ys) := by
  refine ⟨fun i hi => Or.inl ⟨?_, rfl⟩, rest⟩
  have room : o + z * i + z ≤ o + z * c := element_inside (p := ⟨o, z, c, r⟩) (Nat.le_refl _) hi
  show o + z * i + z ≤ off ∨ off + n ≤ o + z * i
  omega

/-- A field with one element that the store overwrites. `e`: its new value is this piece of the stored number. -/
theorem Updated.hit {off n : Nat} {d : BitVec (n * 8)} {o z : Nat} {r : Ranges} {ps : List Part} {x y : Vector (BitVec (z * 8)) 1}
    {xs ys : Contents ps} (lo : off ≤ o) (hi : o + z ≤ off + n) (e : d.extractLsb' (8 * (o - off)) (z * 8) = y[0])
    (rest : Updated off n d ps xs ys) : Updated off n d (⟨o, z, 1, r⟩ :: ps) (x, xs) (y, ys) := by
  refine ⟨fun i hi' => ?_, rest⟩
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi'
  exact Or.inr (Or.inl ⟨lo, hi, e.symm⟩)

theorem extract_all {w : Nat} (d : BitVec w) : d.extractLsb' 0 w = d := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, Nat.zero_add]

/-- The usual case of `Updated.hit`: the store is exactly the field. -/
theorem Updated.field {o z : Nat} {d : BitVec (z * 8)} {r : Ranges} {ps : List Part} {x : Vector (BitVec (z * 8)) 1}
    {xs ys : Contents ps} (rest : Updated o z d ps xs ys) : Updated o z d (⟨o, z, 1, r⟩ :: ps) (x, xs) (#v[d], ys) := by
  refine Updated.hit (Nat.le_refl _) (Nat.le_refl _) ?_ rest
  show d.extractLsb' (8 * (o - o)) (z * 8) = d
  rw [Nat.sub_self, Nat.mul_zero]
  exact extract_all d

/-- A field with several elements, for example `p->bin[k] = v`: the store is exactly element `k`; the others are as before. -/
theorem Updated.element {o z c k : Nat} (hk : k < c) {d : BitVec (z * 8)} {r : Ranges} {ps : List Part} {x : Vector (BitVec (z * 8)) c}
    {xs ys : Contents ps} (rest : Updated (o + z * k) z d ps xs ys) :
    Updated (o + z * k) z d (⟨o, z, c, r⟩ :: ps) (x, xs) (x.set k d hk, ys) := by
  refine ⟨fun i hi => ?_, rest⟩
  by_cases e : k = i
  · subst e
    refine Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _, ?_⟩)
    show (x.set k d hk)[k] = d.extractLsb' (8 * (o + z * k - (o + z * k))) (z * 8)
    rw [Vector.getElem_set, ite_eq_left rfl, Nat.sub_self, Nat.mul_zero]
    exact (extract_all d).symm
  · refine Or.inl ⟨?_, ?_⟩
    · show o + z * i + z ≤ o + z * k ∨ o + z * k + z ≤ o + z * i
      rcases Nat.lt_or_gt_of_ne e with lt | gt
      · have m : z * (k + 1) ≤ z * i := Nat.mul_le_mul_left z lt
        rw [Nat.mul_add, Nat.mul_one] at m
        omega
      · have m : z * (i + 1) ≤ z * k := Nat.mul_le_mul_left z gt
        rw [Nat.mul_add, Nat.mul_one] at m
        omega
    · show (x.set k d hk)[i] = x[i]
      rw [Vector.getElem_set, ite_eq_right e]

/-- A store into some bytes of a field with one element, `k` bytes behind its start: `strb` into a word, or a bit field.
`y` is the new element. `new`: these bytes of it are stored. `others`: its other bytes are as before. -/
theorem Updated.part {o z k n : Nat} {d : BitVec (n * 8)} {r : Ranges} {ps : List Part} {x y : Vector (BitVec (z * 8)) 1}
    {xs ys : Contents ps} (fit : k + n ≤ z) (new : ∀ j < n, (y[0]).extractLsb' (8 * (k + j)) 8 = d.extractLsb' (8 * j) 8)
    (others : ∀ j < z, j < k ∨ k + n ≤ j → (y[0]).extractLsb' (8 * j) 8 = (x[0]).extractLsb' (8 * j) 8)
    (rest : Updated (o + k) n d ps xs ys) : Updated (o + k) n d (⟨o, z, 1, r⟩ :: ps) (x, xs) (y, ys) := by
  refine ⟨fun i hi => ?_, rest⟩
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  have at' : o + k - (o + z * 0) = k := by omega
  refine Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩)
  · show o + z * 0 ≤ o + k
    omega
  · show o + k + n ≤ o + z * 0 + z
    omega
  · show ∀ j < n, (y[0]).extractLsb' (8 * (o + k - (o + z * 0) + j)) 8 = d.extractLsb' (8 * j) 8
    rw [at']
    exact new
  · show ∀ j < z, j < o + k - (o + z * 0) ∨ o + k - (o + z * 0) + n ≤ j → (y[0]).extractLsb' (8 * j) 8 = (x[0]).extractLsb' (8 * j) 8
    rw [at']
    exact others

/-- The bytes behind case 3 of `Updated`: a store of `n` bytes into one element of `z` bytes, `k` bytes behind its start. -/
theorem view_store_part {base : BitVec 64} {o z k n : Nat} {d : BitVec (n * 8)} {x y : BitVec (z * 8)} (fit : k + n ≤ z)
    (small : o + z ≤ 2 ^ 55) (eff : Versions.Effect V U (base + BitVec.ofNat 64 (o + k)) n)
    (new : Versions.wordView U (base + BitVec.ofNat 64 (o + k)) n d) (old : Versions.wordView V (base + BitVec.ofNat 64 o) z x)
    (part : ∀ i < n, y.extractLsb' (8 * (k + i)) 8 = d.extractLsb' (8 * i) 8)
    (others : ∀ i < z, i < k ∨ k + n ≤ i → y.extractLsb' (8 * i) 8 = x.extractLsb' (8 * i) 8) :
    Versions.wordView U (base + BitVec.ofNat 64 o) z y := by
  intro i hi
  show U (base + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = some (y.extractLsb' (8 * i) 8)
  by_cases near : k ≤ i ∧ i < k + n
  · have byte : U (base + BitVec.ofNat 64 (o + k) + BitVec.ofNat 64 (i - k)) = some (d.extractLsb' (8 * (i - k)) 8) := new (i - k) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show o + k + (i - k) = o + i by omega] at byte
    have value := part (i - k) (by omega)
    rw [show k + (i - k) = i by omega] at value
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, value]
    exact byte
  · have away : i < k ∨ k + n ≤ i := by omega
    rw [others i hi away]
    refine (eff _ ?_).trans (old i hi)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact far base (size := o + z) (by omega) (by omega) small (by omega)

/-- A store changes the parts that it covers and keeps all others. By induction on the parts. -/
theorem Holds.store {base : BitVec 64} {off n size : Nat} {d : BitVec (n * 8)}
    (eff : Versions.Effect V U (base + BitVec.ofNat 64 off) n) (new : Versions.wordView U (base + BitVec.ofNat 64 off) n d)
    (fit : off + n ≤ size) (small : size ≤ 2^55) : (ps : List Part) → (x y : Contents ps) → Inside size ps →
    Holds V base ps x → Updated off n d ps x y → Holds U base ps y
  | [], _, _, _, _, _ => trivial
  | p :: ps, x, y, inside, old, up => by
    refine ⟨fun i hi => ?_, Holds.store eff new fit small ps x.2 y.2 (fun q m => inside q (List.Mem.tail _ m)) old.2 up.2⟩
    have room := element_inside (inside p (List.Mem.head _)) hi
    rcases up.1 i hi with ⟨away, e⟩ | ⟨lo, up', e⟩ | ⟨lo, up', bytes, others⟩
    · rw [e]
      exact Versions.wordView.carry (old.1 i hi) (eff.keep (apart_within base fit room small away))
    · have lane := new.lane (p.offset + p.size * i - off) p.size (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le lo] at lane
      rw [e]
      exact lane
    · have there : off = p.offset + p.size * i + (off - (p.offset + p.size * i)) := (Nat.add_sub_of_le lo).symm
      generalize off - (p.offset + p.size * i) = k at there bytes others
      subst there
      exact view_store_part (by omega) (by omega) eff new (old.1 i hi) bytes others

/-- If no byte of the block changed, the block holds the same. -/
theorem Holds.carry {base : BitVec 64} {size : Nat} (same : Versions.SameOn V U base size) : (ps : List Part) → (x : Contents ps) →
    Inside size ps → Holds V base ps x → Holds U base ps x
  | [], _, _, _ => trivial
  | p :: ps, x, inside, old =>
    ⟨fun i hi => Versions.wordView.carry (old.1 i hi) (same.slice _ _ (element_inside (inside p (List.Mem.head _)) hi)),
      Holds.carry same ps x.2 (fun q m => inside q (List.Mem.tail _ m)) old.2⟩

/-- Fields without a list of permitted values permit every value. For a concrete block the premise is `by decide`. -/
theorem valid_free : (ps : List Part) → (∀ p ∈ ps, p.valid = []) → (x : Contents ps) → Valid ps x
  | [], _, _ => trivial
  | p :: ps, free, x =>
    ⟨fun _ _ => Or.inl (free p (List.Mem.head _)), valid_free ps (fun q m => free q (List.Mem.tail _ m)) x.2⟩

/-- The kernel checks: each of the `n` bytes from `off` on lies in a part, so the store hits no padding. -/
def coveredBy (ps : List Part) (off n : Nat) : Bool :=
  (List.range n).all fun j => ps.any fun p => decide (p.offset ≤ off + j ∧ off + j < p.offset + p.size * p.count)
theorem coveredBy_at {ps : List Part} {off n j : Nat} (ok : coveredBy ps off n = true) (lo : off ≤ j) (hi : j < off + n) : inPart ps j := by
  have h : (ps.any fun p => decide (p.offset ≤ off + (j - off) ∧ off + (j - off) < p.offset + p.size * p.count)) = true :=
    List.all_eq_true.mp ok (j - off) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo] at h
  obtain ⟨p, mem, e⟩ := List.any_eq_true.mp h
  exact ⟨p, mem, of_decide_eq_true e⟩

/-- `WrittenBlock` without the permitted values: the block holds `y`, and its padding is as before unless `loose`. Carry this fact through the
run, also for a block that is only read. Permitted values count only at the return: there use `BlockHolds.written`. Where two paths
meet, `V` is a variable and `y` is one value for both, for example `if c then y₁ else y₂`. -/
structure BlockHolds (s : State) (b : Block) (V : Bytes) (y : Contents b.parts) : Prop where
  parts : Holds V (b.base s) b.parts y
  padding : b.loose = false → ∀ j < b.size, ¬ inPart b.parts j →
    V (b.base s + BitVec.ofNat 64 j) = memory s (b.base s + BitVec.ofNat 64 j)

/-- At the return: with the permitted values this is what `Works` asks for. Without a list of permitted values use `valid_free`. -/
theorem BlockHolds.written {y : Contents b.parts} (h : BlockHolds s b V y) (valid : Valid b.parts y) : WrittenBlock s b V y :=
  ⟨h.parts, valid, h.padding⟩

/-- Before the first store: the block holds what the caller gave. Start here, then use `BlockHolds.store` or `BlockHolds.away` once for each
store. There is no such start for a `fill` block, because its old contents are unknown. -/
theorem BlockHolds.start {x : Contents b.parts} (h : BlockGiven b E s x) (r : b.use = .read ∨ b.use = .update) :
    BlockHolds s b (memory s) x :=
  ⟨h.holds r, fun _ _ _ _ => rfl⟩

/-- One store into the block: the covered fields are new, the other fields and the padding are as before. `V` is the memory just before this
store. Only a `loose` block permits a store into padding. -/
theorem BlockHolds.store {x y : Contents b.parts} {off n : Nat} {d : BitVec (n * 8)} (old : BlockHolds s b V x)
    (eff : Versions.Effect V U (b.base s + BitVec.ofNat 64 off) n)
    (new : Versions.wordView U (b.base s + BitVec.ofNat 64 off) n d) (fit : off + n ≤ b.size) (small : b.size ≤ 2^55)
    (inside : Inside b.size b.parts) (covered : b.loose = false → coveredBy b.parts off n = true)
    (up : Updated off n d b.parts x y) : BlockHolds s b U y := by
  refine ⟨Holds.store eff new fit small b.parts x y inside old.parts up, fun tight j hj pad => ?_⟩
  have away : j < off ∨ off + n ≤ j := by
    apply Classical.byContradiction
    intro near
    exact pad (coveredBy_at (covered tight) (by omega) (by omega))
  exact (eff _ (far (b.base s) fit hj small away)).trans (old.padding tight j hj pad)

/-- The padding alone, for a `fill` block: its old contents are unknown, but its padding must stay. Start with `PaddingKept.start`, use `store`
for each store into the block, and build `BlockHolds` at the end from the fields and this fact. -/
def PaddingKept (s : State) (b : Block) (V : Bytes) : Prop := b.loose = false → ∀ j < b.size, ¬ inPart b.parts j →
  V (b.base s + BitVec.ofNat 64 j) = memory s (b.base s + BitVec.ofNat 64 j)

theorem PaddingKept.start (s : State) (b : Block) : PaddingKept s b (memory s) := fun _ _ _ _ => rfl

theorem PaddingKept.store {off n : Nat} (old : PaddingKept s b V) (eff : Versions.Effect V U (b.base s + BitVec.ofNat 64 off) n)
    (fit : off + n ≤ b.size) (small : b.size ≤ 2^55) (covered : b.loose = false → coveredBy b.parts off n = true) :
    PaddingKept s b U := fun tight j hj pad =>
  (eff _ (far (b.base s) fit hj small (Classical.byContradiction fun near =>
    pad (coveredBy_at (covered tight) (by omega) (by omega))))).trans (old tight j hj pad)

/-- A store that lies apart from the block. -/
theorem PaddingKept.away {p : BitVec 64} {n : Nat} (old : PaddingKept s b V) (eff : Versions.Effect V U p n)
    (apart : Versions.Apart p n (b.base s) b.size) : PaddingKept s b U :=
  fun tight j hj pad => (eff.keep apart j hj).trans (old tight j hj pad)

/-- A store somewhere else, for example into another block, leaves this block as it was. `apart` comes from `ApartAll.store` (part 4). -/
theorem BlockHolds.away {x : Contents b.parts} {p : BitVec 64} {n : Nat} (old : BlockHolds s b V x) (eff : Versions.Effect V U p n)
    (apart : Versions.Apart p n (b.base s) b.size) (inside : Inside b.size b.parts) : BlockHolds s b U x :=
  have same : Versions.SameOn V U (b.base s) b.size := eff.keep apart
  ⟨Holds.carry same b.parts x inside old.parts, fun tight j hj pad => (same j hj).trans (old.padding tight j hj pad)⟩

/-! ## 3. All blocks, and everything else -/

/-- `Versions.Apart` as a statement about numbers: one range ends before the other begins. Neither range may be empty. -/
theorem apart_numbers {p q : BitVec 64} {n m : Nat} (h : Versions.Apart p n q m) (_hp : p.toNat + n ≤ 2^55) (hq : q.toNat + m ≤ 2^55)
    (hn : 0 < n) (hm : 0 < m) : p.toNat + n ≤ q.toNat ∨ q.toNat + m ≤ p.toNat := by
  have far (i : Nat) (hi : i < m) : n ≤ (2^64 - p.toNat + (q.toNat + i)) % 2^64 := by
    have k := h i hi
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : q.toNat + i < 2^64)] at k
    exact k
  by_cases le : p.toNat ≤ q.toNat
  · have z := far 0 hm
    exact Or.inl (by omega)
  · refine Or.inr (Nat.le_of_not_lt fun over => ?_)
    have z := far (p.toNat - q.toNat) (by omega)      -- the first byte of `p` would lie in the other range
    omega

/-- If two ranges lie apart, then so do any parts of them, in both orders. -/
theorem apart_parts {p q : BitVec 64} {n m : Nat} (h : Versions.Apart p n q m) (hp : p.toNat + n ≤ 2^55) (hq : q.toNat + m ≤ 2^55)
    (a len c width : Nat) (ha : a + len ≤ n) (hc : c + width ≤ m) :
    Versions.Apart (p + BitVec.ofNat 64 a) len (q + BitVec.ofNat 64 c) width ∧
      Versions.Apart (q + BitVec.ofNat 64 c) width (p + BitVec.ofNat 64 a) len := by
  by_cases zero : n = 0 ∨ m = 0
  · rcases zero with e | e
    · obtain rfl : len = 0 := by omega
      exact ⟨fun _ _ => Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · obtain rfl : width = 0 := by omega
      exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => Nat.zero_le _⟩
  · have sep := apart_numbers h hp hq (by omega) (by omega)
    exact ⟨Versions.Apart.subranges hp hq sep a len c width ha hc, Versions.Apart.subranges hq hp sep.symm c width a len hc ha⟩

/-- From the premise of the claim to one store: `n` bytes at `off` in area `i` lie apart from the whole area `j`, whichever stands first in
the list. Position 0 is the stack, then come the blocks, then the arrays. Example: with one block and one array,
a store into the block has i = 1, and j = 2 is the array. `free`: the claim does not let the two meet. -/
theorem ApartAll.store {meet : List (Nat × Nat × Meet)} {all : List Area} (h : ApartAll meet all) {i j : Nat} (hi : i < all.length)
    (hj : j < all.length) (ne : i ≠ j) (written : all[i].written = true) (free : ∀ m, (i, j, m) ∉ meet ∧ (j, i, m) ∉ meet)
    (lowI : all[i].start.toNat + all[i].size ≤ 2^55) (lowJ : all[j].start.toNat + all[j].size ≤ 2^55) {off n : Nat}
    (fit : off + n ≤ all[i].size) : Versions.Apart (all[i].start + BitVec.ofNat 64 off) n all[j].start all[j].size := by
  have whole : Versions.Apart (all[i].start + BitVec.ofNat 64 off) n (all[j].start + BitVec.ofNat 64 0) all[j].size := by
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · rcases h i j hi hj lt with ⟨no, _⟩ | sep | ⟨m, _⟩ | m
      · exact absurd (no.symm.trans written) (by decide)
      · exact (apart_parts sep lowI lowJ off n 0 all[j].size fit (by omega)).1
      · exact absurd m (free _).1
      · exact absurd m (free _).1
    · rcases h j i hj hi gt with ⟨_, no⟩ | sep | ⟨m, _⟩ | m
      · exact absurd (no.symm.trans written) (by decide)
      · exact (apart_parts sep lowJ lowI 0 all[j].size off n (by omega) fit).2
      · exact absurd m (free _).2
      · exact absurd m (free _).2
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at whole
  exact whole

/-- Before the first store nothing has changed. -/
theorem OthersUnchanged.start (s : State) (all : List Area) : OthersUnchanged s all (memory s) := fun _ _ => rfl

/-- After one more store into a written area of the claim, still nothing outside the written areas has changed. -/
theorem OthersUnchanged.store {all : List Area} (old : OthersUnchanged s all V) {a : Area} (mem : a ∈ all) (written : a.written = true)
    {off n : Nat} (fit : off + n ≤ a.size) (eff : Versions.Effect V U (a.start + BitVec.ofNat 64 off) n) : OthersUnchanged s all U := by
  intro q out
  refine (eff q (Nat.le_of_not_lt fun near => ?_)).trans (old q out)
  refine out a mem written ⟨off + (q - (a.start + BitVec.ofNat 64 off)).toNat, by omega, ?_⟩
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← BitVec.add_assoc]
  exact (BitVec.sub_add_cancel q _).symm.trans (BitVec.add_comm _ _)

/-- `BlocksAfter` for a first block that is updated and cannot be missing. -/
theorem BlocksAfter.cons_update {place : Place} {size align : Nat} {parts : List Part} {loose : Bool} {bs : List Block}
    {x y : Contents parts} {xs : Ins bs} {ys : Outs bs} (head : WrittenBlock s ⟨place, size, align, parts, .update, false, loose⟩ V y)
    (rest : BlocksAfter s V bs xs ys) : BlocksAfter s V (⟨place, size, align, parts, .update, false, loose⟩ :: bs) (x, xs) (y, ys) :=
  ⟨head, rest⟩
/-- `BlocksAfter` for a first block that is only read and cannot be missing. Its bytes are as before if no written block may overlap it, that is, if
`meet` does not name it: then this follows from `OthersUnchanged`. -/
theorem BlocksAfter.cons_read {place : Place} {size align : Nat} {parts : List Part} {loose : Bool} {bs : List Block}
    {x : Contents parts} {xs : Ins bs} {ys : Outs bs} (rest : BlocksAfter s V bs xs ys) :
    BlocksAfter s V (⟨place, size, align, parts, .read, false, loose⟩ :: bs) (x, xs) ((), ys) :=
  ⟨Or.inl rfl, rest⟩

/-! ## 4. A pointer or a length that lies in a field -/
/-- If the memory holds `d`, then the number read there is `d`. -/
theorem number_of_view {p : BitVec 64} {n : Nat} {d : BitVec (n * 8)} (h : Versions.wordView V p n d) : number V p n = d := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hi : j / 8 < n := by omega
  have byte : (number V p n).extractLsb' (8 * (j / 8)) 8 = d.extractLsb' (8 * (j / 8)) 8 := by
    refine (Versions.pack_byte (fun i => (V (p + BitVec.ofNat 64 i)).getD 0) hi).trans ?_
    show (V (p + BitVec.ofNat 64 (j / 8))).getD 0 = _
    rw [h (j / 8) hi]
    rfl
  have bit := congrArg (fun z : BitVec 8 => z.getLsbD (j % 8)) byte
  have low : j % 8 < 8 := Nat.mod_lt j (by decide)
  have back : 8 * (j / 8) + j % 8 = j := Nat.div_add_mod j 8
  simpa only [BitVec.getLsbD_extractLsb', low, back, decide_true, Bool.true_and] using bit

/-- The place `b.f` of a header is the value of field `f` at the call. A proof needs it for the base register of a load or store
through a loaded pointer. -/
theorem BlockGiven.pointer {b : Block} {x : Contents b.parts} (h : BlockGiven b E s x) {o : Nat} {d : BitVec 64}
    (field : Versions.wordView (memory s) (b.base s + BitVec.ofNat 64 o) 8 d) : (Place.stored b.place o).address s = d := by
  have there : b.place.address s ≠ 0 := h.some
  show (if b.place.address s = 0 then 0 else number (memory s) (b.place.address s + BitVec.ofNat 64 o) 8) = d
  rw [ite_eq_right there]
  exact number_of_view field

/-! ## An array that begins at a pointer plus a number (`Place.plus`) -/
theorem Place.moved_toNat (a : BitVec 64) (d : Nat) : (Place.moved a d).toNat = min (a.toNat + d) 0xffffffffffffffff := by
  rw [Place.moved, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
/-- **What `check` prints about it is what the claim says:** pointer, number and length, added without wrapping, are at most 2^55. -/
theorem Place.moved_low {a : BitVec 64} {d n : Nat} (low : (Place.moved a d).toNat + n ≤ 2^55) : a.toNat + d + n ≤ 2^55 := by
  rw [Place.moved_toNat] at low
  omega
theorem Place.moved_eq {a : BitVec 64} {d n : Nat} (low : (Place.moved a d).toNat + n ≤ 2^55) : Place.moved a d = a + BitVec.ofNat 64 d := by
  have small := Place.moved_low low
  apply BitVec.eq_of_toNat_eq
  rw [Place.moved_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega
/-- The place `.plus p q o z` when both are known: the pointer `a`, which is not 0, and the number `d` that stands `o` bytes behind `q`. -/
theorem Place.plus_address {p q : Place} {o z : Nat} {a : BitVec 64} {d : BitVec (z * 8)} (pointer : p.address s = a) (there : a ≠ 0) (behind : q.address s ≠ 0)
    (field : Versions.wordView (memory s) (q.address s + BitVec.ofNat 64 o) z d) : (Place.plus p q o z).address s = Place.moved a d.toNat := by
  show (if p.address s = 0 then 0 else Place.moved (p.address s) (if q.address s = 0 then 0 else (number (memory s) (q.address s + BitVec.ofNat 64 o) z).toNat)) = _
  rw [pointer, ite_eq_right there, ite_eq_right behind, number_of_view field]
/-- The same as a sum, for an array that is there. `low`: the field of `ArrayGiven`. -/
theorem Place.moved_address {p q : Place} {o z n : Nat} {a : BitVec 64} {d : BitVec (z * 8)} (pointer : p.address s = a) (there : a ≠ 0) (behind : q.address s ≠ 0)
    (field : Versions.wordView (memory s) (q.address s + BitVec.ofNat 64 o) z d) (low : ((Place.plus p q o z).address s).toNat + n ≤ 2^55) :
    (Place.plus p q o z).address s = a + BitVec.ofNat 64 d.toNat := by
  have is := Place.plus_address pointer there behind field
  rw [is] at low ⊢
  exact Place.moved_eq low

/-- The length `b.f` of a header is the value of field `f` at the call. -/
theorem ArrayGiven.count_field {b : Block} {x : Contents b.parts} (given : BlockGiven b E s x) {size o z : Nat} {place : Place} {use : Use}
    {xs : List (BitVec (size * 8))} (h : ArrayGiven ⟨size, place, .stored b.place o z, use⟩ E s xs) {d : BitVec (z * 8)}
    (field : Versions.wordView (memory s) (b.base s + BitVec.ofNat 64 o) z d) : d.toNat = xs.length := by
  have there : b.place.address s ≠ 0 := given.some
  have c : (if b.place.address s = 0 then 0 else (number (memory s) (b.place.address s + BitVec.ofNat 64 o) z).toNat) = xs.length := h.count
  rw [ite_eq_right there] at c
  exact (congrArg BitVec.toNat (number_of_view field)).symm.trans c

/-! ## 5. An array in the middle of a run -/
/-- At memory `V` the array holds `ys`. Its length never changes. Carry it like `BlockHolds`; where two paths meet, `V` is a variable. -/
structure ArrayHolds (s : State) (a : ArrayArg) (V : Bytes) (n : Nat) (ys : List (BitVec (a.size * 8))) : Prop where
  length : ys.length = n
  words : StoreLoop.Words V (a.place.address s) a.size ys

variable {a : ArrayArg} {n : Nat} {xs ys : List (BitVec (a.size * 8))}

theorem ArrayHolds.start (h : ArrayGiven a E s xs) (r : a.use = .read ∨ a.use = .update) :
    ArrayHolds s a (memory s) xs.length xs := ⟨rfl, (h.read r).2⟩

/-- A store of exactly element `i`. -/
theorem ArrayHolds.store (old : ArrayHolds s a V n ys) (low : (a.place.address s).toNat + a.size * n ≤ 2 ^ 55) {i : Nat} (hi : i < n)
    {v : BitVec (a.size * 8)} (eff : Versions.Effect V U (a.place.address s + BitVec.ofNat 64 (a.size * i)) a.size)
    (new : Versions.wordView U (a.place.address s + BitVec.ofNat 64 (a.size * i)) a.size v) :
    ArrayHolds s a U n (ys.set i v) := by
  obtain ⟨len, words⟩ := old
  subst len
  exact ⟨List.length_set, words.set low hi new eff⟩

private theorem element_fits {size i n : Nat} (hi : i < n) : size * i + size ≤ size * n := by
  simpa only [Nat.mul_succ] using Nat.mul_le_mul_left size (show i + 1 ≤ n from hi)

/-- A store somewhere else, for example into the struct that holds the pointer. -/
theorem ArrayHolds.away (old : ArrayHolds s a V n ys) {p : BitVec 64} {k : Nat} (eff : Versions.Effect V U p k)
    (apart : Versions.Apart p k (a.place.address s) (a.size * n)) : ArrayHolds s a U n ys := by
  obtain ⟨len, words⟩ := old
  subst len
  exact ⟨rfl, fun i hi => (words i hi).carry ((eff.keep apart).slice (a.size * i) a.size (element_fits hi))⟩

/-- Element `i` for a load, at any memory. -/
theorem ArrayHolds.element (h : ArrayHolds s a V n ys) {i : Nat} (hi : i < n) :
    Versions.wordView V (a.place.address s + BitVec.ofNat 64 (a.size * i)) a.size (ys[i]?.getD 0) :=
  h.words i (h.length ▸ hi)

/-! Permissions of element `i`. -/
theorem ArrayGiven.loadNow (h : ArrayGiven a E s xs) (r : a.use = .read ∨ a.use = .update) {i : Nat} (hi : i < xs.length)
    {d : BitVec (a.size * 8)} (v : Versions.wordView V (a.place.address s + BitVec.ofNat 64 (a.size * i)) a.size d) :
    ReadOK s V (a.place.address s + BitVec.ofNat 64 (a.size * i)) a.size d :=
  ((h.read r).1.sub _ _ (element_fits hi)).readOK v
theorem ArrayGiven.store (h : ArrayGiven a E s xs) (w : a.use ≠ .read) {i : Nat} (hi : i < xs.length) :
    WriteNormalOK E s (a.place.address s + BitVec.ofNat 64 (a.size * i)) a.size :=
  ((h.write w).sub _ _ (element_fits hi)).writeNormalOK
theorem ArrayGiven.span (h : ArrayGiven a E s xs) {all : List Area} {w : Bool}
    (mem : (⟨w, a.place.address s, a.size * xs.length⟩ : Area) ∈ all) {i : Nat} (hi : i < xs.length) :
    CertiFFI.Card.Interrupt.SpanAt (InAreas all) (a.place.address s + BitVec.ofNat 64 (a.size * i)) a.size a.size := by
  have low := h.low
  have fit := element_fits (size := a.size) hi
  have sum : (a.place.address s + BitVec.ofNat 64 (a.size * i)).toNat = (a.place.address s).toNat + a.size * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.size * i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [sum]; omega, ?_, fun j hj => ⟨_, mem, a.size * i + j, ?_, ?_⟩⟩
  · rw [sum]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_of_mod_eq_zero h.aligned) (Nat.dvd_mul_right _ _))
  · show a.size * i + j < a.size * xs.length
    omega
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-! Two arrays with one number of elements, where the first has an end address (`.asMany`). -/
theorem ArrayGiven.asMany {size size' p r : Nat} {place : Place} {use use' : Use} {xs : List (BitVec (size * 8))} {ys : List (BitVec (size' * 8))}
    (h : ArrayGiven ⟨size, .reg p, .endAt r, use⟩ E s xs) (k : ArrayGiven ⟨size', place, .asMany p r size, use'⟩ E s ys) (pos : 0 < size) :
    xs.length = ys.length := by
  have stop : arg 64 s r = arg 64 s p + BitVec.ofNat 64 (size * xs.length) := h.count
  have low : (arg 64 s p).toNat + size * xs.length ≤ 2 ^ 55 := h.low
  have many : ((arg 64 s r).toNat - (arg 64 s p).toNat) / size = ys.length := k.count
  have sum : (arg 64 s r).toNat = (arg 64 s p).toNat + size * xs.length := by
    rw [stop, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : size * xs.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  rw [sum, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ pos] at many
  exact many

/-! A table at any address (`.anywhere`): its bytes as numbers of 8 bytes. -/
theorem words8_length (xs : List (BitVec (1 * 8))) : (words8 xs).length = xs.length / 8 := by
  rw [words8, List.length_map, List.length_range]
theorem words8_get (xs : List (BitVec (1 * 8))) {i : Nat} (hi : i < (words8 xs).length) :
    (words8 xs)[i] = Versions.pack (fun j => xs.getD (8 * i + j) 0) 8 := by
  simp only [words8, List.getElem_map, List.getElem_range]
/-- If the memory holds the bytes, it holds number `i`. -/
theorem words8_view {p : BitVec 64} {xs : List (BitVec (1 * 8))} (w : StoreLoop.Words V p 1 xs) {i : Nat} (hi : 8 * i + 8 ≤ xs.length) :
    Versions.wordView V (p + BitVec.ofNat 64 (8 * i)) 8 (Versions.pack (fun j => xs.getD (8 * i + j) 0) 8) := by
  refine Versions.View.packWord ?_
  intro j hj
  have byte : V (p + BitVec.ofNat 64 (1 * (8 * i + j)) + BitVec.ofNat 64 0) = some ((xs[8 * i + j]?.getD 0).extractLsb' (8 * 0) 8) :=
    w (8 * i + j) (by omega) 0 (by decide)
  have place : p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (1 * (8 * i + j)) + BitVec.ofNat 64 0 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.one_mul, BitVec.add_zero]
  have value : (xs[8 * i + j]?.getD 0).extractLsb' (8 * 0) 8 = xs.getD (8 * i + j) 0 := by
    show BitVec.extractLsb' 0 (1 * 8) (xs[8 * i + j]?.getD 0) = _
    rw [extract_all, List.getD_eq_getElem?_getD]
  show V (p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) = some (xs.getD (8 * i + j) 0)
  rw [place, byte]
  exact congrArg some value
/-- The permission for the 8-byte load of number `i`, before any store. -/
theorem ArrayGiven.load8 {place : Place} {length : Length} {use : Use} {xs : List (BitVec (1 * 8))} (h : ArrayGiven ⟨1, place, length, use⟩ E s xs)
    (r : use = .read ∨ use = .update) {i : Nat} (hi : 8 * i + 8 ≤ xs.length) :
    ReadOK s (memory s) (place.address s + BitVec.ofNat 64 (8 * i)) 8 (Versions.pack (fun j => xs.getD (8 * i + j) 0) 8) := by
  have g := h.read r
  exact (g.1.sub (8 * i) 8 (by show 8 * i + 8 ≤ 1 * xs.length; omega)).readOK (words8_view g.2 hi)
/-- That load lies in the areas of the claim. The listing states alignment 1. -/
theorem ArrayGiven.span8 {place : Place} {length : Length} {use : Use} {xs : List (BitVec (1 * 8))} (h : ArrayGiven ⟨1, place, length, use⟩ E s xs)
    {all : List Area} {w : Bool} (mem : (⟨w, place.address s, 1 * xs.length⟩ : Area) ∈ all) {i : Nat} (hi : 8 * i + 8 ≤ xs.length) :
    CertiFFI.Card.Interrupt.SpanAt (InAreas all) (place.address s + BitVec.ofNat 64 (8 * i)) 8 1 := by
  have low : (place.address s).toNat + 1 * xs.length ≤ 2 ^ 55 := h.low
  refine ⟨?_, Nat.mod_one _, fun j hj => ⟨_, mem, 8 * i + j, ?_, ?_⟩⟩
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · show 8 * i + j < 1 * xs.length
    omega
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Without a table at any address, `Certified.aligned` is the old condition, also when the list of arrays is a variable. -/
theorem aligned_old {arrays : List ArrayArg} (none : arrays.any ArrayArg.anyAddress = false) (f : Code) (reaches : List Code) :
    (alignedFor arrays f && reaches.all Code.aligned) = (f :: reaches).all Code.aligned := by
  simp only [alignedFor, none, List.all_cons]

/-- At the return. -/
theorem ArraysAfter.cons_update {size : Nat} {place : Place} {length : Length} {more : List ArrayArg} {xs ys : List (BitVec (size * 8))}
    {xr : Rows more} {yr : Results more} (h : ArrayHolds s ⟨size, place, length, .update⟩ V xs.length ys) (rest : ArraysAfter s V more xr yr) :
    ArraysAfter s V (⟨size, place, length, .update⟩ :: more) (xs, xr) (ys, yr) := ⟨⟨h.length, h.words⟩, rest⟩
theorem ArraysAfter.cons_read {size : Nat} {place : Place} {length : Length} {more : List ArrayArg} {xs : List (BitVec (size * 8))}
    {xr : Rows more} {yr : Results more} (rest : ArraysAfter s V more xr yr) :
    ArraysAfter s V (⟨size, place, length, .read⟩ :: more) (xs, xr) ((), yr) := ⟨trivial, rest⟩

/-! ## 6. What a store instruction stores -/
open IsaWitness.Forms.Impl.LdstKit in
theorem stored_w (g : Vector (BitVec 64) 31) (r : BitVec 5) (h : r.toNat < 31) :
    storeData 32 r (IsaWitness.Release.Export.KitL1.onGpr g) = (g[r.toNat]).extractLsb' 0 32 := by
  simp only [storeData, Nat.ne_of_lt h, ↓reduceIte, IsaWitness.Release.Export.KitL1.onGpr, Vector.getElem?_eq_getElem h, Option.getD_some]
  rfl
open IsaWitness.Forms.Impl.LdstKit in
/-- `wzr` and `xzr`. -/
theorem stored_zero (g : Vector (BitVec 64) 31) :
    storeData 8 31 (IsaWitness.Release.Export.KitL1.onGpr g) = 0 ∧ storeData 32 31 (IsaWitness.Release.Export.KitL1.onGpr g) = 0 ∧ storeData 64 31 (IsaWitness.Release.Export.KitL1.onGpr g) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-- After a store the bytes hold the stored number, in the words of the model (`e`). -/
theorem stored_view (V : Bytes) (p : BitVec 64) (n : Nat) {d v : BitVec (n * 8)} (e : d = v) (size : n ≤ 2 ^ 64) :
    Versions.wordView (patch V p n (fun j => d.extractLsb' (8 * j) 8)) p n v := by
  subst e
  exact Versions.wordView.ofPatch V p n d size

/-! ## 7. From the condition of the header and of the path to the index -/
/-- `requires len ≤ cap` and `len ≠ cap` on this path give the index; the numbers may have different widths. -/
theorem index_of_requires {w : Nat} {len : BitVec w} {cap : BitVec 64} {n : Nat} (small : w ≤ 64) (allowed : len.toNat ≤ cap.toNat)
    (count : cap.toNat = n) (path : ¬ len.setWidth 64 = cap) : len.toNat < n := by
  subst count
  refine Nat.lt_of_le_of_ne allowed fun e => path (BitVec.eq_of_toNat_eq ?_)
  have big : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) small
  have fits := len.isLt
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  exact e
/-- The address in `strb w1, [x9, x8]`, for elements of one byte. -/
theorem byte_address {w : Nat} (small : w ≤ 64) (p : BitVec 64) (len : BitVec w) :
    p + len.setWidth 64 = p + BitVec.ofNat 64 (1 * len.toNat) := by
  have big : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) small
  have fits := len.isLt
  refine congrArg (p + ·) (BitVec.eq_of_toNat_eq ?_)
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.one_mul]

/-! ## 8. A `fill` block: its fields are collected one by one -/
/-- One field with one element, in front of the others. -/
theorem Holds.field {base : BitVec 64} {o z : Nat} {r : Ranges} {ps : List Part} {d : BitVec (z * 8)} {ys : Contents ps}
    (h : Versions.wordView V (base + BitVec.ofNat 64 o) z d) (rest : Holds V base ps ys) :
    Holds V base (⟨o, z, 1, r⟩ :: ps) (#v[d], ys) := by
  refine ⟨fun i hi => ?_, rest⟩
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  exact h
/-- At the return, for a `fill` block that cannot be missing. The old contents `x` do not matter. -/
theorem BlocksAfter.cons_fill {place : Place} {size align : Nat} {parts : List Part} {loose : Bool} {bs : List Block}
    {x y : Contents parts} {xs : Ins bs} {ys : Outs bs} (head : WrittenBlock s ⟨place, size, align, parts, .fill, false, loose⟩ V y)
    (rest : BlocksAfter s V bs xs ys) : BlocksAfter s V (⟨place, size, align, parts, .fill, false, loose⟩ :: bs) (x, xs) (y, ys) :=
  ⟨head, rest⟩

end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
