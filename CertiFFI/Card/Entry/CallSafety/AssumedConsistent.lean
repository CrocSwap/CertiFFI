/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.WorksWithRules
public import CertiFFI.Card.Entry.CallSafety.MemoryValues

/-! An assumption (`Assumed`) that passes the header check and has a fair model does not contradict itself, first step (`assumed_can`): for every
call for which the caller supplies what it asks, there are registers and a memory that fulfil all that it gives, that keep x18 to x30, and that change nothing else.
This is about registers and memory. That a whole machine state can be as promised is not shown here. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export.KitMem (Untagged)
set_option autoImplicit false
variable {s : State} {V U : Bytes} {base : BitVec 64}

/-! ## One struct -/
/-- In increasing order, without overlap. -/
def Rising : Nat → List Part → Prop
  | _, [] => True
  | low, p :: ps => low ≤ p.offset ∧ 0 < p.size ∧ Rising (p.offset + p.size * p.count) ps

theorem parts_rise {size : Nat} : {low : Nat} → (ps : List Part) → partsSound size low ps = true →
    Rising low ps ∧ ∀ p ∈ ps, p.offset + p.size * p.count ≤ size
  | _, [], _ => ⟨trivial, nofun⟩
  | low, p :: ps, h => by
    simp only [partsSound, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨a, b⟩, _⟩, _⟩, c⟩, _⟩, d⟩ := h
    have pos : 0 < p.size := by
      simp only [List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at b
      omega
    have r := parts_rise ps d
    refine ⟨⟨a, pos, r.1⟩, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact c
    · exact r.2 q hq

theorem rising_low : {low : Nat} → (ps : List Part) → Rising low ps → ∀ j, inPart ps j → low ≤ j
  | _, [], _, _, h => by obtain ⟨_, m, _⟩ := h; exact absurd m (List.not_mem_nil)
  | low, p :: ps, r, j, h => by
    obtain ⟨q, m, a, b⟩ := h
    rcases List.mem_cons.1 m with rfl | m
    · exact Nat.le_trans r.1 a
    · have := rising_low ps r.2.2 j ⟨q, m, a, b⟩
      have := r.1
      omega

theorem rising_pos : {low : Nat} → (ps : List Part) → Rising low ps → ∀ q ∈ ps, 0 < q.size
  | _, [], _, _, m => absurd m List.not_mem_nil
  | _, _ :: ps, r, q, m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact r.2.1
    · exact rising_pos ps r.2.2 q m

/-- `Holds` looks only at bytes in a part. -/
theorem Holds.onParts : (ps : List Part) → (y : Contents ps) → (∀ p ∈ ps, 0 < p.size) →
    (∀ j, inPart ps j → U (base + BitVec.ofNat 64 j) = V (base + BitVec.ofNat 64 j)) → Holds V base ps y → Holds U base ps y
  | [], _, _, _, _ => trivial
  | p :: ps, y, pos, same, h => by
    refine ⟨fun i hi j hj => ?_, Holds.onParts ps y.2 (fun q m => pos q (List.mem_cons_of_mem _ m))
      (fun j ⟨q, m, r⟩ => same j ⟨q, List.mem_cons_of_mem _ m, r⟩) h.2⟩
    have k := h.1 i hi j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at k ⊢
    refine (same _ ⟨p, List.mem_cons_self, by omega, ?_⟩).trans k
    have : p.size * i + p.size ≤ p.size * p.count := by simpa using items_fit (size := p.size) (k := 1) hi
    omega

theorem away {j o : Nat} (hj : j < 2^64) (ho : o < 2^64) :
    (base + BitVec.ofNat 64 j - (base + BitVec.ofNat 64 o)).toNat = (2^64 - o + j) % 2^64 := by
  have : base + BitVec.ofNat 64 j - (base + BitVec.ofNat 64 o) = BitVec.ofNat 64 j - BitVec.ofNat 64 o := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [this, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt ho]

/-- Any contents can be written into a struct, and only the bytes of its parts change. -/
theorem fill_parts {size : Nat} (small : size ≤ 2^55) : {low : Nat} → (ps : List Part) → Rising low ps → (∀ p ∈ ps, p.offset + p.size * p.count ≤ size) →
    (y : Contents ps) → (V : Bytes) → ∃ U, Holds U base ps y ∧ (∀ j < size, ¬ inPart ps j → U (base + BitVec.ofNat 64 j) = V (base + BitVec.ofNat 64 j)) ∧
      (∀ q, ¬ bytes base size q → U q = V q) ∧ ∀ q, U q = V q ∨ (U q).isSome = true
  | _, [], _, _, _, V => ⟨V, trivial, fun _ _ _ => rfl, fun _ _ => rfl, fun _ => .inl rfl⟩
  | low, p :: ps, r, fits, y, V => by
    obtain ⟨U, holds, gaps, out, tot⟩ := fill_parts small ps r.2.2 (fun q m => fits q (List.mem_cons_of_mem _ m)) y.2 V
    have fit := fits p List.mem_cons_self
    have pos := r.2.1
    let f : Nat → BitVec 8 := fun k => if h : k / p.size < p.count then (y.1[k / p.size]).extractLsb' (8 * (k % p.size)) 8 else 0
    refine ⟨patch U (base + BitVec.ofNat 64 p.offset) (p.size * p.count) f, ⟨fun i hi j hj => ?_, ?_⟩, fun j hj no => ?_, fun q no => ?_, fun q => ?_⟩
    · have : p.size * i + p.size ≤ p.size * p.count := by simpa using items_fit (size := p.size) (k := 1) hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have d := away (base := base) (j := p.offset + p.size * i + j) (o := p.offset) (by omega) (by omega)
      have d' : (2^64 - p.offset + (p.offset + p.size * i + j)) % 2^64 = p.size * i + j := by omega
      rw [d'] at d
      have q : (p.size * i + j) / p.size = i := by rw [Nat.mul_add_div pos, Nat.div_eq_of_lt hj, Nat.add_zero]
      have m : (p.size * i + j) % p.size = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      simp only [patch, d, f]
      rw [ite_eq_left (by omega)]
      simp only [q, m, hi, dite_true]
    · refine Holds.onParts ps y.2 (rising_pos ps r.2.2) (fun j hj => ?_) holds
      · have lo := rising_low ps r.2.2 j hj
        obtain ⟨q, m, a, b⟩ := hj
        have := fits q (List.mem_cons_of_mem _ m)
        have d := away (base := base) (j := j) (o := p.offset) (by omega) (by omega)
        simp only [patch, d]
        rw [ite_eq_right (by omega)]
    · have d := away (base := base) (j := j) (o := p.offset) (by omega) (by omega)
      have a : ¬ inPart ps j := fun ⟨q, m, h⟩ => no ⟨q, List.mem_cons_of_mem _ m, h⟩
      have b : ¬ (p.offset ≤ j ∧ j < p.offset + p.size * p.count) := fun h => no ⟨p, List.mem_cons_self, h⟩
      simp only [patch, d]
      rw [ite_eq_right (by omega)]
      exact gaps j hj a
    · simp only [patch]
      rw [ite_eq_right, out q no]
      intro h
      refine no ⟨p.offset + (q - (base + BitVec.ofNat 64 p.offset)).toNat, by omega, ?_⟩
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    · simp only [patch]
      split
      · exact .inr rfl
      · exact tot q

/-! ## All structs -/
/-- No byte lies in two written structs. -/
def Separate (s : State) : (bs : List Block) → Ins bs → Prop
  | [], _ => True
  | b :: bs, x => (∀ q, b.use.writes = true → (OrNull.option b.null x.1).isSome = true → bytes (b.base s) b.size q →
      ∀ a ∈ areas s bs x.2, a.written = true → ¬ bytes a.start a.size q) ∧ Separate s bs x.2

/-- `BlocksAfter` looks only at the bytes of written structs. -/
theorem BlocksAfter.onAreas : (bs : List Block) → (x : Ins bs) → (y : Outs bs) → (∀ b ∈ bs, partsSound b.size 0 b.parts = true) →
    (∀ a ∈ areas s bs x, a.written = true → ∀ q, bytes a.start a.size q → U q = V q) → BlocksAfter s V bs x y → BlocksAfter s U bs x y
  | [], _, _, _, _, _ => trivial
  | b :: bs, x, y, sound, same, h => by
    refine ⟨?_, BlocksAfter.onAreas bs x.2 y.2 (fun c m => sound c (List.mem_cons_of_mem _ m)) (fun a m => same a (List.mem_cons_of_mem _ m)) h.2⟩
    have first := h.1
    have here := same _ List.mem_cons_self
    have rise := parts_rise b.parts (sound b List.mem_cons_self)
    have key : ∀ z, b.use.writes = true → (OrNull.option b.null x.1).isSome = true → WrittenBlock s b V z → WrittenBlock s b U z := by
      intro z w some_ old
      rw [some_] at here
      have eq : ∀ j < b.size, U (b.base s + BitVec.ofNat 64 j) = V (b.base s + BitVec.ofNat 64 j) := fun j hj => here w _ ⟨j, hj, rfl⟩
      exact ⟨Holds.onParts b.parts z (rising_pos _ rise.1) (fun j ⟨q, m, a, c⟩ => eq j (Nat.lt_of_lt_of_le c (rise.2 q m))) old.1, old.2.1,
        fun t j hj no => (eq j hj).trans (old.2.2 t j hj no)⟩
    obtain ⟨place, size, align, parts, use, null, loose⟩ := b
    cases use <;> cases null <;> simp only [OrNull.option, Back.option] at first key ⊢
    all_goals first
      | exact first
      | exact key _ rfl rfl first
      | (rcases hx : x.1 with _ | x1 <;> rcases hy : y.1 with _ | y1 <;> simp only [hx, hy] at first key ⊢ <;>
          first | exact first | exact key _ rfl rfl first)

/-- THE POINT: for every call there is a memory that does what the description and the model say. -/
theorem blocks_can (s : State) : (bs : List Block) → (x : Ins bs) → (y : Outs bs) →
    (∀ b ∈ bs, partsSound b.size 0 b.parts = true ∧ b.size ≤ 2^55 ∧ b.use.reads = true) → Separate s bs x → KeepsNull bs x y → KeepsValid bs x y →
    ∃ V, BlocksAfter s V bs x y ∧ OthersUnchanged s (areas s bs x) V ∧ ∀ q, V q = memory s q ∨ (V q).isSome = true
  | [], _, _, _, _, _, _ => ⟨memory s, trivial, fun _ _ => rfl, fun _ => .inl rfl⟩
  | b :: bs, x, y, ok, sep, null_, valid => by
    obtain ⟨V, after, others, tot⟩ := blocks_can s bs x.2 y.2 (fun c m => ok c (List.mem_cons_of_mem _ m)) sep.2 null_.2 valid.2
    obtain ⟨sound, small, reads⟩ := ok b List.mem_cons_self
    have rise := parts_rise b.parts sound
    have out : ∀ q, (∀ a ∈ areas s (b :: bs) x, a.written = true → ¬ bytes a.start a.size q) → V q = memory s q :=
      fun q h => others q fun a m => h a (List.mem_cons_of_mem _ m)
    have write : ∀ z, b.use.writes = true → (OrNull.option b.null x.1).isSome = true → Valid b.parts z →
        ∃ U, WrittenBlock s b U z ∧ BlocksAfter s U bs x.2 y.2 ∧ OthersUnchanged s (areas s (b :: bs) x) U ∧ ∀ q, U q = memory s q ∨ (U q).isSome = true := by
      intro z w some_ v
      obtain ⟨U, holds, gaps, far, new⟩ := fill_parts (base := b.base s) small b.parts rise.1 rise.2 z V
      have mine := sep.1
      refine ⟨U, ⟨holds, v, fun _ j hj no => (gaps j hj no).trans (others _ fun a m wr => mine _ w some_ ⟨j, hj, rfl⟩ a m wr)⟩, ?_, ?_, fun q => ?_⟩
      · refine BlocksAfter.onAreas bs x.2 y.2 (fun c m => (ok c (List.mem_cons_of_mem _ m)).1) (fun a m wr q hq => far q fun h => ?_) after
        exact mine q w some_ h a m wr hq
      · intro q h
        have first := h _ List.mem_cons_self w
        rw [some_] at first
        exact (far q first).trans (out q h)
      · rcases new q with e | e
        · rw [e]; exact tot q
        · exact .inr e
    have n1 := null_.1
    have v1 := valid.1
    obtain ⟨place, size, align, parts, use, null, loose⟩ := b
    cases use with
    | fill => exact Bool.noConfusion (show false = true from reads)
    | scratch => exact Bool.noConfusion (show false = true from reads)
    | read =>
      cases null with
      | false => exact ⟨V, ⟨Or.inl rfl, after⟩, out, tot⟩
      | true =>
        rcases hx : x.1 with _ | x1
        · exact ⟨V, ⟨by simp [OrNull.option, Back.option, hx], after⟩, out, tot⟩
        · exact ⟨V, ⟨by simp [OrNull.option, Back.option, hx], after⟩, out, tot⟩
    | update =>
      cases null with
      | false =>
        obtain ⟨U, a, c, d⟩ := write y.1 rfl rfl v1
        exact ⟨U, ⟨a, c⟩, d⟩
      | true =>
        have n2 : Option.isSome (α := Contents parts) x.1 = Option.isSome (α := Contents parts) y.1 := n1 rfl
        rcases hx : x.1 with _ | x1 <;> rcases hy : y.1 with _ | y1
        · exact ⟨V, ⟨by simp [OrNull.option, Back.option, hx, hy], after⟩, out, tot⟩
        · rw [hx, hy] at n2; exact absurd n2 (by simp)
        · rw [hx, hy] at n2; exact absurd n2 (by simp)
        · have v2 : Valid parts y1 := by simpa [Back.option, OrNull.option, hy] using v1
          obtain ⟨U, a, c, d⟩ := write y1 rfl (by simp [OrNull.option, hx]) v2
          exact ⟨U, ⟨by simpa [OrNull.option, Back.option, hx, hy] using a, c⟩, d⟩

/-! ## The contents before the call are fixed by the memory -/
theorem word_one {p : BitVec 64} {n : Nat} {a b : BitVec (n * 8)} (x : Versions.wordView V p n a) (y : Versions.wordView V p n b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hi : k / 8 < n := by omega
  have e := Option.some.inj ((x _ hi).symm.trans (y _ hi))
  have g := congrArg (fun z => z.getLsbD (k % 8)) e
  have m : k % 8 < 8 := Nat.mod_lt _ (by decide)
  simp only [BitVec.getLsbD_extractLsb', m, decide_true, Bool.true_and, Nat.div_add_mod] at g
  exact g

theorem contents_one : (ps : List Part) → {x y : Contents ps} → Holds V base ps x → Holds V base ps y → x = y
  | [], _, _, _, _ => rfl
  | _ :: ps, _, _, a, b => Prod.ext (Vector.ext fun i hi => word_one (a.1 i hi) (b.1 i hi)) (contents_one ps a.2 b.2)

theorem absent_zero (s : State) : (p : Place) → p.absent s → p.address s = 0
  | .reg _, h | .belowSP _, h | .start _, h | .thread _, h | .stored _ _, h => h
  | .before p _, h => by simp only [Place.address, absent_zero s p h, ite_true]
  | .after p _, h => by simp only [Place.address, absent_zero s p h, ite_true]
  | .plus p _ _ _, h => by simp only [Place.address, absent_zero s p h, ite_true]

theorem ins_one {E E' : Env} : (bs : List Block) → (∀ b ∈ bs, b.use.reads = true) → {x y : Ins bs} → All E s bs x → All E' s bs y → x = y
  | [], _, _, _, _, _ => rfl
  | b :: bs, reads, x, y, a, c => by
    refine Prod.ext ?_ (ins_one bs (fun d m => reads d (List.mem_cons_of_mem _ m)) a.2 c.2)
    have r : b.use = .read ∨ b.use = .update := by simpa [Use.reads] using reads b List.mem_cons_self
    have one : ∀ {u v}, BlockGiven b E s u → BlockGiven b E' s v → u = v := fun g h => contents_one b.parts (g.read r).2.1 (h.read r).2.1
    have no : ∀ {F u}, BlockGiven b F s u → b.place.absent s → False := fun g h => g.some (absent_zero s b.place h)
    have a := a.1
    have c := c.1
    obtain ⟨place, size, align, parts, use, null, loose⟩ := b
    cases null with
    | false => exact one a c
    | true =>
      rcases hx : x.1 with _ | x1 <;> rcases hy : y.1 with _ | y1 <;> simp only [OrNull.option, hx, hy] at a c
      · rfl
      · exact (no c a).elim
      · exact (no a c).elim
      · exact congrArg some (one a c)

/-- The caller's condition gives `Separate`. -/
theorem apart_tail {a : Area} {all : List Area} (h : ApartAll [] (a :: all)) : ApartAll [] all := fun i j hi hj lt => by
  have := h (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega)
  simpa using this
theorem separate_of (s : State) : (bs : List Block) → (x : Ins bs) → ApartAll [] (areas s bs x) → Separate s bs x
  | [], _, _ => trivial
  | b :: bs, x, h => by
    refine ⟨fun q w some_ mine a m wr other => ?_, separate_of s bs x.2 (apart_tail h)⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
    have k := h 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ _)
    simp only [areas, List.getElem_cons_zero, List.getElem_cons_succ, List.not_mem_nil, false_and, or_false] at k
    rcases k with k | k
    · exact Bool.noConfusion (k.1.symm.trans w)
    · obtain ⟨i, hi, e⟩ := mine
      obtain ⟨l, hl, f⟩ := other
      simp only [some_, ite_true] at k
      have := k l hl
      rw [← f, e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at this
      have := Nat.mod_le i (2^64)
      omega

/-! ## One array -/
theorem fill_list {k n : Nat} (pos : 0 < k) (small : k * n ≤ 2^55) (w : List (BitVec (k * 8))) (len : w.length = n) (V : Bytes) :
    ∃ U, StoreLoop.Words U base k w ∧ (∀ q, ¬ bytes base (k * n) q → U q = V q) ∧ ∀ q, U q = V q ∨ (U q).isSome = true := by
  subst len
  obtain ⟨U, holds, _, out⟩ := fill_parts (base := base) small (low := 0) [⟨0, k, w.length, []⟩] ⟨Nat.le_refl _, pos, trivial⟩
    (fun p m => by obtain rfl := List.mem_singleton.1 m; simp) (⟨w.toArray, by simp⟩, ()) V
  refine ⟨U, fun i hi => ?_, out⟩
  have h := holds.1 i hi
  simpa [hi] using h

theorem words_same {k : Nat} {w : List (BitVec (k * 8))} (same : ∀ q, bytes base (k * w.length) q → U q = V q)
    (h : StoreLoop.Words V base k w) : StoreLoop.Words U base k w := fun i hi j hj => by
  have e := h i hi j hj
  refine (same _ ⟨k * i + j, ?_, ?_⟩).trans e
  · have : k * i + k ≤ k * w.length := by simpa using items_fit (size := k) (k := 1) hi
    omega
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem words_one {k : Nat} {x y : List (BitVec (k * 8))} (len : x.length = y.length) (a : StoreLoop.Words V base k x) (b : StoreLoop.Words V base k y) :
    x = y := List.ext_getElem len fun i hi hj => by
  have := word_one (a i hi) (b i hj)
  simpa [hi, hj] using this

/-! ## All arrays -/
/-- Two written areas at different places of the list have no byte in common. -/
theorem apart_bytes_of {all : List Area} (h : ApartAll [] all) {i j : Nat} (hi : i < all.length) (hj : j < all.length) (lt : i < j)
    (w : all[i].written = true) {q : BitVec 64} (mine : bytes all[i].start all[i].size q) : ¬ bytes all[j].start all[j].size q := fun other => by
  have k := h i j hi hj lt
  simp only [List.not_mem_nil, false_and, or_false] at k
  rcases k with k | k
  · exact Bool.noConfusion (k.1.symm.trans w)
  · obtain ⟨a, ha, e⟩ := mine
    obtain ⟨l, hl, f⟩ := other
    have := k l hl
    rw [← f, e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at this
    have := Nat.mod_le a (2^64)
    omega
theorem apart_first {a : Area} {all : List Area} (h : ApartAll [] (a :: all)) (w : a.written = true) {q : BitVec 64} (mine : bytes a.start a.size q)
    {b : Area} (m : b ∈ all) : ¬ bytes b.start b.size q := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
  exact apart_bytes_of h (i := 0) (j := j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ _) w mine
theorem apart_left {l m : List Area} (h : ApartAll [] (l ++ m)) : ApartAll [] l := fun i j hi hj lt => by
  have := h i j (by simp; omega) (by simp; omega) lt
  simpa [List.getElem_append_left hi, List.getElem_append_left hj] using this
theorem apart_right {l m : List Area} (h : ApartAll [] (l ++ m)) : ApartAll [] m := by
  induction l with
  | nil => simpa using h
  | cons a l ih => exact ih (apart_tail h)
theorem apart_across {l m : List Area} (h : ApartAll [] (l ++ m)) {a b : Area} (ha : a ∈ l) (hb : b ∈ m) (w : a.written = true) {q : BitVec 64}
    (mine : bytes a.start a.size q) : ¬ bytes b.start b.size q := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons c l ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact apart_first h w mine (List.mem_append_right _ hb)
    · exact ih (apart_tail h) ha

theorem ArraysAfter.onAreas : (more : List ArrayArg) → (x : Rows more) → (z : Results more) → (∀ a ∈ more, 0 < a.size) →
    (∀ a ∈ arrayAreas s more x, a.written = true → ∀ q, bytes a.start a.size q → U q = V q) → ArraysAfter s V more x z → ArraysAfter s U more x z
  | [], _, _, _, _, _ => trivial
  | a :: more, x, z, pos, same, h => by
    refine ⟨?_, ArraysAfter.onAreas more x.2 z.2 (fun c m => pos c (List.mem_cons_of_mem _ m)) (fun c m => same c (List.mem_cons_of_mem _ m)) h.2⟩
    have first := h.1
    have here := same _ List.mem_cons_self
    have p := pos a List.mem_cons_self
    obtain ⟨size, place, length, use⟩ := a
    cases use with
    | read => trivial
    | scratch => trivial
    | update => exact ⟨first.1, words_same (fun q hq => here rfl q (by rw [← first.1]; exact hq)) first.2⟩
    | fill => exact ⟨first.1, words_same (fun q hq => here rfl q (by rw [← first.1]; exact hq)) first.2⟩

theorem arrays_can {E : Env} (s : State) : (more : List ArrayArg) → (x : Rows more) → (z : Results more) → (∀ a ∈ more, 0 < a.size) →
    Supply E s more x → ApartAll [] (arrayAreas s more x) → KeepsLength more x z → (V : Bytes) →
    ∃ U, ArraysAfter s U more x z ∧ (∀ q, (∀ a ∈ arrayAreas s more x, a.written = true → ¬ bytes a.start a.size q) → U q = V q) ∧ ∀ q, U q = V q ∨ (U q).isSome = true
  | [], _, _, _, _, _, _, V => ⟨V, trivial, fun _ _ => rfl, fun _ => .inl rfl⟩
  | a :: more, x, z, pos, given, apart, len, V0 => by
    obtain ⟨V, after, others, tot⟩ := arrays_can s more x.2 z.2 (fun c m => pos c (List.mem_cons_of_mem _ m)) given.2 (apart_tail apart) len.2 V0
    have p := pos a List.mem_cons_self
    have small : a.size * x.1.length ≤ 2^55 := by have := given.1.low; omega
    have out : ∀ q, (∀ c ∈ arrayAreas s (a :: more) x, c.written = true → ¬ bytes c.start c.size q) → V q = V0 q :=
      fun q h => others q fun c m => h c (List.mem_cons_of_mem _ m)
    have write : a.use.writes = true → ∀ w : List (BitVec (a.size * 8)), w.length = x.1.length →
        ∃ U, (w.length = x.1.length ∧ StoreLoop.Words U (a.place.address s) a.size w) ∧ ArraysAfter s U more x.2 z.2 ∧
          (∀ q, (∀ c ∈ arrayAreas s (a :: more) x, c.written = true → ¬ bytes c.start c.size q) → U q = V0 q) ∧ ∀ q, U q = V0 q ∨ (U q).isSome = true := by
      intro wr w l
      obtain ⟨U, words, far, new⟩ := fill_list (base := a.place.address s) p small w l V
      refine ⟨U, ⟨l, words⟩, ?_, fun q h => (far q (h _ List.mem_cons_self wr)).trans (out q h), fun q => ?_⟩
      · exact ArraysAfter.onAreas more x.2 z.2 (fun c m => pos c (List.mem_cons_of_mem _ m))
          (fun c m _ q hq => far q fun h => apart_first apart wr h m hq) after
      · rcases new q with e | e
        · rw [e]; exact tot q
        · exact .inr e
    have l1 := len.1
    obtain ⟨size, place, length, use⟩ := a
    cases use with
    | read => exact ⟨V, ⟨trivial, after⟩, out, tot⟩
    | scratch => exact ⟨V, ⟨trivial, after⟩, out, tot⟩
    | update => obtain ⟨U, a, c, d⟩ := write rfl z.1 l1; exact ⟨U, ⟨a, c⟩, d⟩
    | fill => obtain ⟨U, a, c, d⟩ := write rfl z.1 l1; exact ⟨U, ⟨a, c⟩, d⟩

theorem rows_one {E E' : Env} : (more : List ArrayArg) → (∀ a ∈ more, a.tied = true) → {x y : Rows more} → Supply E s more x → Supply E' s more y → x = y
  | [], _, _, _, _, _ => rfl
  | a :: more, ok, x, y, g, h => by
    refine Prod.ext ?_ (rows_one more (fun d m => ok d (List.mem_cons_of_mem _ m)) g.2 h.2)
    have k := ok a List.mem_cons_self
    simp only [ArrayArg.tied, Bool.and_eq_true] at k
    have r : a.use = .read ∨ a.use = .update := by simpa [Use.reads] using k.1.2
    refine words_one ?_ (g.1.read r).2 (h.1.read r).2
    have c := g.1.count
    have d := h.1.count
    have t := k.2
    cases e : a.length <;> simp only [e, Length.settled] at c d t
    all_goals first
      | exact c.symm.trans d
      | exact c.trans d.symm
      | exact absurd t (by decide)

/-! ## The assumption as a whole -/
/-- The result can stand in the registers, and x18 to x30 are as before. -/
theorem answer_can (v : State) (n : Nat → Nat) : (r : Answer) → r.simple = true → (x : r.Value) →
    ∃ g : Vector (BitVec 64) 31, r.Holds v g x n ∧ ∀ j (_ : j < 31), 18 ≤ j → g[j] = v.regs.gpr[j]
  | .void, _, _ => ⟨v.regs.gpr, trivial, fun _ _ _ => rfl⟩
  | .bits r low w, h, x => by
    simp only [Answer.simple, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hr, rfl⟩, hw⟩ := h
    revert x
    intro (x : BitVec w)
    refine ⟨v.regs.gpr.set r (x.setWidth 64), ?_, fun j hj far => ?_⟩
    · show reg w _ r = x
      rw [reg_low _ r (by omega) hw]
      simp only [Vector.getElem_set_self]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi, show i < 64 by omega]
    · rw [Vector.getElem_set_ne]
      omega

theorem Assumed.shape {a : Assumed} (h : a.sound = true) :
    (∀ b ∈ a.blocks, partsSound b.size 0 b.parts = true ∧ b.size ≤ 2^55 ∧ b.use.reads = true) ∧ (∀ b ∈ a.arrays, b.tied = true) ∧ a.answer.simple = true := by
  simp only [Assumed.sound, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_, header⟩, blocks⟩, arrays⟩, answer⟩ := h
  have each : a.blocks.all (Block.sound a.blocks) = true := by
    simp only [Works.headerSound, Bool.and_eq_true] at header
    exact header.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  refine ⟨fun b m => ?_, List.all_eq_true.1 arrays, answer⟩
  have one := List.all_eq_true.1 each b m
  simp only [Block.sound, Bool.and_eq_true, decide_eq_true_eq] at one
  refine ⟨by simp only [one], ?_, List.all_eq_true.1 blocks b m⟩
  have : b.size ≤ 65536 := by simp only [one]
  omega

/-- All bytes of the described areas lie at ordinary addresses. -/
theorem low_byte {p q : BitVec 64} {n : Nat} (low : p.toNat + n ≤ 2^55) (h : bytes p n q) : Untagged q := by
  obtain ⟨i, hi, rfl⟩ := h
  exact KitMem.Untagged.of_lt (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
theorem areas_low {E : Env} {s : State} : (bs : List Block) → (x : Ins bs) → All E s bs x → ∀ a ∈ areas s bs x, ∀ q, bytes a.start a.size q → Untagged q
  | [], _, _, _, m, _, _ => absurd m List.not_mem_nil
  | b :: bs, x, h, a, m, q, hq => by
    rcases List.mem_cons.1 m with rfl | m
    · have g := h.1
      rcases hx : OrNull.option b.null x.1 with _ | y
      · simp only [hx] at hq
        obtain ⟨i, hi, _⟩ := hq
        exact absurd hi (by simp)
      · simp only [hx] at g hq
        exact low_byte g.low hq
    · exact areas_low bs x.2 h.2 a m q hq
theorem arrayAreas_low {E : Env} {s : State} : (more : List ArrayArg) → (x : Rows more) → Supply E s more x →
    ∀ a ∈ arrayAreas s more x, ∀ q, bytes a.start a.size q → Untagged q
  | [], _, _, _, m, _, _ => absurd m List.not_mem_nil
  | b :: more, x, h, a, m, q, hq => by
    rcases List.mem_cons.1 m with rfl | m
    · exact low_byte h.1.low hq
    · exact arrayAreas_low more x.2 h.2 a m q hq

theorem assumed_can {a : Assumed} (sound : a.sound = true) (fair : a.Fair) {E : Env} {v : State} (owes : a.contract.Owes a.room E v) :
    ∃ (g : Vector (BitVec 64) 31) (V : Bytes), (∀ t : State, t.regs.gpr = g → (∀ q, Untagged q → memory t q = V q) → a.contract.Gives v t) ∧
      (∀ j (_ : j < 31), 18 ≤ j → g[j] = v.regs.gpr[j]) ∧ (∀ q, ¬ a.contract.Changes v q → V q = memory v q) ∧
      ∀ q, V q = memory v q ∨ (V q).isSome = true := by
  obtain ⟨shape, rows, simple⟩ := Assumed.shape sound
  obtain ⟨_, xs, ys, given, supply, may, apart⟩ := owes
  have apart := apart_tail apart
  have pos : ∀ b ∈ a.arrays, 0 < b.size := fun b m => by
    have := rows b m
    simp only [ArrayArg.tied, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1
  obtain ⟨g, hg, kept⟩ := answer_can v (lengths a.arrays ys) a.answer simple (a.value v xs ys).1
  obtain ⟨V, after, others, tot⟩ := blocks_can v a.blocks xs (a.value v xs ys).2.1 shape (separate_of v a.blocks xs (apart_left apart))
    (fair.nulls v xs ys) (fair.valid v xs ys)
  obtain ⟨U, lists, far, new⟩ := arrays_can v a.arrays ys (a.value v xs ys).2.2 pos supply (apart_right apart) (fair.lengths v xs ys) V
  refine ⟨g, U, ?_, kept, fun q no => ?_, fun q => ?_⟩
  · rintro t rfl same E' xs' ys' c d _
    obtain rfl := ins_one a.blocks (fun b m => (shape b m).2.2) given c
    obtain rfl := rows_one a.arrays rows supply d
    refine ⟨hg, ?_, ArraysAfter.onAreas a.arrays ys _ pos (fun e m _ q hq => same q (arrayAreas_low a.arrays ys supply e m q hq)) lists⟩
    exact BlocksAfter.onAreas a.blocks xs _ (fun b m => (shape b m).1) (fun e m w q hq =>
      (same q (areas_low a.blocks xs given e m q hq)).trans (far q fun f n _ => apart_across apart m n w hq)) after
  · refine (far q fun c m w h => no ?_).trans (others q fun c m w h => no ?_)
    · exact ⟨E, xs, ys, given, supply, may, c, List.mem_append_right _ m, w, h⟩
    · exact ⟨E, xs, ys, given, supply, may, c, List.mem_append_left _ m, w, h⟩
  · rcases new q with e | e
    · rw [e]; exact tot q
    · exact .inr e
end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
