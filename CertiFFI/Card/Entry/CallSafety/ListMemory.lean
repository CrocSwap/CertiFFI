/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.WorksWrite
public import CertiFFI.Card.Entry.CallSafety.LoopEnd
public import CertiFFI.Card.Entry.CallSafety.TransferOps
public import CertiFFI.Card.Entry.CallSafety.CompareValue
public import CertiFFI.Card.Entry.CallSafety.JointData
@[expose] public noncomputable section
/-! A list is indexed by incoming pointers and contents in traversal order.
The path alone implies distinct pointers. Byte separation is needed for
writes. The claim supplies it for update nodes through `ApartAll`.
`fromCall` and `toWritten` use the same entry addresses even after stores. -/
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Interrupt
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Entry.CallSafety.Claim (memory)
open CertiFFI.Card.Entry.CallSafety.Versions
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory.Linked

abbrev Ptr := BitVec 64

/-- Addresses in a walk are incoming pointers. Subtract `back` to get the block. -/
structure Node where
  b : Block
  link : Nat
  back : Nat

abbrev Node.Val (n : Node) := Contents n.b.parts
def Node.base (n : Node) (a : Ptr) := a - BitVec.ofNat 64 n.back
def Node.slot (n : Node) (a : Ptr) := a + BitVec.ofNat 64 n.link
def Node.next (n : Node) (V : Bytes) (a : Ptr) : Ptr := number V (n.slot a) 8

theorem Node.slot_eq (n : Node) (a : Ptr) :
    n.slot a = n.base a + BitVec.ofNat 64 (n.back + n.link) := by
  unfold Node.slot Node.base
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

structure Cell (V : Bytes) (n : Node) (a : Ptr) (x : n.Val) : Prop where
  live : a ≠ 0
  some : n.base a ≠ 0
  low : (n.base a).toNat + n.b.size ≤ 2^55
  aligned : (n.base a).toNat % n.b.align = 0
  holds : Holds V (n.base a) n.b.parts x
  valid : Valid n.b.parts x

/-- A segment stops before q. Its last outgoing pointer equals q. -/
inductive Piece (V : Bytes) (n : Node) (q : Ptr) :
    Ptr → List Ptr → List n.Val → Prop where
  | nil : Piece V n q q [] []
  | cons {a as' x xs} : Cell V n a x → Piece V n q (n.next V a) as' xs →
      Piece V n q a (a :: as') (x :: xs)

abbrev ListAt (V : Bytes) (n : Node) := Piece V n 0

variable {n : Node} {V U : Bytes} {a p q r : Ptr} {ps qs : List Ptr}
  {x y : n.Val} {xs ys : List n.Val} {i j : Nat}

theorem Piece.length (h : Piece V n q p ps xs) : ps.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

theorem ListAt.zero (h : ListAt V n p ps xs) : p = 0 ↔ xs = [] := by
  cases h with
  | nil => simp
  | cons c _ => exact ⟨fun e => absurd e c.live, fun e => nomatch e⟩

theorem Piece.uncons (h : Piece V n q p (a :: ps) (x :: xs)) :
    p = a ∧ Cell V n a x ∧ Piece V n q (n.next V a) ps xs := by
  cases h with | cons c t => exact ⟨rfl,c,t⟩

theorem Piece.append (h : Piece V n q p ps xs) (t : Piece V n r q qs ys) :
    Piece V n r p (ps ++ qs) (xs ++ ys) := by
  induction h with
  | nil => exact t
  | cons c _ ih => exact .cons c ih

theorem Piece.cut (h : Piece V n q p ps xs) (k : Nat) :
    ∃ m, Piece V n m p (ps.take k) (xs.take k) ∧
      Piece V n q m (ps.drop k) (xs.drop k) := by
  induction h generalizing k with
  | nil => exact ⟨q, by simp [Piece.nil], by simp [Piece.nil]⟩
  | @cons a as' x xs c t ih =>
    cases k with
    | zero => exact ⟨a,.nil,.cons c t⟩
    | succ k =>
      obtain ⟨m,b,d⟩ := ih k
      exact ⟨m,.cons c b,d⟩

def cursor (ps : List Ptr) (q : Ptr) (i : Nat) := ps[i]?.getD q

theorem Piece.head (h : Piece V n q p ps xs) : cursor ps q 0 = p := by cases h <;> rfl

theorem Piece.get (h : Piece V n q p ps xs) (hi : i < xs.length) :
    Cell V n (cursor ps q i) xs[i] ∧ n.next V (cursor ps q i) = cursor ps q (i+1) := by
  induction h generalizing i with
  | nil => simp at hi
  | cons c t ih =>
    cases i with
    | zero => exact ⟨c,t.head.symm⟩
    | succ i => exact ih (Nat.lt_of_succ_lt_succ hi)

theorem ListAt.live (h : ListAt V n p ps xs) (hi : i < xs.length) :
    cursor ps 0 i ≠ 0 := (h.get hi).1.live

theorem Piece.endAt (h : Piece V n q p ps xs) : cursor ps q xs.length = q := by
  simp [cursor, ← h.length]

theorem ListAt.distinct (h : ListAt V n p ps xs) (lt : i < j) (le : j ≤ xs.length) :
    cursor ps 0 i ≠ cursor ps 0 j := by
  intro eq
  have same (k : Nat) (hk : j+k ≤ xs.length) : cursor ps 0 (i+k) = cursor ps 0 (j+k) := by
    induction k with
    | zero => exact eq
    | succ k ih =>
      rw [← Nat.add_assoc, ← Nat.add_assoc j, ← (h.get (i := i+k) (by omega)).2, ← (h.get (i := j+k) (by omega)).2, ih (by omega)]
  have later := same (xs.length-j) (by omega)
  rw [Nat.add_sub_of_le le, h.endAt] at later
  exact h.live (by omega) later

theorem ListAt.nodup (h : ListAt V n p ps xs) : ps.Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  have d := h.distinct lt (by rw [← h.length]; omega)
  simpa [cursor,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using d

/-- Repeatedly load the link. The chain claim treats a missing byte as zero.
`followAt` below proves a real load when the slot fits in a granted node. -/
def walk (V : Bytes) (n : Node) (p : Ptr) : Nat → Ptr
  | 0 => p
  | i+1 => n.next V (walk V n p i)

theorem Piece.walk_eq (h : Piece V n q p ps xs) (le : i ≤ xs.length) :
    walk V n p i = cursor ps q i := by
  induction i with
  | zero => exact h.head.symm
  | succ i ih =>
    rw [walk,ih (by omega)]
    exact (h.get le).2

theorem ListAt.terminates (h : ListAt V n p ps xs) :
    (∀ i < xs.length, walk V n p i ≠ 0) ∧ walk V n p xs.length = 0 := by
  refine ⟨fun i hi => ?_,(h.walk_eq (Nat.le_refl _)).trans h.endAt⟩
  rw [h.walk_eq (Nat.le_of_lt hi)]
  exact h.live hi

theorem ListAt.bases (h : ListAt V n p ps xs) : (ps.map n.base).Nodup := by
  apply h.nodup.map
  intro a b ne e
  apply ne
  have eq := congrArg (fun v => v + BitVec.ofNat 64 n.back) e
  simpa only [Node.base,BitVec.sub_add_cancel] using eq

abbrev layout (c : Chain) (b : Block) : Node := ⟨b,c.link,c.back⟩
def addresses (c : Chain) (s : State) (k : Nat) :=
  (List.range k).map fun i => (c.place i).address s
abbrev footprint (c : Chain) (b : Block) (s : State) (k : Nat) :=
  (List.range k).map fun i => (⟨b.use.writes, (c.node b i).base s, b.size⟩ : Area)

variable {c : Chain} {b : Block} {s : State} {E : Env} {k : Nat}

theorem member (hi : i < k) :
    (⟨b.use.writes, (c.node b i).base s, b.size⟩ : Area) ∈ footprint c b s k :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

theorem base_eq (live : (c.place i).address s ≠ 0) :
    (layout c b).base ((c.place i).address s) = (c.node b i).base s := by
  unfold Node.base layout Chain.node Block.base
  cases e : c.back with
  | zero => simp
  | succ k => simp only [Place.address,ite_eq_right live]

theorem cursor_eq (ends : c.Ends s k) (le : i ≤ k) :
    cursor (addresses c s k) 0 i = (c.place i).address s := by
  rcases Nat.eq_or_lt_of_le le with e|lt
  · subst i
    simp [cursor,addresses,ends.2]
  · simp [cursor,addresses,lt]

theorem Piece.of_get (len : ps.length = xs.length) (hd : cursor ps q 0 = p)
    (each : ∀ i (hi : i < xs.length), Cell V n (cursor ps q i) xs[i] ∧
      n.next V (cursor ps q i) = cursor ps q (i+1)) : Piece V n q p ps xs := by
  induction xs generalizing ps p with
  | nil =>
    have e : ps = [] := List.eq_nil_of_length_eq_zero len
    subst ps p
    exact .nil
  | cons x xs ih =>
    cases ps with
    | nil => simp at len
    | cons a ps =>
      subst p
      have first := each 0 (by simp)
      exact .cons first.1 (ih (Nat.succ.inj len) first.2.symm
        (fun i hi => each (i+1) (Nat.succ_lt_succ hi)))

theorem fromCall {zs : List (Contents b.parts)} (ends : c.Ends s zs.length)
    (given : ∀ i (hi : i < zs.length), BlockGiven (c.node b i) E s zs[i])
    (rd : b.use = .read ∨ b.use = .update) :
    ListAt (memory s) (layout c b) (c.start.address s) (addresses c s zs.length) zs := by
  refine Piece.of_get (by simp [addresses]) (cursor_eq ends (Nat.zero_le _)) ?_
  intro i hi
  rw [cursor_eq ends (Nat.le_of_lt hi), cursor_eq ends (i := i+1) hi]
  have live := ends.1 i hi
  have g := given i hi
  constructor
  · refine ⟨live, ?_, ?_, ?_, ?_, (g.read rd).2.2⟩
    all_goals rw [base_eq live]
    · exact g.some
    · exact g.low
    · exact g.aligned
    · exact g.holds rd
  · simp only [Chain.place, Place.address, ite_eq_right live]
    rfl

/-- A field selector for any part and any index in that part. -/
inductive Field : (ps : List Part) → Contents ps → (o w : Nat) → BitVec (w*8) → Prop where
  | here {f : Part} {fs : List Part} {z : Contents (f :: fs)} {j : Nat} (hj : j < f.count) :
      Field (f :: fs) z (f.offset + f.size*j) f.size z.1[j]
  | there {f : Part} {fs : List Part} {z : Contents (f :: fs)} {o w : Nat} {d : BitVec (w*8)} :
      Field fs z.2 o w d → Field (f :: fs) z o w d

variable {o w al : Nat} {d : BitVec (w*8)}

theorem Field.view {fs : List Part} {z : Contents fs} (f : Field fs z o w d)
    (h : Holds V p fs z) : wordView V (p + BitVec.ofNat 64 o) w d := by
  induction f with
  | here hj => exact h.1 _ hj
  | there _ ih => exact ih h.2

theorem Piece.read (h : Piece V n q p ps xs) (hi : i < xs.length)
    (field : Field n.b.parts xs[i] o w d) {g : Block} {z : Contents g.parts}
    (given : BlockGiven g E s z) (rd : g.use = .read ∨ g.use = .update)
    (base : n.base (cursor ps q i) = g.base s)
    {all : List Area} {wr : Bool} (mem : (⟨wr,g.base s,g.size⟩ : Area) ∈ all)
    (fit : o+w ≤ g.size) (unit : g.align % al = 0) (lane : o % al = 0) :
    SpanAt (InAreas all) (g.base s + BitVec.ofNat 64 o) w al ∧
    ReadOK s V (g.base s + BitVec.ofNat 64 o) w d := by
  have v := field.view (h.get hi).1.holds
  rw [base] at v
  exact ⟨given.span mem fit unit lane, given.loadNow rd fit v⟩

theorem number_same (same : SameOn V U a w) : number U a w = number V a w := by
  unfold number
  suffices ∀ (f g : Nat → BitVec 8) (k : Nat), (∀ i < k, f i = g i) → pack f k = pack g k by
    apply this
    intro i hi
    rw [same i hi]
  intro f g k eq
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hi : j / 8 < k := by omega
  have e := (pack_byte f hi).trans ((eq _ hi).trans (pack_byte g hi).symm)
  have bit := congrArg (fun z : BitVec 8 => z.getLsbD (j % 8)) e
  have low : j % 8 < 8 := Nat.mod_lt j (by decide)
  have back : 8 * (j / 8) + j % 8 = j := Nat.div_add_mod j 8
  simpa only [BitVec.getLsbD_extractLsb', low, back, decide_true, Bool.true_and] using bit

structure Fits (n : Node) : Prop where
  inside : Inside n.b.size n.b.parts
  link : n.back + n.link + 8 ≤ n.b.size

theorem Cell.carry (h : Cell V n a x) (ok : Fits n) (same : SameOn V U (n.base a) n.b.size) :
    Cell U n a x ∧ n.next U a = n.next V a := by
  refine ⟨{h with holds := Holds.carry same _ _ ok.inside h.holds}, ?_⟩
  unfold Node.next
  rw [Node.slot_eq]
  exact number_same (same.slice _ _ ok.link)

theorem Piece.away (h : Piece V n q p ps xs) (ok : Fits n) (eff : Effect V U a w)
    (sep : ∀ t ∈ ps, Apart a w (n.base t) n.b.size) : Piece U n q p ps xs := by
  induction h with
  | nil => exact .nil
  | cons c _ ih =>
    obtain ⟨new,e⟩ := c.carry ok (eff.keep (sep _ (.head _)))
    rw [← e] at ih
    exact .cons new (ih fun t ht => sep t (.tail _ ht))

theorem Cell.store (h : Cell V n a x) (inside : Inside n.b.size n.b.parts)
    (fit : o+w ≤ n.b.size) (up : Updated o w d n.b.parts x y) (valid : Valid n.b.parts y)
    (eff : Effect V U (n.base a + BitVec.ofNat 64 o) w)
    (new : wordView U (n.base a + BitVec.ofNat 64 o) w d) : Cell U n a y := by
  have low := h.low
  exact ⟨h.live,h.some,h.low,h.aligned,Holds.store eff new fit (by omega) _ _ _ inside h.holds up,valid⟩

/-- Only the other nodes must be disjoint from the store. -/
def Clear (n : Node) (ps : List Ptr) (q : Ptr) (i o w : Nat) :=
  ∀ j < ps.length, i ≠ j → Apart (n.base (cursor ps q i) + BitVec.ofNat 64 o) w
    (n.base (cursor ps q j)) n.b.size

theorem Piece.store (h : Piece V n q p ps xs) (hi : i < xs.length) (ok : Fits n)
    (fit : o+w ≤ n.b.size) (miss : n.back+n.link+8 ≤ o ∨ o+w ≤ n.back+n.link)
    (sep : Clear n ps q i o w)
    (up : Updated o w d n.b.parts xs[i] y) (valid : Valid n.b.parts y)
    (eff : Effect V U (n.base (cursor ps q i) + BitVec.ofNat 64 o) w)
    (new : wordView U (n.base (cursor ps q i) + BitVec.ofNat 64 o) w d) :
    Piece U n q p ps (xs.set i y) := by
  refine Piece.of_get (by rw [List.length_set,h.length]) h.head ?_
  intro j hj
  have hj' : j < xs.length := by simpa using hj
  obtain ⟨old,e⟩ := h.get hj'
  by_cases eq : i = j
  · subst j
    rw [List.getElem_set_self]
    refine ⟨old.store ok.inside fit up valid eff new, Eq.trans ?_ e⟩
    have low := old.low
    unfold Node.next
    rw [Node.slot_eq]
    exact number_same (eff.keep (apart_within _ fit ok.link (by omega) miss))
  · rw [List.getElem_set_ne eq]
    obtain ⟨c,v⟩ := old.carry ok (eff.keep (sep j (by rw [h.length]; exact hj') eq))
    exact ⟨c,v.trans e⟩

theorem Piece.patchField (h : Piece V n q p ps xs) (hi : i < xs.length) (ok : Fits n)
    (fit : o+w ≤ n.b.size) (miss : n.back+n.link+8 ≤ o ∨ o+w ≤ n.back+n.link)
    (sep : Clear n ps q i o w) (up : Updated o w d n.b.parts xs[i] y) (valid : Valid n.b.parts y) :
    let dst := n.base (cursor ps q i) + BitVec.ofNat 64 o
    let M := patch V dst w (fun j => d.extractLsb' (8*j) 8)
    Piece M n q p ps (xs.set i y) ∧ Effect V M dst w := by
  have low := (h.get hi).1.low
  exact ⟨h.store hi ok fit miss sep up valid (Effect.ofWord _ _ _ d)
    (wordView.ofPatch _ _ _ _ (by omega)),Effect.ofWord _ _ _ d⟩

theorem atNode (ends : c.Ends s k) (hi : i < k) :
    (layout c b).base (cursor (addresses c s k) 0 i) = (c.node b i).base s := by
  rw [cursor_eq ends (Nat.le_of_lt hi), base_eq (ends.1 i hi)]

theorem toWritten {zs : List (Contents b.parts)} (ends : c.Ends s k)
    (h : ListAt V (layout c b) p (addresses c s k) zs)
    (pads : ∀ i < k, PaddingKept s (c.node b i) V) :
    zs.length = k ∧ ∀ i (hi : i < zs.length), WrittenBlock s (c.node b i) V zs[i] := by
  have len : zs.length = k := by simpa [addresses] using h.length.symm
  refine ⟨len,fun i hi => ?_⟩
  have lt : i < k := by omega
  have cell := (h.get hi).1
  have v := cell.holds
  rw [atNode ends lt] at v
  exact ⟨v,cell.valid,pads i lt⟩

theorem clearCall {zs : List (Contents b.parts)} {more : List Area}
    (ends : c.Ends s zs.length) (given : ∀ i (hi : i < zs.length), BlockGiven (c.node b i) E s zs[i])
    (sep : ApartAll [] (more ++ footprint c b s zs.length)) (wr : b.use.writes = true)
    (hi : i < zs.length) (fit : o+w ≤ b.size) :
    Clear (layout c b) (addresses c s zs.length) 0 i o w := by
  intro j hj ne
  simp only [addresses,List.length_map,List.length_range] at hj
  rw [atNode ends hi,atNode ends hj]
  have item (t : Nat) (ht : t < zs.length) :
      (more ++ footprint c b s zs.length)[more.length+t]'(by simp [footprint,ht]) =
      ⟨b.use.writes,(c.node b t).base s,b.size⟩ := by
    rw [List.getElem_append_right (by omega)]
    simp [footprint]
  have res := sep.store (i := more.length + i) (j := more.length + j)
    (by simp [footprint,hi]) (by simp [footprint,hj]) (by omega) (by rw [item i hi]; exact wr)
    (by simp) (by rw [item i hi]; exact (given i hi).low)
    (by rw [item j hj]; exact (given j hj).low) (off := o) (n := w) (by rw [item i hi]; exact fit)
  rw [item i hi,item j hj] at res
  exact res

/-- The list and the bytes that need an entry reference. This invariant can
be used again after each store. The list contents may change each time. -/
structure UpdateAt (s : State) (c : Chain) (b : Block) (more : List Area) (k : Nat)
    (V : Bytes) (zs : List (Contents b.parts)) : Prop where
  list : ListAt V (layout c b) (c.start.address s) (addresses c s k) zs
  pads : ∀ j < k, PaddingKept s (c.node b j) V
  outside : OthersUnchanged s (more ++ footprint c b s k) V

theorem UpdateAt.start {zs : List (Contents b.parts)} (more : List Area)
    (ends : c.Ends s zs.length) (given : ∀ i (hi : i < zs.length), BlockGiven (c.node b i) E s zs[i])
    (wr : b.use = .update) : UpdateAt s c b more zs.length (memory s) zs :=
  ⟨fromCall ends given (.inr wr),fun _ _ => PaddingKept.start s _,OthersUnchanged.start s _⟩

theorem UpdateAt.written {zs : List (Contents b.parts)} {more : List Area}
    (h : UpdateAt s c b more k V zs) (ends : c.Ends s k) :
    zs.length = k ∧ ∀ i (hi : i < zs.length), WrittenBlock s (c.node b i) V zs[i] :=
  toWritten ends h.list h.pads

theorem UpdateAt.store {zs current : List (Contents b.parts)} {z : Contents b.parts} {more : List Area}
    (h : UpdateAt s c b more zs.length V current)
    (ends : c.Ends s zs.length) (given : ∀ i (hi : i < zs.length), BlockGiven (c.node b i) E s zs[i])
    (sep : ApartAll [] (more ++ footprint c b s zs.length)) (wr : b.use = .update)
    (hi : i < current.length) (ok : Fits (layout c b)) (fit : o+w ≤ b.size)
    (miss : c.back+c.link+8 ≤ o ∨ o+w ≤ c.back+c.link)
    (cover : b.loose = false → coveredBy b.parts o w = true)
    (up : Updated o w d b.parts current[i] z) (valid : Valid b.parts z)
    (eff : Effect V U ((c.node b i).base s + BitVec.ofNat 64 o) w)
    (new : wordView U ((c.node b i).base s + BitVec.ofNat 64 o) w d) :
    UpdateAt s c b more zs.length U (current.set i z) := by
  have lt : i < zs.length := (h.written ends).1 ▸ hi
  have written : b.use.writes = true := by rw [wr]; rfl
  have clear := clearCall ends given sep written lt fit
  have now := h.list.store hi ok fit miss clear up valid
    (U := U) (by rw [atNode ends lt]; exact eff) (by rw [atNode ends lt]; exact new)
  refine ⟨now,?_,h.outside.store
    (List.mem_append_right more (member (c := c) (b := b) (s := s) lt)) written fit eff⟩
  intro j hj
  by_cases eq : i = j
  · subst j
    have low := (given i lt).low
    exact (h.pads i lt).store eff fit (Nat.le_of_add_left_le low) cover
  · have apart := clear j (by simp [addresses,hj]) eq
    rw [atNode ends lt,atNode ends hj] at apart
    exact (h.pads j hj).away eff apart

/-- A store into one node of the entry list. Includes every strict padding byte. -/
theorem writeCall {zs : List (Contents b.parts)} {z : Contents b.parts} {more : List Area}
    (ends : c.Ends s zs.length) (given : ∀ i (hi : i < zs.length), BlockGiven (c.node b i) E s zs[i])
    (sep : ApartAll [] (more ++ footprint c b s zs.length)) (wr : b.use = .update)
    (hi : i < zs.length) (ok : Fits (layout c b)) (fit : o+w ≤ b.size)
    (miss : c.back+c.link+8 ≤ o ∨ o+w ≤ c.back+c.link)
    (cover : b.loose = false → coveredBy b.parts o w = true)
    (up : Updated o w d b.parts zs[i] z) (valid : Valid b.parts z)
    (eff : Effect (memory s) U ((c.node b i).base s + BitVec.ofNat 64 o) w)
    (new : wordView U ((c.node b i).base s + BitVec.ofNat 64 o) w d) :
    ListAt U (layout c b) (c.start.address s) (addresses c s zs.length) (zs.set i z) ∧
    OthersUnchanged s (more ++ footprint c b s zs.length) U ∧
    (zs.set i z).length = zs.length ∧
    ∀ j (hj : j < (zs.set i z).length), WrittenBlock s (c.node b j) U (zs.set i z)[j] := by
  have now := (UpdateAt.start more ends given wr).store ends given sep wr hi ok fit miss cover up valid eff new
  exact ⟨now.list,now.outside,now.written ends⟩

theorem structAway {z : Contents b.parts} (h : WrittenBlock s b V z)
    (inside : Inside b.size b.parts) (eff : Effect V U a w)
    (sep : Apart a w (b.base s) b.size) : WrittenBlock s b U z :=
  ⟨Holds.carry (eff.keep sep) _ _ inside h.1,h.2.1,
    fun t j hj pad => (eff.keep sep j hj).trans (h.2.2 t j hj pad)⟩

theorem arrayAway {zs : List (BitVec (k*8))} (h : StoreLoop.Words V p k zs)
    (eff : Effect V U a w) (sep : Apart a w p (k*zs.length)) : StoreLoop.Words U p k zs :=
  Joint.wordsCarry h (eff.keep sep)

theorem follow {z : Contents b.parts} {v : Ptr} (hi : i < k)
    (g : BlockGiven (c.node b i) E s z) (live : (c.place i).address s ≠ 0)
    (rd : b.use = .read ∨ b.use = .update) (fit : c.back+c.link+8 ≤ b.size)
    (aln : b.align % 8 = 0) (lane : (c.back+c.link) % 8 = 0)
    (field : wordView (memory s) ((c.node b i).base s + BitVec.ofNat 64 (c.back+c.link)) 8 v) :
    let slot := (c.place i).address s + BitVec.ofNat 64 c.link
    SpanAt (InAreas (footprint c b s k)) slot 8 8 ∧
    ReadOK s (memory s) slot 8 ((c.place (i+1)).address s) := by
  have eq : (c.place i).address s + BitVec.ofNat 64 c.link =
      (c.node b i).base s + BitVec.ofNat 64 (c.back+c.link) := by
    rw [← base_eq live]
    exact (layout c b).slot_eq _
  simp only [Chain.place,Place.address,ite_eq_right live,eq,number_of_view field]
  exact ⟨g.span (member hi) fit aln lane,g.loadNow rd fit field⟩

/-- No projection through the fields is needed to load the link at entry. -/
theorem followAt {z : Contents b.parts} (hi : i < k)
    (g : BlockGiven (c.node b i) E s z) (live : (c.place i).address s ≠ 0)
    (rd : b.use = .read ∨ b.use = .update) (fit : c.back+c.link+8 ≤ b.size)
    (aln : b.align % 8 = 0) (lane : (c.back+c.link) % 8 = 0) :
    let slot := (c.place i).address s + BitVec.ofNat 64 c.link
    SpanAt (InAreas (footprint c b s k)) slot 8 8 ∧
    ReadOK s (memory s) slot 8 ((c.place (i+1)).address s) := by
  let a := (c.node b i).base s + BitVec.ofNat 64 (c.back+c.link)
  let bytes := fun j => (memory s (a + BitVec.ofNat 64 j)).getD 0
  have view : View (memory s) a 8 bytes := by
    intro j hj
    have present : (memory s (a + BitVec.ofNat 64 j)).isSome :=
      ((g.read rd).1.sub _ _ fit).present j hj
    unfold bytes
    cases e : memory s (a + BitVec.ofNat 64 j) with
    | none => rw [e] at present; contradiction
    | some v => rfl
  exact follow hi g live rd fit aln lane view.packWord

-- Enter once and visit m more nodes. The exit path may have a different cost.
theorem advance {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop}
    {pc mid : BitVec 64} {pre : State → Prop} {entry stride : Nat}
    (inv : Nat → State → Prop) (m : Nat)
    (enter : RecordedContractN plan E scope entry pc mid pre (inv 0))
    (back : ∀ i < m, RecordedContractN plan E scope stride mid mid (inv i) (inv (i+1))) :
    RecordedContractN plan E scope (entry + m * stride) pc mid pre (inv m) := by
  induction m with
  | zero => simpa using enter
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (ih fun i h => back i (by omega)).seq (back m (by omega))

theorem finishSnap {s u : State} {t : StateSnap} (h : atSnap s t u)
    (sp : t.sp = s.regs.SP_EL0) : atState s t.g s.regs.SP_EL0 none t.V u := by
  rw [← sp]
  exact ⟨h.1,h.2.1,h.2.2.1,trivial,h.2.2.2.2⟩


/-! Link edits. `pre` ends just before the node to edit.
The stored pointer is relative to no base. Only its slot has an offset. -/
def Node.point (n : Node) (V : Bytes) (a q : Ptr) : Bytes :=
  patch V (n.slot a) 8 (fun j => q.extractLsb' (8*j) 8)

def Relink (n : Node) (x : n.Val) (q : Ptr) (y : n.Val) :=
  Updated (n.back+n.link) 8 q n.b.parts x y ∧ Valid n.b.parts y

def OffLink (n : Node) (a : Ptr) (ps : List Ptr) :=
  ∀ b ∈ ps, Apart (n.slot a) 8 (n.base b) n.b.size

theorem pointEffect (n : Node) (V : Bytes) (a q : Ptr) :
    Effect V (n.point V a q) (n.slot a) 8 := Effect.ofWord V _ 8 q

theorem pointNext (n : Node) (V : Bytes) (a q : Ptr) :
    n.next (n.point V a q) a = q :=
  number_of_view (wordView.ofPatch V (n.slot a) 8 q (by decide))

theorem Cell.point (h : Cell V n a x) (ok : Fits n) (up : Relink n x q y) :
    Cell (n.point V a q) n a y := by
  apply h.store ok.inside ok.link up.1 up.2
  · rw [← Node.slot_eq]
    exact pointEffect n V a q
  · rw [← Node.slot_eq]
    exact wordView.ofPatch V _ 8 q (by decide)

theorem Piece.pointAway (h : Piece V n r p ps xs) (ok : Fits n) (sep : OffLink n a ps) (v : Ptr) :
    Piece (n.point V a v) n r p ps xs := h.away ok (pointEffect n V a v) sep

/-- Initialize a new head's link. -/
theorem prepend (ok : Fits n) (new : Cell V n a x) (tail : ListAt V n q qs ys)
    (up : Relink n x q y) (sep : OffLink n a qs) :
    ListAt (n.point V a q) n a (a :: qs) (y :: ys) := by
  apply Piece.cons (new.point ok up)
  rw [pointNext]
  exact tail.pointAway ok sep q

/-- Remove the successor of `a`. The removed node still points to the old tail. -/
theorem bypass {b : Ptr} {z : n.Val}
    (ok : Fits n) (pre : Piece V n a p ps xs)
    (rest : ListAt V n a (a :: b :: qs) (x :: z :: ys))
    (up : Relink n x (n.next V b) y) (sep : OffLink n a (ps ++ b :: qs)) :
    let U := n.point V a (n.next V b)
    ListAt U n p (ps ++ a :: qs) (xs ++ y :: ys) ∧
    ListAt U n b (b :: qs) (z :: ys) := by
  obtain ⟨_,ca,afterA⟩ := rest.uncons
  obtain ⟨ab,_,afterB⟩ := afterA.uncons
  have head := pre.pointAway ok (a := a) (fun t m => sep t (List.mem_append_left _ m)) (n.next V b)
  rw [ab] at afterA
  have detached := afterA.pointAway ok (a := a) (fun t m => sep t (List.mem_append_right _ m)) (n.next V b)
  refine ⟨head.append (.cons (ca.point ok up) ?_),detached⟩
  rw [pointNext]
  exact afterB.pointAway ok (fun t m => sep t (List.mem_append_right _ (.tail _ m))) _

/-- Two stores. First point `b` to the tail. Then point `a` to `b`. -/
theorem insertAfter {b : Ptr} {z z' : n.Val}
    (ok : Fits n) (pre : Piece V n a p ps xs) (rest : ListAt V n a (a :: qs) (x :: ys))
    (new : Cell V n b z) (init : Relink n z (n.next V a) z') (up : Relink n x b y)
    (sepB : OffLink n b (ps ++ a :: qs)) (sepA : OffLink n a (ps ++ b :: qs)) :
    let U := n.point V b (n.next V a)
    ListAt (n.point U a b) n p (ps ++ a :: b :: qs) (xs ++ y :: z' :: ys) := by
  obtain ⟨_,ca,tail⟩ := rest.uncons
  have first := prepend ok new tail init (fun t m => sepB t (List.mem_append_right _ (.tail _ m)))
  have ca' := (ca.carry ok ((pointEffect n V b (n.next V a)).keep
    (sepB a (List.mem_append_right _ (.head _))))).1
  have before := pre.pointAway ok (a := b) (fun t m => sepB t (List.mem_append_left _ m)) (n.next V a)
  exact (before.pointAway ok (a := a) (fun t m => sepA t (List.mem_append_left _ m)) b).append
    (prepend ok ca' first up (fun t m => sepA t (List.mem_append_right _ m)))

/-- One reversal round. Save the current successor before storing the previous head. -/
theorem reverseRound (ok : Fits n) (done : ListAt V n p ps xs)
    (todo : ListAt V n a (a :: qs) (x :: ys)) (up : Relink n x p y)
    (sep : OffLink n a (ps ++ qs)) :
    let U := n.point V a p
    ListAt U n a (a :: ps) (y :: xs) ∧ ListAt U n (n.next V a) qs ys := by
  obtain ⟨_,c,tail⟩ := todo.uncons
  exact ⟨prepend ok c done up (fun t m => sep t (List.mem_append_left _ m)),
    tail.pointAway ok (fun t m => sep t (List.mem_append_right _ m)) p⟩

end CertiFFI.Card.Entry.CallSafety.Claim.Memory.Linked
end

