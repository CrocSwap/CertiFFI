/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.MemoryCall
public import CertiFFI.Card.Entry.CallSafety.JointData

/-! A call whose callee gets arrays, too, each of them a whole array of the caller. As `Now.call` in MemoryCall.lean, which is for structs only. The
array may stand in a register or behind a field of a struct that the callee gets. Not covered: a part of an array, another element size, an array that
the caller only fills. These are rules for proofs of `Works`; the claim is `Works`. -/
@[expose] public noncomputable section
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt (SpanAt)
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Release.Export.KitMem (Untagged)
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open PathCall
variable {E E' : Env} {s v : State} {V U : Bytes} {T : List Area} {N : Nat} {os : List Obj}

/-! ## 1. What the callee gets -/
/-- The callee's array `c` with the elements `ys` is the caller's object `o`. -/
structure HandRows (E' : Env) (v : State) (c : ArrayArg) (ys : List (BitVec (c.size * 8))) (o : Obj) : Prop where
  given : ArrayGiven c E' v ys
  within : Within ⟨c.use.writes, c.place.address v, c.size * ys.length⟩ o.area

/-- What the callee's header says about the number of elements, for the lengths that a call can have here. -/
def CountIs (len : Length) (v : State) (n : Nat) : Prop :=
  match len with
  | .fixed k => n = k
  | .reg r => (arg 64 v r).toNat = n
  | .stored p o z => (if p.address v = 0 then 0 else (number (memory v) (p.address v + BitVec.ofNat 64 o) z).toNat) = n
  | _ => False

/-- The length stands in a field of a struct that the callee gets. -/
theorem count_stored {b : Block} {y : Contents b.parts} (given : BlockGiven b E' v y) {o z n : Nat} {d : BitVec (z * 8)}
    (field : Versions.wordView (memory v) (b.base v + BitVec.ofNat 64 o) z d) (len : d.toNat = n) : CountIs (.stored b.place o z) v n := by
  have there : b.place.address v ≠ 0 := given.some
  show (if b.place.address v = 0 then 0 else (number (memory v) (b.place.address v + BitVec.ofNat 64 o) z).toNat) = n
  rw [ite_eq_right there]
  exact (congrArg BitVec.toNat (number_of_view field)).trans len

variable {target pc : BitVec 64} {out w : StateSnap} {fs : List Code} {next : BitVec 64} {a : ArrayArg} {place : Place} {len : Length} {use : Use}
  {zs ys : List (BitVec (a.size * 8))}

/-- The caller's array `a`, handed on whole. `start`: the callee finds it at the same address. -/
theorem HandRows.whole (enter : Entry E target pc s out v) (g : ArrayGiven a E s zs) (row : ArrayHolds s a out.V zs.length ys)
    (mine : a.use = .read ∨ a.use = .update) (may : use ≠ .read → a.use ≠ .read) (start : place.address v = a.place.address s)
    (count : CountIs len v ys.length) : HandRows (only E fs next) v ⟨a.size, place, len, use⟩ ys (arrayObj s a zs.length ys) := by
  have low := g.low
  obtain ⟨grant, _⟩ := g.read mine
  obtain ⟨same, words⟩ := row
  constructor
  · refine ⟨?_, ?_, ?_, fun _ => ⟨?_, ?_⟩, fun writes => ?_⟩
    · cases len <;> first | exact count | exact count.elim
    · show (place.address v).toNat + a.size * ys.length ≤ _
      rw [start, same]; exact low
    · show (place.address v).toNat % a.size = 0
      rw [start]; exact g.aligned
    · show Access.ReadGrant v (place.address v) (a.size * ys.length)
      rw [start, same]
      refine grantAt enter grant.toNormal fun j hj => ?_
      have pos : 0 < a.size := Nat.pos_of_ne_zero fun z => by
        have none : a.size * zs.length = 0 := Nat.mul_eq_zero.mpr (Or.inl z)
        omega
      have index : j / a.size < ys.length := by rw [same]; exact Nat.div_lt_of_lt_mul hj
      have byte := words.get index (j % a.size) (Nat.mod_lt _ pos)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at byte
      rw [byte]; rfl
    · show StoreLoop.Words (memory v) (place.address v) a.size ys
      rw [start]
      refine Joint.wordsCarry words fun j hj => enter.memoryAt (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_)
      rw [same] at hj
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · show Access.WriteGrant _ v (place.address v) (a.size * ys.length)
      rw [start, same]
      exact writeGrantAt enter (g.write (may writes))
  · show Within ⟨use.writes, place.address v, a.size * ys.length⟩ ⟨a.use.writes, a.place.address s, a.size * zs.length⟩
    rw [start, same]
    refine ⟨fun wr => ?_, fun _ near => near⟩
    have wr : use.writes = true := wr
    have writes := may (by rintro rfl; exact absurd wr (by decide))
    show a.use.writes = true
    rcases mine with e | e
    · exact absurd e writes
    · rw [e]; rfl

/-- The array after a call that wrote it: it holds what the callee's model gives. `after` is the callee's part of `ArraysAfter`. -/
theorem written_rows (g : ArrayGiven a E s zs) (row : ArrayHolds s a out.V zs.length ys) (start : place.address v = a.place.address s)
    {new : List (BitVec (a.size * 8))} (eq : ∀ q, Untagged q → w.V q = V q)
    (after : new.length = ys.length ∧ StoreLoop.Words V (place.address v) a.size new) : (arrayObj s a zs.length new).holds w.V := by
  obtain ⟨len, words⟩ := after
  have low := g.low
  have same := row.length
  rw [start] at words
  refine ⟨len.trans same, Joint.wordsCarry words fun j hj => eq _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_)⟩
  rw [len, same] at hj
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The caller's `outArray` `a` (tracked by `fillArrayObj`), handed on whole to a callee `outArray`. Uses write permission only. -/
theorem HandRows.fill (enter : Entry E target pc s out v) (g : ArrayGiven a E s zs) {ws : List (Nat × BitVec (a.size * 8))}
    (w : a.use.writes = true) (start : place.address v = a.place.address s)
    (count : CountIs len v zs.length) :
    HandRows (only E fs next) v ⟨a.size, place, len, .fill⟩ zs (fillArrayObj s a zs.length ws) := by
  have aw : a.use ≠ .read := fun h => by rw [h] at w; exact absurd w (by decide)
  constructor
  · refine ⟨?_, ?_, ?_, (fun h => by rcases h with h | h <;> cases h), fun _ => ?_⟩
    · cases len <;> first | exact count | exact count.elim
    · show (place.address v).toNat + a.size * zs.length ≤ 2^55
      rw [start]; exact g.low
    · show (place.address v).toNat % a.size = 0
      rw [start]; exact g.aligned
    · show Access.WriteGrant (only E fs next) v (place.address v) (a.size * zs.length)
      rw [start]; exact writeGrantAt enter (g.write aw)
  · show Within ⟨Use.fill.writes, place.address v, a.size * zs.length⟩ ⟨a.use.writes, a.place.address s, a.size * zs.length⟩
    rw [start]
    exact ⟨fun _ => w, fun _ near => near⟩

/-- The caller's `outArray` `a` (tracked by `prefixObj`), handed on whole to a callee `outArray`. Uses write permission only. -/
theorem HandRows.prefixFill (enter : Entry E target pc s out v) (g : ArrayGiven a E s zs) {ys : List (BitVec (a.size * 8))}
    (w : a.use.writes = true) (start : place.address v = a.place.address s)
    (count : CountIs len v zs.length) :
    HandRows (only E fs next) v ⟨a.size, place, len, .fill⟩ zs (prefixObj s a zs.length ys) := by
  have aw : a.use ≠ .read := fun h => by rw [h] at w; exact absurd w (by decide)
  constructor
  · refine ⟨?_, ?_, ?_, (fun h => by rcases h with h | h <;> cases h), fun _ => ?_⟩
    · cases len <;> first | exact count | exact count.elim
    · show (place.address v).toNat + a.size * zs.length ≤ 2^55
      rw [start]; exact g.low
    · show (place.address v).toNat % a.size = 0
      rw [start]; exact g.aligned
    · show Access.WriteGrant (only E fs next) v (place.address v) (a.size * zs.length)
      rw [start]; exact writeGrantAt enter (g.write aw)
  · show Within ⟨Use.fill.writes, place.address v, a.size * zs.length⟩ ⟨a.use.writes, a.place.address s, a.size * zs.length⟩
    rw [start]
    exact ⟨fun _ => w, fun _ near => near⟩

/-- After a call wrote the caller's `outArray` `a`: the callee's result gives `StoreLoop.Words` at `a`. -/
theorem written_fill_array (g : ArrayGiven a E s zs) (start : place.address v = a.place.address s)
    {new : List (BitVec (a.size * 8))} (eq : ∀ q, Untagged q → w.V q = V q)
    (after : new.length = zs.length ∧ StoreLoop.Words V (place.address v) a.size new) :
    new.length = zs.length ∧ StoreLoop.Words w.V (a.place.address s) a.size new := by
  obtain ⟨len, words⟩ := after
  have low := g.low
  rw [start] at words
  refine ⟨len, Joint.wordsCarry words fun j hj => eq _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_)⟩
  rw [len] at hj
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Every array of the callee is an object of the caller: array number j is object number `ks[j]`. -/
def PassedRows (E' : Env) (v : State) (os : List Obj) : (rs : List ArrayArg) → Rows rs → List Nat → Prop
  | [], _, ks => ks = []
  | a :: rs, y, k :: ks => (∃ o, os[k]? = some o ∧ HandRows E' v a y.1 o) ∧ PassedRows E' v os rs y.2 ks
  | _ :: _, _, [] => False

theorem PassedRows.all : {rs : List ArrayArg} → {y : Rows rs} → {ks : List Nat} → PassedRows E' v os rs y ks → Supply E' v rs y
  | [], _, _, _ => trivial
  | _ :: _, _, _ :: _, h => ⟨h.1.choose_spec.2.given, h.2.all⟩
  | _ :: _, _, [], h => h.elim
theorem PassedRows.length : {rs : List ArrayArg} → {y : Rows rs} → {ks : List Nat} → PassedRows E' v os rs y ks → (arrayAreas v rs y).length = ks.length
  | [], _, _, h => by cases h; rfl
  | _ :: _, _, _ :: _, h => congrArg (· + 1) h.2.length
  | _ :: _, _, [], h => h.elim
theorem PassedRows.owned : {rs : List ArrayArg} → {y : Rows rs} → {ks : List Nat} → PassedRows E' v os rs y ks →
    ∀ j (hj : j < (arrayAreas v rs y).length), ∃ ho : ks.getD j 0 < (os.map Obj.area).length, Within (arrayAreas v rs y)[j] (os.map Obj.area)[ks.getD j 0]
  | [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, _, k :: _, h, 0, _ => by
    obtain ⟨⟨o, there, hand⟩, _⟩ := h
    obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp there
    refine ⟨by simpa using hi, ?_⟩
    have same : (os.map Obj.area)[k]'(by simpa using hi) = o.area := by simp [e]
    have w := hand.within
    rw [← same] at w
    exact w
  | _ :: _, _, _ :: _, h, j + 1, hj => h.2.owned j (Nat.lt_of_succ_lt_succ hj)
  | _ :: _, _, [], h, _, _ => h.elim
theorem rows_written : {rs : List ArrayArg} → {y : Rows rs} → {ks : List Nat} → {j : Nat} → (hj : j < (arrayAreas v rs y).length) → j < ks.length →
    ∃ a : ArrayArg, (a, ks.getD j 0) ∈ rs.zip ks ∧ (arrayAreas v rs y)[j].written = a.use.writes
  | [], _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | _ :: _, _, [], _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: _, _, _ :: _, 0, _, _ => ⟨a, List.mem_cons_self, rfl⟩
  | _ :: _, _, _ :: _, _ + 1, hj, h =>
    let ⟨a, mem, e⟩ := rows_written (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ h)
    ⟨a, List.mem_cons_of_mem _ mem, e⟩

/-! ## 2. The call -/
variable {plan : AccessPlan} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i k K most kept : Nat} {f : Code} {reaches : List Code} {u : State}
  {fr : Slots} {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {free18 : Bool} {answer : Answer} {results : List RegBits}
  {allowed : State → Ins blocks → Rows arrays → Prop} {stack : State → Ins blocks → Rows arrays → Nat}
  {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}

/-- As `Returned`, for a callee that got the arrays `arrays` as the objects `ks`, too. -/
structure ReturnedRows (plan : AccessPlan) (E : Env) (s : State) (T : List Area) (N : Nat) (fr : Slots) (os : List Obj) (ms ks : List Nat) (blocks : List Block)
    (arrays : List ArrayArg) (d : State) (w : StateSnap) : Prop where
  reach : ∃ k, Run E k s d
  slots : Saves s N fr w.V
  same : ∀ m o, os[m]? = some o → ((blocks.zip ms).all fun p => p.2 != m || !p.1.use.writes) = true →
    ((arrays.zip ks).all fun p => p.2 != m || !p.1.use.writes) = true → o.holds w.V
  whole : ∀ os' : List Obj, os'.map Obj.area = os.map Obj.area → (∀ o ∈ os', o.holds w.V) → Now s T (stackObj s N :: os') w.V

theorem Now.callRows (now : Now s T (stackObj s N :: os) out.V) (room : StackGiven N E s) (slots : Saves s N fr out.V)
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cert : Works f reaches blocks arrays inputs [] free18 kept answer results allowed stack none value) (saves : kept ≤ 30)
    (cursor : At E (Layout.pc base t i) u) (path : ∃ k, Run E k s u) (snap : atSnap s out u)
    (sp : out.sp = below s N + BitVec.ofNat 64 K) (high : (fr.all fun q => decide (K ≤ q.1)) = true)
    (sizes : most ≤ K ∧ K ≤ N ∧ K % 16 = 0 ∧ N % 16 = 0) (xs : Ins blocks) (ys : Rows arrays)
    (numbers : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v xs ys ∧ stack v xs ys ≤ most ∧ stack v xs ys % 16 = 0)
    (ms ks : List Nat) (once : (ms ++ ks).Nodup)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      Passed (only E (f :: reaches) (Layout.pc base t i + 4#64)) v os blocks xs ms ∧
      PassedRows (only E (f :: reaches) (Layout.pc base t i + 4#64)) v os arrays ys ks) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E n u d ∧ Recorded plan E (InAreas T) n u d ∧ At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧
      Left blocks arrays answer results free18 kept (stack v xs ys) (Layout.pc base t i + 4#64) v out w xs ys (value v xs ys) ∧
      ReturnedRows plan E s T N fr os ms ks blocks arrays d w := by
  obtain ⟨k, path⟩ := path
  have areas_ := now.areas
  subst areas_
  have h1 := room.room
  have h2 := room.low
  have spF : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 (N - K) := by
    rw [sp, below]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have count (v) (enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v) :
      (calleeData blocks arrays v xs ys).length = (ms ++ ks).length := by
    rw [List.length_append, List.length_append, ← (given v enter).1.length, ← (given v enter).2.length]
  -- The owner of an area: that of a struct, or behind them that of an array.
  have owner (v) (enter : Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v) (j : Nat) (hj : j < (calleeData blocks arrays v xs ys).length) :
      ∃ ho : (ms ++ ks).getD j 0 < (os.map Obj.area).length, Within (calleeData blocks arrays v xs ys)[j] (os.map Obj.area)[(ms ++ ks).getD j 0] := by
    have lenB := (given v enter).1.length
    by_cases first : j < (Memory.areas v blocks xs).length
    · have e : (ms ++ ks).getD j 0 = ms.getD j 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (lenB ▸ first)]
      have a : (calleeData blocks arrays v xs ys)[j] = (Memory.areas v blocks xs)[j] := List.getElem_append_left first
      simp only [e, a]
      exact (given v enter).1.owned j first
    · have ge : (Memory.areas v blocks xs).length ≤ j := Nat.le_of_not_lt first
      have hj' : j - (Memory.areas v blocks xs).length < (arrayAreas v arrays ys).length := by
        have := hj
        rw [show (calleeData blocks arrays v xs ys).length = (Memory.areas v blocks xs).length + (arrayAreas v arrays ys).length from List.length_append] at this
        omega
      have e : (ms ++ ks).getD j 0 = ks.getD (j - (Memory.areas v blocks xs).length) 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (lenB ▸ ge), lenB]
      have a : (calleeData blocks arrays v xs ys)[j] = (arrayAreas v arrays ys)[j - (Memory.areas v blocks xs).length] := List.getElem_append_right ge
      simp only [e, a]
      exact (given v enter).2.owned _ hj'
  obtain ⟨v, d, w, n, enter, run, log, next, whole, seen, left, others, frame_, rest⟩ :=
    callBlocks (N := N) (F := N - K) (most := most) (rest := os.map Obj.area) caller good det loaded live ok back cert saves cursor path snap
      now.rest now.apart room (by omega) (by omega) sizes.2.2.2 spF xs ys numbers (fun v enter => ⟨(given v enter).1.all, (given v enter).2.all⟩)
      (fun j => (ms ++ ks).getD j 0) owner
      (fun v enter a b ha hb lt same => by
        rw [count v enter] at ha hb
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.getD_some] at same
        exact absurd ((List.Nodup.getElem_inj once).mp same) (Nat.ne_of_lt lt))
  refine ⟨v, d, w, n, enter, run, log, next, seen, left, ⟨_, whole⟩, fun p hp => ?_, fun m o there quiet quiet' => ?_, fun os' same holds => ?_⟩
  · obtain ⟨fit, slot⟩ := slots p hp
    have far := of_decide_eq_true (List.all_eq_true.mp high p hp)
    have place : below s N + BitVec.ofNat 64 p.1 = (Joint.frame (N - K) []).base s + BitVec.ofNat 64 (p.1 - K) := by
      show s.regs.SP_EL0 - BitVec.ofNat 64 N + _ = s.regs.SP_EL0 - BitVec.ofNat 64 (N - K) + _
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rw [place] at slot ⊢
    refine ⟨fit, ?_⟩
    have old : BlockHolds s (Joint.frame (N - K) [⟨p.1 - K, p.2.bytes, 1, []⟩]) out.V ((#v[p.2.value], ()) : Contents [⟨p.1 - K, p.2.bytes, 1, []⟩]) :=
      ⟨⟨fun i hi => by obtain rfl : i = 0 := by simpa using hi
                       exact slot, trivial⟩, fun no => nomatch no⟩
    have new := frame_ [⟨p.1 - K, p.2.bytes, 1, []⟩] _ (fun q hq => by cases List.mem_singleton.mp hq; show p.1 - K + p.2.bytes * 1 ≤ N - K; omega) old
    exact new.parts.1 0 Nat.one_pos
  · obtain ⟨hm, e⟩ := List.getElem?_eq_some_iff.mp there
    subst e
    refine (os[m]).carry (V := out.V) (fun j hj => ?_) (now.holds _ (List.mem_cons_of_mem _ (List.getElem_mem hm)))
    refine rest m (by simpa using hm) _ ⟨j, by simpa using hj, by simp⟩ fun j' hj' own written => ?_
    have lenB := (given v enter).1.length
    have lenA := (given v enter).2.length
    by_cases first : j' < (Memory.areas v blocks xs).length
    · have a : (calleeData blocks arrays v xs ys)[j'] = (Memory.areas v blocks xs)[j'] := List.getElem_append_left first
      have own : ms.getD j' 0 = m := by
        rw [← own]; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (lenB ▸ first)]
      obtain ⟨b, mem, e⟩ := areas_written (ms := ms) first (lenB ▸ first)
      have h := List.all_eq_true.mp quiet _ mem
      rw [a, e] at written
      simp only [own, written, bne_self_eq_false, Bool.not_true, Bool.or_self] at h
      exact absurd h (by decide)
    · have ge : (Memory.areas v blocks xs).length ≤ j' := Nat.le_of_not_lt first
      have hr : j' - (Memory.areas v blocks xs).length < (arrayAreas v arrays ys).length := by
        have := hj'
        rw [show (calleeData blocks arrays v xs ys).length = (Memory.areas v blocks xs).length + (arrayAreas v arrays ys).length from List.length_append] at this
        omega
      have a : (calleeData blocks arrays v xs ys)[j'] = (arrayAreas v arrays ys)[j' - (Memory.areas v blocks xs).length] := List.getElem_append_right ge
      have own : ks.getD (j' - (Memory.areas v blocks xs).length) 0 = m := by
        rw [← own]; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (lenB ▸ ge), lenB]
      obtain ⟨b, mem, e⟩ := rows_written (ks := ks) hr (lenA ▸ hr)
      have h := List.all_eq_true.mp quiet' _ mem
      rw [a, e] at written
      simp only [own, written, bne_self_eq_false, Bool.not_true, Bool.or_self] at h
      exact absurd h (by decide)
  · refine ⟨by simp [same], now.apart, now.low, fun o ho => ?_, others⟩
    rcases List.mem_cons.mp ho with rfl | ho
    · trivial
    · exact holds o ho
/-! ## 3. Local structs and fixed-length local arrays, together with arrays -/
section LocalCallRows

theorem Saves.words_nil {fr : Slots} (_ : Saves s N fr V) (k sz : Nat) :
    StoreLoop.Words V (below s N + BitVec.ofNat 64 k) sz [] :=
  fun _ hi => nomatch hi

private theorem words_cons_at {k sz k' : Nat} {x : BitVec (sz * 8)} {xs : List (BitVec (sz * 8))}
    (next : k + sz = k')
    (head : Versions.wordView V (below s N + BitVec.ofNat 64 k) sz x)
    (tail : StoreLoop.Words V (below s N + BitVec.ofNat 64 k') sz xs) :
    StoreLoop.Words V (below s N + BitVec.ofNat 64 k) sz (x :: xs) := by
  subst next
  intro i hi
  cases i with
  | zero =>
    change Versions.wordView V (below s N + BitVec.ofNat 64 k + BitVec.ofNat 64 (sz * 0)) sz x
    simpa using head
  | succ i =>
    have h := tail i (Nat.lt_of_succ_lt_succ hi)
    change Versions.wordView V (below s N + BitVec.ofNat 64 k + BitVec.ofNat 64 (sz * (i + 1))) sz (xs[i]?.getD 0)
    have addr : below s N + BitVec.ofNat 64 k + BitVec.ofNat 64 (sz * (i + 1)) =
        below s N + BitVec.ofNat 64 (k + sz) + BitVec.ofNat 64 (sz * i) := by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 2
      rw [Nat.mul_succ, Nat.add_comm (sz * i) sz, Nat.add_assoc]
    rwa [addr]

theorem Saves.words_consX {fr : Slots} (h : Saves s N fr V) {k k' : Nat} (next : k + 8 = k')
    (i : Nat) {x : BitVec 64} (there : fr[i]? = some (k, .x x))
    {xs : List (BitVec 64)} (tail : StoreLoop.Words V (below s N + BitVec.ofNat 64 k') 8 xs) :
    StoreLoop.Words V (below s N + BitVec.ofNat 64 k) 8 (x :: xs) :=
  words_cons_at next (h _ (List.mem_of_getElem? there)).2 tail

theorem Saves.words_consW {fr : Slots} (h : Saves s N fr V) {k k' : Nat} (next : k + 4 = k')
    (i : Nat) {x : BitVec 32} (there : fr[i]? = some (k, .w x))
    {xs : List (BitVec 32)} (tail : StoreLoop.Words V (below s N + BitVec.ofNat 64 k') 4 xs) :
    StoreLoop.Words V (below s N + BitVec.ofNat 64 k) 4 (x :: xs) :=
  words_cons_at next (h _ (List.mem_of_getElem? there)).2 tail

theorem Saves.words_consH {fr : Slots} (h : Saves s N fr V) {k k' : Nat} (next : k + 2 = k')
    (i : Nat) {x : BitVec 16} (there : fr[i]? = some (k, .h x))
    {xs : List (BitVec 16)} (tail : StoreLoop.Words V (below s N + BitVec.ofNat 64 k') 2 xs) :
    StoreLoop.Words V (below s N + BitVec.ofNat 64 k) 2 (x :: xs) :=
  words_cons_at next (h _ (List.mem_of_getElem? there)).2 tail

theorem Saves.words_consB {fr : Slots} (h : Saves s N fr V) {k k' : Nat} (next : k + 1 = k')
    (i : Nat) {x : BitVec 8} (there : fr[i]? = some (k, .b x))
    {xs : List (BitVec 8)} (tail : StoreLoop.Words V (below s N + BitVec.ofNat 64 k') 1 xs) :
    StoreLoop.Words V (below s N + BitVec.ofNat 64 k) 1 (x :: xs) :=
  words_cons_at next (h _ (List.mem_of_getElem? there)).2 tail

/-- A fixed-length local array on the caller's stack, with all elements already written. -/
theorem HandRows.onStack {target pc : BitVec 64} {out : StateSnap} {fs : List Code} {next : BitVec 64} {r : Nat}
    (c : ArrayArg) (enter : Entry E target pc s out v) (room : StackGiven N E s)
    {ys : List (BitVec (c.size * 8))} {k n : Nat}
    (place : c.place = .reg r) (len : c.length = .fixed n)
    (small : r < 31) (ne : r ≠ 30) (reg_ : out.g[r] = below s N + BitVec.ofNat 64 k)
    (count : ys.length = n) (fit : k + c.size * n ≤ N) (lane : k % c.size = 0) (unit : 16 % c.size = 0)
    (words : StoreLoop.Words out.V (below s N + BitVec.ofNat 64 k) c.size ys) :
    HandRows (only E fs next) v c ys (stackObj s N) := by
  have at' : c.place.address v = below s N + BitVec.ofNat 64 k := by
    rw [place]
    exact handed_at enter small ne reg_
  have hblow : (below s N).toNat + N ≤ 2^55 := stack_low room
  have baseNat : (below s N + BitVec.ofNat 64 k).toNat = (below s N).toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have fit' : k + c.size * ys.length ≤ N := count ▸ fit
  have normal_s : Access.Normal s (below s N + BitVec.ofNat 64 k) (c.size * ys.length) :=
    ⟨by omega, fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact room.bytes.normal (k + j) (by omega)⟩
  have write_s : Access.WriteGrant E s (below s N + BitVec.ofNat 64 k) (c.size * ys.length) :=
    ⟨normal_s,
     fun j hj => by
       rw [BitVec.add_assoc, ← BitVec.ofNat_add]
       exact room.bytes.byte (k + j) (by omega),
     fun q hq => room.bytes.inW q (inFoot_sub_window fit' hq)⟩
  have al_s : (below s N + BitVec.ofNat 64 k).toNat % c.size = 0 :=
    (FrameSlots.grantAt room.bytes k (c.size * n) c.size fit lane unit rfl).1.aligned
  constructor
  · refine ⟨?_, ?_, ?_, fun _ => ⟨?_, ?_⟩, fun _ => ?_⟩
    · rw [len]; exact count
    · show (c.place.address v).toNat + c.size * ys.length ≤ 2^55
      rw [at', baseNat]; omega
    · show (c.place.address v).toNat % c.size = 0
      rw [at']; exact al_s
    · show Access.ReadGrant v (c.place.address v) (c.size * ys.length)
      rw [at']
      refine grantAt enter normal_s fun j hj => ?_
      have pos : 0 < c.size := Nat.pos_of_ne_zero fun z => by
        have none : c.size * ys.length = 0 := Nat.mul_eq_zero.mpr (Or.inl z)
        omega
      have index : j / c.size < ys.length := Nat.div_lt_of_lt_mul hj
      have byte := words.get index (j % c.size) (Nat.mod_lt _ pos)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at byte
      rw [byte]; rfl
    · show StoreLoop.Words (memory v) (c.place.address v) c.size ys
      rw [at']
      refine Joint.wordsCarry words fun j hj => enter.memoryAt (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, baseNat]
      omega
    · show Access.WriteGrant (only E fs next) v (c.place.address v) (c.size * ys.length)
      rw [at']
      exact writeGrantAt enter write_s
  · refine ⟨fun _ => rfl, fun q hq => ?_⟩
    rw [at'] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    dsimp only [stackObj] at hj ⊢
    refine ⟨k + j, by omega, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A fixed-length local array on the caller's stack for a callee `outArray` (write-only, no read permission needed before the call). -/
theorem HandRows.onStackFill {target pc : BitVec 64} {out : StateSnap} {fs : List Code} {next : BitVec 64} {r : Nat}
    (c : ArrayArg) (enter : Entry E target pc s out v) (room : StackGiven N E s)
    {ys : List (BitVec (c.size * 8))} {k n : Nat}
    (place : c.place = .reg r) (len : c.length = .fixed n) (fill : c.use = .fill)
    (small : r < 31) (ne : r ≠ 30) (reg_ : out.g[r] = below s N + BitVec.ofNat 64 k)
    (count : ys.length = n) (fit : k + c.size * n ≤ N) (lane : k % c.size = 0) (unit : 16 % c.size = 0) :
    HandRows (only E fs next) v c ys (stackObj s N) := by
  have at' : c.place.address v = below s N + BitVec.ofNat 64 k := by
    rw [place]
    exact handed_at enter small ne reg_
  have hblow : (below s N).toNat + N ≤ 2^55 := stack_low room
  have baseNat : (below s N + BitVec.ofNat 64 k).toNat = (below s N).toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have fit' : k + c.size * ys.length ≤ N := count ▸ fit
  have normal_s : Access.Normal s (below s N + BitVec.ofNat 64 k) (c.size * ys.length) :=
    ⟨by omega, fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact room.bytes.normal (k + j) (by omega)⟩
  have write_s : Access.WriteGrant E s (below s N + BitVec.ofNat 64 k) (c.size * ys.length) :=
    ⟨normal_s,
     fun j hj => by
       rw [BitVec.add_assoc, ← BitVec.ofNat_add]
       exact room.bytes.byte (k + j) (by omega),
     fun q hq => room.bytes.inW q (inFoot_sub_window fit' hq)⟩
  have al_s : (below s N + BitVec.ofNat 64 k).toNat % c.size = 0 :=
    (FrameSlots.grantAt room.bytes k (c.size * n) c.size fit lane unit rfl).1.aligned
  constructor
  · refine ⟨?_, ?_, ?_, (fun h => by rw [fill] at h; rcases h with h | h <;> cases h), fun _ => ?_⟩
    · rw [len]; exact count
    · show (c.place.address v).toNat + c.size * ys.length ≤ 2^55
      rw [at', baseNat]; omega
    · show (c.place.address v).toNat % c.size = 0
      rw [at']; exact al_s
    · show Access.WriteGrant (only E fs next) v (c.place.address v) (c.size * ys.length)
      rw [at']
      exact writeGrantAt enter write_s
  · refine ⟨fun _ => rfl, fun q hq => ?_⟩
    rw [at'] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    dsimp only [stackObj] at hj ⊢
    refine ⟨k + j, by omega, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- What a written local array holds in the caller's next snapshot. -/
theorem written_local_row {w : StateSnap} {a : ArrayArg} {ys new : List (BitVec (a.size * 8))} {k n : Nat}
    (after : new.length = ys.length ∧ StoreLoop.Words V (a.place.address v) a.size new)
    (eq : ∀ q, Untagged q → w.V q = V q)
    (at' : a.place.address v = below s N + BitVec.ofNat 64 k)
    (room : StackGiven N E s) (count : ys.length = n) (fit : k + a.size * n ≤ N) :
    new.length = n ∧ StoreLoop.Words w.V (below s N + BitVec.ofNat 64 k) a.size new := by
  obtain ⟨len, words⟩ := after
  have hlen : new.length = n := len.trans count
  have hblow := stack_low room
  have baseNat : (below s N + BitVec.ofNat 64 k).toNat = (below s N).toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [at'] at words
  refine ⟨hlen, Joint.wordsCarry words fun j hj => eq _ (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_)⟩
  rw [hlen] at hj
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, baseNat]
  omega

theorem Saves.addRowX {fr : Slots} (h : Saves s N fr V) {k i m n : Nat} {ys : List (BitVec 64)}
    (sum : k + 8 * i = m) (fit : m + 8 ≤ N)
    (len : ys.length = n) (words : StoreLoop.Words V (below s N + BitVec.ofNat 64 k) 8 ys)
    (hi : i < n) :
    Saves s N ((m, .x (ys.getD i 0#64)) :: fr) V := by
  refine h.cons (z := .x (ys.getD i 0#64)) fit ?_
  have w := words i (len.symm ▸ hi)
  rw [← List.getD_eq_getElem?_getD] at w
  exact local_spill sum w

theorem Saves.addRowW {fr : Slots} (h : Saves s N fr V) {k i m n : Nat} {ys : List (BitVec 32)}
    (sum : k + 4 * i = m) (fit : m + 4 ≤ N)
    (len : ys.length = n) (words : StoreLoop.Words V (below s N + BitVec.ofNat 64 k) 4 ys)
    (hi : i < n) :
    Saves s N ((m, .w (ys.getD i 0#32)) :: fr) V := by
  refine h.cons (z := .w (ys.getD i 0#32)) fit ?_
  have w := words i (len.symm ▸ hi)
  rw [← List.getD_eq_getElem?_getD] at w
  exact local_spill sum w

theorem Saves.addRowH {fr : Slots} (h : Saves s N fr V) {k i m n : Nat} {ys : List (BitVec 16)}
    (sum : k + 2 * i = m) (fit : m + 2 ≤ N)
    (len : ys.length = n) (words : StoreLoop.Words V (below s N + BitVec.ofNat 64 k) 2 ys)
    (hi : i < n) :
    Saves s N ((m, .h (ys.getD i 0#16)) :: fr) V := by
  refine h.cons (z := .h (ys.getD i 0#16)) fit ?_
  have w := words i (len.symm ▸ hi)
  rw [← List.getD_eq_getElem?_getD] at w
  exact local_spill sum w

theorem Saves.addRowB {fr : Slots} (h : Saves s N fr V) {k i m n : Nat} {ys : List (BitVec 8)}
    (sum : k + 1 * i = m) (fit : m + 1 ≤ N)
    (len : ys.length = n) (words : StoreLoop.Words V (below s N + BitVec.ofNat 64 k) 1 ys)
    (hi : i < n) :
    Saves s N ((m, .b (ys.getD i 0#8)) :: fr) V := by
  refine h.cons (z := .b (ys.getD i 0#8)) fit ?_
  have w := words i (len.symm ▸ hi)
  rw [← List.getD_eq_getElem?_getD] at w
  exact local_spill sum w

/-- Byte size of a fixed-length array, or `none` if its length is not fixed. -/
def ArrayArg.fixedBytes (a : ArrayArg) : Option Nat :=
  match a.length with
  | .fixed n => some (a.size * n)
  | _ => none

/-- Every array of the callee is either an object of `os` or a fixed-length local array on the caller's stack. -/
def PassedLocalRows (E' : Env) (s v : State) (N : Nat) (os : List Obj) : (rs : List ArrayArg) → Rows rs → List Owner → Prop
  | [], _, qs => qs = []
  | a :: rs, y, .obj m :: qs =>
      (∃ o, os[m]? = some o ∧ HandRows E' v a y.1 o) ∧ PassedLocalRows E' s v N os rs y.2 qs
  | a :: rs, y, .stack k :: qs =>
      a.place.address v = below s N + BitVec.ofNat 64 k ∧ HandRows E' v a y.1 (stackObj s N) ∧
        PassedLocalRows E' s v N os rs y.2 qs
  | _ :: _, _, [] => False

theorem PassedLocalRows.all {E' : Env} : {rs : List ArrayArg} → {y : Rows rs} → {qs : List Owner} →
    PassedLocalRows E' s v N os rs y qs → Supply E' v rs y
  | [], _, _, _ => trivial
  | _ :: _, _, .obj _ :: _, h => ⟨h.1.choose_spec.2.given, h.2.all⟩
  | _ :: _, _, .stack _ :: _, h => ⟨h.2.1.given, h.2.2.all⟩
  | _ :: _, _, [], h => h.elim

theorem PassedLocalRows.length {E' : Env} : {rs : List ArrayArg} → {y : Rows rs} → {qs : List Owner} →
    PassedLocalRows E' s v N os rs y qs → (arrayAreas v rs y).length = qs.length
  | [], _, _, h => by cases h; rfl
  | _ :: _, _, .obj _ :: _, h => congrArg (· + 1) h.2.length
  | _ :: _, _, .stack _ :: _, h => congrArg (· + 1) h.2.2.length
  | _ :: _, _, [], h => h.elim

theorem PassedLocalRows.arrays_length {E' : Env} : {rs : List ArrayArg} → {y : Rows rs} → {qs : List Owner} →
    PassedLocalRows E' s v N os rs y qs → rs.length = qs.length
  | [], _, _, h => by cases h; rfl
  | _ :: _, _, .obj _ :: _, h => congrArg (· + 1) h.2.arrays_length
  | _ :: _, _, .stack _ :: _, h => congrArg (· + 1) h.2.2.arrays_length
  | _ :: _, _, [], h => h.elim

theorem PassedLocalRows.owned {E' : Env} : {rs : List ArrayArg} → {y : Rows rs} → {qs : List Owner} →
    PassedLocalRows E' s v N os rs y qs →
    ∀ j (hj : j < (arrayAreas v rs y).length),
      ∃ ho : ownerOf qs (j + 1) < (⟨true, below s N, N⟩ :: os.map Obj.area).length,
        Within (arrayAreas v rs y)[j] (⟨true, below s N, N⟩ :: os.map Obj.area)[ownerOf qs (j + 1)]
  | [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, _, .obj m :: _, h, 0, _ => by
    obtain ⟨⟨o, there, hand⟩, _⟩ := h
    obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp there
    refine ⟨by simpa [ownerOf] using Nat.succ_lt_succ hi, ?_⟩
    have same : (⟨true, below s N, N⟩ :: os.map Obj.area)[m + 1]'(by simpa using Nat.succ_lt_succ hi) = o.area := by simp [e]
    have w := hand.within
    rw [← same] at w
    exact w
  | _ :: _, _, .stack _ :: _, h, 0, _ => by
    obtain ⟨_, hand, _⟩ := h
    exact ⟨Nat.succ_pos _, hand.within⟩
  | _ :: _, _, .obj _ :: _, h, j + 1, hj => h.2.owned j (Nat.lt_of_succ_lt_succ hj)
  | _ :: _, _, .stack _ :: _, h, j + 1, hj => h.2.2.owned j (Nat.lt_of_succ_lt_succ hj)
  | _ :: _, _, [], h, _, _ => h.elim

theorem PassedLocalRows.area_spec {E' : Env} : {rs : List ArrayArg} → {y : Rows rs} → {qs : List Owner} →
    PassedLocalRows E' s v N os rs y qs →
    ∀ j (hj : j < (arrayAreas v rs y).length),
      ∃ (ha : j < rs.length) (hq : j < qs.length),
        (arrayAreas v rs y)[j].written = rs[j].use.writes ∧
        (arrayAreas v rs y)[j].start = rs[j].place.address v ∧
        (∀ sz, rs[j].fixedBytes = some sz → (arrayAreas v rs y)[j].size = sz) ∧
        (∀ k, qs[j] = .stack k → rs[j].place.address v = below s N + BitVec.ofNat 64 k)
  | [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | a :: _, y, .obj _ :: _, h, 0, _ => by
    refine ⟨Nat.succ_pos _, Nat.succ_pos _, rfl, rfl, ?_, fun _ hk => nomatch hk⟩
    intro sz hsz
    have hc := h.1.choose_spec.2.given.count
    dsimp only [List.getElem_cons_zero] at hsz
    cases hlen : a.length <;> simp [ArrayArg.fixedBytes, hlen] at hsz
    subst hsz
    simp only [hlen] at hc
    change a.size * y.1.length = _
    rw [hc]
  | a :: _, y, .stack k :: _, h, 0, _ => by
    refine ⟨Nat.succ_pos _, Nat.succ_pos _, rfl, rfl, ?_, fun k' hk => by cases hk; exact h.1⟩
    intro sz hsz
    have hc := h.2.1.given.count
    dsimp only [List.getElem_cons_zero] at hsz
    cases hlen : a.length <;> simp [ArrayArg.fixedBytes, hlen] at hsz
    subst hsz
    simp only [hlen] at hc
    change a.size * y.1.length = _
    rw [hc]
  | _ :: _, _, .obj _ :: _, h, j + 1, hj => by
    obtain ⟨ha, hq, w, st, sz, stk⟩ := h.2.area_spec j (Nat.lt_of_succ_lt_succ hj)
    exact ⟨Nat.succ_lt_succ ha, Nat.succ_lt_succ hq, w, st, sz, stk⟩
  | _ :: _, _, .stack _ :: _, h, j + 1, hj => by
    obtain ⟨ha, hq, w, st, sz, stk⟩ := h.2.2.area_spec j (Nat.lt_of_succ_lt_succ hj)
    exact ⟨Nat.succ_lt_succ ha, Nat.succ_lt_succ hq, w, st, sz, stk⟩
  | _ :: _, _, [], h, _, _ => h.elim

/-- One descriptor per callee struct and array: `(writes, fixedByteSize?, owner)`. -/
def callAreaSpecs (blocks : List Block) (ps : List Owner) (arrays : List ArrayArg) (qs : List Owner) :
    List (Bool × Option Nat × Owner) :=
  (blocks.zip ps).map (fun bp => (bp.1.use.writes, some bp.1.size, bp.2)) ++
  (arrays.zip qs).map (fun aq => (aq.1.use.writes, aq.1.fixedBytes, aq.2))

/-- Decidable separation check across all callee structs and arrays:
    every local area has fixed size and lies in `[K, N)`, no caller object is handed twice,
    and any two local areas either are both read-only or lie apart. -/
def OwnersApartRows (K N : Nat) (blocks : List Block) (ps : List Owner) (arrays : List ArrayArg) (qs : List Owner) : Bool :=
  let specs := callAreaSpecs blocks ps arrays qs
  (specs.all fun sp => match sp.2.2 with
    | .obj _ => true
    | .stack k => match sp.2.1 with
      | some sz => decide (K ≤ k ∧ k + sz ≤ N)
      | none => false) &&
  ((List.range specs.length).all fun i =>
    (List.range specs.length).all fun j =>
      if i < j then
        match specs[i]?, specs[j]? with
        | some (_, _, .obj m1), some (_, _, .obj m2) => m1 != m2
        | some (wr1, some sz1, .stack k1), some (wr2, some sz2, .stack k2) =>
            (!wr1 && !wr2) || decide (k1 + sz1 ≤ k2 ∨ k2 + sz2 ≤ k1)
        | some (_, none, .stack _), some (_, _, .stack _) => false
        | some (_, _, .stack _), some (_, none, .stack _) => false
        | _, _ => true
      else true)

private theorem stack_apart_rows {p : BitVec 64} {N k1 s1 k2 s2 : Nat}
    (low : p.toNat + N ≤ 2^55) (f1 : k1 + s1 ≤ N) (f2 : k2 + s2 ≤ N)
    (sep : k1 + s1 ≤ k2 ∨ k2 + s2 ≤ k1) :
    Versions.Apart (p + BitVec.ofNat 64 k1) s1 (p + BitVec.ofNat 64 k2) s2 := by
  intro i hi
  have eq : p + BitVec.ofNat 64 k2 + BitVec.ofNat 64 i - (p + BitVec.ofNat 64 k1) =
      BitVec.ofNat 64 (k2 + i) - BitVec.ofNat 64 k1 := by
    rw [← BitVec.sub_sub, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm p, BitVec.add_sub_cancel]
  rw [eq, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem apart_shrink_rows {p q : BitVec 64} {n m n' m' : Nat}
    (h : Versions.Apart p n q m) (hn : n' ≤ n) (hm : m' ≤ m) : Versions.Apart p n' q m' :=
  fun i hi => Nat.le_trans hn (h i (Nat.lt_of_lt_of_le hi hm))

/-- What stands after BL, callee, RET when callee structs and/or fixed-length arrays may be local on the caller's stack. -/
structure ReturnedLocalRows (plan : AccessPlan) (E : Env) (s : State) (T : List Area) (N : Nat) (fr : Slots) (os : List Obj)
    (ps qs : List Owner) (blocks : List Block) (arrays : List ArrayArg) (d : State) (w : StateSnap) : Prop where
  reach : ∃ k, Run E k s d
  keepSlots : ∀ (is : List Nat) {fr' : Slots}, is.filterMap (fun i => fr[i]?) = fr' →
    (fr'.all fun q =>
      (callAreaSpecs blocks ps arrays qs).all fun sp =>
        match sp.2.2 with
        | .obj _ => true
        | .stack k => !sp.1 || match sp.2.1 with
          | some sz => decide (q.1 + q.2.bytes ≤ k ∨ k + sz ≤ q.1)
          | none => false) = true →
    Saves s N fr' w.V
  same : ∀ m o, os[m]? = some o →
    ((blocks.zip ps).all fun bp => bp.2 != .obj m || !bp.1.use.writes) = true →
    ((arrays.zip qs).all fun aq => aq.2 != .obj m || !aq.1.use.writes) = true →
    o.holds w.V
  whole : ∀ os' : List Obj, os'.map Obj.area = os.map Obj.area → (∀ o ∈ os', o.holds w.V) → Now s T (stackObj s N :: os') w.V

/-- The general form of `Now.callLocalRows`: how the call runs is the premise `runs`, so that it serves unsigned and signed calls. -/
theorem Now.callLocalRowsFrom {plan : AccessPlan} {target pc next : BitVec 64} {fs : List Code} {Went : Nat → State → Prop} {K most kept : Nat}
    {out : StateSnap} {fr : Slots}
    {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {free18 : Bool} {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows arrays → Prop} {stack : State → Ins blocks → Rows arrays → Nat}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (now : Now s T (stackObj s N :: os) out.V) (room : StackGiven N E s) (slots : Saves s N fr out.V)
    (ran : ∀ n d, Went n d → ∃ k, Run E k s d)
    (sp : out.sp = below s N + BitVec.ofNat 64 K) (high : (fr.all fun q => decide (K ≤ q.1)) = true)
    (sizes : most ≤ K ∧ K ≤ N ∧ K % 16 = 0 ∧ N % 16 = 0) (xs : Ins blocks) (ys : Rows arrays)
    (numbers : ∀ v, Entry E target pc s out v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v xs ys ∧ stack v xs ys ≤ most ∧ stack v xs ys % 16 = 0)
    (ps qs : List Owner) (sep : OwnersApartRows K N blocks ps arrays qs = true)
    (given : ∀ v, Entry E target pc s out v →
      PassedLocal (only E fs next) s v N os blocks xs ps ∧
      PassedLocalRows (only E fs next) s v N os arrays ys qs)
    (runs : (∀ v, Entry E target pc s out v → Supplied blocks arrays inputs [] allowed stack (only E fs next) v xs ys ∧
        ApartAll [] (calleeAreas blocks arrays (stack v xs ys) v xs ys ++ [])) →
      (∀ v, Entry E target pc s out v → ∀ q, InAreas (calleeAreas blocks arrays (stack v xs ys) v xs ys ++ []) q → InAreas T q) →
      ∃ v d w n, Entry E target pc s out v ∧ Went n d ∧ atSnap s w d ∧
        Left blocks arrays answer results free18 kept (stack v xs ys) next v out w xs ys (value v xs ys)) :
    ∃ v d w n, Entry E target pc s out v ∧ Went n d ∧ atSnap s w d ∧
      Left blocks arrays answer results free18 kept (stack v xs ys) next v out w xs ys (value v xs ys) ∧
      ReturnedLocalRows plan E s T N fr os ps qs blocks arrays d w := by
  have areas_ := now.areas
  subst areas_
  have hroom := room.room
  have hlow := room.low
  have hblow : (below s N).toNat + N ≤ 2^55 := stack_low room
  have spF : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 (N - K) := by
    rw [sp, below]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have spv (v : State) (enter : Entry E target pc s out v) :
      v.regs.SP_EL0 = below s N + BitVec.ofNat 64 K := enter.regs.sp.trans sp
  have spvF (v : State) (enter : Entry E target pc s out v) :
      v.regs.SP_EL0 = s.regs.SP_EL0 - BitVec.ofNat 64 (N - K) := enter.regs.sp.trans spF
  have below_v (v : State) (enter : Entry E target pc s out v)
      {m : Nat} (hm : m ≤ K) : below v m = below s N + BitVec.ofNat 64 (K - m) := by
    rw [below, spv v enter]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  let specs := callAreaSpecs blocks ps arrays qs
  let allOwn := ps ++ qs
  obtain ⟨sepBounds, sepPairs⟩ := Bool.and_eq_true _ _ |>.mp sep
  have data_spec (v : State) (enter : Entry E target pc s out v) :
      ∀ j (hj : j < (calleeData blocks arrays v xs ys).length),
        ∃ (hs : j < specs.length) (ho_idx : j < allOwn.length),
          specs[j].1 = (calleeData blocks arrays v xs ys)[j].written ∧
          specs[j].2.2 = allOwn[j] ∧
          (∃ ho : ownerOf allOwn (j + 1) < (⟨true, below s N, N⟩ :: os.map Obj.area).length,
            Within (calleeData blocks arrays v xs ys)[j] (⟨true, below s N, N⟩ :: os.map Obj.area)[ownerOf allOwn (j + 1)]) ∧
          (∀ sz, specs[j].2.1 = some sz → (calleeData blocks arrays v xs ys)[j].size ≤ sz) ∧
          (∀ k, allOwn[j] = .stack k → (calleeData blocks arrays v xs ys)[j].start = below s N + BitVec.ofNat 64 k) := by
    intro j hj
    obtain ⟨gB, gA⟩ := given v enter
    have lenB : (Memory.areas v blocks xs).length = ps.length := gB.length
    have lenA : (arrayAreas v arrays ys).length = qs.length := gA.length
    have lenBL : blocks.length = ps.length := gB.blocks_length
    have lenAL : arrays.length = qs.length := gA.arrays_length
    have lenBZ : (blocks.zip ps).length = ps.length := by simp [List.length_zip, lenBL]
    have lenAZ : (arrays.zip qs).length = qs.length := by simp [List.length_zip, lenAL]
    have lenS : specs.length = ps.length + qs.length := by
      simp [specs, callAreaSpecs, List.length_append, List.length_map, lenBZ, lenAZ]
    have lenO : allOwn.length = ps.length + qs.length := List.length_append
    have lenD : (calleeData blocks arrays v xs ys).length = ps.length + qs.length := by
      simp [calleeData, List.length_append, lenB, lenA]
    have hs : j < specs.length := by omega
    have ho_idx : j < allOwn.length := by omega
    by_cases first : j < ps.length
    · have hjB : j < (Memory.areas v blocks xs).length := lenB ▸ first
      obtain ⟨hbb, hbp, wr, st, sz, stk⟩ := gB.area_spec j hjB
      have hdata : (calleeData blocks arrays v xs ys)[j] = (Memory.areas v blocks xs)[j] :=
        List.getElem_append_left hjB
      have hspec : specs[j] = (blocks[j].use.writes, some blocks[j].size, ps[j]) := by
        have hlt : j < ((blocks.zip ps).map fun bp => (bp.1.use.writes, some bp.1.size, bp.2)).length := by
          simp [lenBZ, first]
        simp only [specs, callAreaSpecs, List.getElem_append_left hlt, List.getElem_map, List.getElem_zip]
      have hownE : allOwn[j] = ps[j] := List.getElem_append_left first
      have hownOf : ownerOf allOwn (j + 1) = ownerOf ps (j + 1) := by
        simp only [ownerOf, allOwn, List.getElem?_append_left first]
      refine ⟨hs, ho_idx, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hdata, hspec, wr]
      · rw [hspec, hownE]
      · rw [hdata, hownOf]; exact gB.owned j hjB
      · intro sz' hsz'
        rw [hspec] at hsz'; cases hsz'
        rw [hdata]; exact sz
      · intro k hk
        rw [hownE] at hk
        rw [hdata, st, stk k hk]
    · have ge : ps.length ≤ j := Nat.le_of_not_lt first
      have hjA : j - ps.length < (arrayAreas v arrays ys).length := by omega
      obtain ⟨haa, haq, wr, st, sz, stk⟩ := gA.area_spec (j - ps.length) hjA
      have hdata : (calleeData blocks arrays v xs ys)[j] = (arrayAreas v arrays ys)[j - ps.length] := by
        have ge' : (Memory.areas v blocks xs).length ≤ j := lenB ▸ ge
        simpa [calleeData, lenB] using List.getElem_append_right ge'
      have hspec : specs[j] = (arrays[j - ps.length].use.writes, arrays[j - ps.length].fixedBytes, qs[j - ps.length]) := by
        have hlen1 : ((blocks.zip ps).map fun bp => (bp.1.use.writes, some bp.1.size, bp.2)).length = ps.length := by
          simp [lenBZ]
        have hge1 : ((blocks.zip ps).map fun bp => (bp.1.use.writes, some bp.1.size, bp.2)).length ≤ j := hlen1 ▸ ge
        simp only [specs, callAreaSpecs, List.getElem_append_right hge1, hlen1, List.getElem_map, List.getElem_zip]
      have hownE : allOwn[j] = qs[j - ps.length] := List.getElem_append_right ge
      have hownOf : ownerOf allOwn (j + 1) = ownerOf qs (j - ps.length + 1) := by
        simp only [ownerOf, allOwn, List.getElem?_append_right ge]
      refine ⟨hs, ho_idx, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hdata, hspec, wr]
      · rw [hspec, hownE]
      · rw [hdata, hownOf]; exact gA.owned (j - ps.length) hjA
      · intro sz' hsz'
        rw [hspec] at hsz'
        rw [hdata, sz sz' hsz']
        exact Nat.le_refl _
      · intro k hk
        rw [hownE] at hk
        rw [hdata, st, stk k hk]
  have all_owned (v : State) (enter : Entry E target pc s out v) :
      ∀ j (hj : j < (calleeAreas blocks arrays (stack v xs ys) v xs ys).length),
        ∃ ho : ownerOf allOwn j < (⟨true, below s N, N⟩ :: os.map Obj.area).length,
          Within (calleeAreas blocks arrays (stack v xs ys) v xs ys)[j]
            (⟨true, below s N, N⟩ :: os.map Obj.area)[ownerOf allOwn j] := by
    intro j hj
    obtain ⟨_, _, small, _⟩ := numbers v enter
    cases j with
    | zero =>
      exact ⟨Nat.succ_pos _, fun _ => rfl, fun q h => Joint.lent_inside room (by omega) (spvF v enter) h⟩
    | succ j =>
      exact (data_spec v enter j (Nat.lt_of_succ_lt_succ hj)).2.2.2.2.1
  have covers (v : State) (enter : Entry E target pc s out v) (a : Area)
      (mem : a ∈ calleeAreas blocks arrays (stack v xs ys) v xs ys) :
      ∃ c ∈ (⟨true, below s N, N⟩ :: os.map Obj.area), Within a c := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    obtain ⟨ho, within⟩ := all_owned v enter j hj
    exact ⟨_, List.getElem_mem ho, within⟩
  have supplied (v : State) (enter : Entry E target pc s out v) :
      Supplied blocks arrays inputs [] allowed stack (only E fs next) v xs ys := by
    obtain ⟨regs, may, small, part⟩ := numbers v enter
    obtain ⟨gB, gA⟩ := given v enter
    refine ⟨regs, gB.all, gA.all, may, fun _ => Joint.lend enter room (by omega) (by omega) part sizes.2.2.2 spF, ?_⟩
    refine calleeApart (ownerOf allOwn) now.apart (all_owned v enter) fun a b ha hb lt same => ?_
    cases b with
    | zero => exact absurd lt (Nat.not_lt_zero _)
    | succ b' =>
      have hb' : b' < (calleeData blocks arrays v xs ys).length := Nat.lt_of_succ_lt_succ hb
      obtain ⟨hsB, hoB, wrB, ownB, _, szB, stkB⟩ := data_spec v enter b' hb'
      cases a with
      | zero =>
        have hown : ownerOf allOwn (b' + 1) = 0 := same.symm
        cases hpb : allOwn[b'] with
        | obj m => simp [ownerOf, hoB, hpb] at hown
        | stack kb =>
          have hbound := List.all_eq_true.mp sepBounds _ (List.getElem_mem hsB)
          rw [ownB, hpb] at hbound
          cases hszB : specs[b'].2.1 with
          | none => simp [hszB] at hbound
          | some szb =>
            rw [hszB] at hbound
            have hkb := of_decide_eq_true hbound
            refine Or.inr ?_
            show Versions.Apart (below v (stack v xs ys)) (stack v xs ys)
              (calleeData blocks arrays v xs ys)[b'].start (calleeData blocks arrays v xs ys)[b'].size
            rw [below_v v enter (by omega), stkB kb hpb]
            exact apart_shrink_rows (stack_apart_rows hblow (by omega) (by omega) (Or.inl (by omega))) (Nat.le_refl _) (szB szb hszB)
      | succ a' =>
        have ha' : a' < (calleeData blocks arrays v xs ys).length := Nat.lt_of_succ_lt_succ ha
        have lt' : a' < b' := Nat.lt_of_succ_lt_succ lt
        obtain ⟨hsA, hoA, wrA, ownA, _, szA, stkA⟩ := data_spec v enter a' ha'
        have hpair := List.all_eq_true.mp (List.all_eq_true.mp sepPairs a' (List.mem_range.mpr hsA)) b' (List.mem_range.mpr hsB)
        rw [ite_eq_left lt', List.getElem?_eq_getElem hsA, List.getElem?_eq_getElem hsB] at hpair
        cases hpa : allOwn[a'] <;> cases hpb : allOwn[b']
        · rename_i ma mb
          simp only [ownerOf, hoA, hoB, List.getElem?_eq_getElem, hpa, hpb] at same
          have eqm : ma = mb := Nat.succ.inj same
          rw [show specs[a'] = (specs[a'].1, specs[a'].2.1, Owner.obj ma) from by rw [← hpa, ← ownA]] at hpair
          rw [show specs[b'] = (specs[b'].1, specs[b'].2.1, Owner.obj mb) from by rw [← hpb, ← ownB]] at hpair
          simp [eqm] at hpair
        · simp only [ownerOf, hoA, hoB, List.getElem?_eq_getElem, hpa, hpb] at same
          exact absurd same (Nat.succ_ne_zero _)
        · simp only [ownerOf, hoA, hoB, List.getElem?_eq_getElem, hpa, hpb] at same
          exact absurd same.symm (Nat.succ_ne_zero _)
        · rename_i ka kb
          have hboundA := List.all_eq_true.mp sepBounds _ (List.getElem_mem hsA)
          have hboundB := List.all_eq_true.mp sepBounds _ (List.getElem_mem hsB)
          rw [ownA, hpa] at hboundA
          rw [ownB, hpb] at hboundB
          cases hszA : specs[a'].2.1 with
          | none => simp [hszA] at hboundA
          | some sza =>
            cases hszB : specs[b'].2.1 with
            | none => simp [hszB] at hboundB
            | some szb =>
              rw [hszA] at hboundA
              rw [hszB] at hboundB
              have hka := of_decide_eq_true hboundA
              have hkb := of_decide_eq_true hboundB
              rw [show specs[a'] = (specs[a'].1, some sza, Owner.stack ka) from by rw [← hszA, ← hpa, ← ownA]] at hpair
              rw [show specs[b'] = (specs[b'].1, some szb, Owner.stack kb) from by rw [← hszB, ← hpb, ← ownB]] at hpair
              rcases Bool.or_eq_true _ _ |>.mp hpair with hro | hsep
              · obtain ⟨hwa, hwb⟩ := Bool.and_eq_true _ _ |>.mp hro
                have hwa' : specs[a'].1 = false := by cases h : specs[a'].1 <;> simp_all
                have hwb' : specs[b'].1 = false := by cases h : specs[b'].1 <;> simp_all
                exact Or.inl ⟨wrA.symm.trans hwa', wrB.symm.trans hwb'⟩
              · have hdisj := of_decide_eq_true hsep
                refine Or.inr ?_
                show Versions.Apart (calleeData blocks arrays v xs ys)[a'].start (calleeData blocks arrays v xs ys)[a'].size
                  (calleeData blocks arrays v xs ys)[b'].start (calleeData blocks arrays v xs ys)[b'].size
                rw [stkA ka hpa, stkB kb hpb]
                exact apart_shrink_rows (stack_apart_rows hblow (by omega) (by omega) hdisj) (szA sza hszA) (szB szb hszB)
  obtain ⟨v, d, w, n, enter, went, seen, left⟩ :=
    runs (fun v enter => ⟨supplied v enter, by simpa using (supplied v enter).apart⟩)
      (fun v enter q ⟨a, mem, h⟩ => by
        rw [List.append_nil] at mem
        obtain ⟨c, hc, within⟩ := covers v enter a mem
        exact ⟨c, hc, within.2 q h⟩)
  have small := (numbers v enter).2.2.1
  have others : OthersUnchanged s (⟨true, below s N, N⟩ :: os.map Obj.area) w.V :=
    Joint.outside now.rest left.others fun a mem written q h => by
      obtain ⟨c, hc, within⟩ := covers v enter a mem
      exact ⟨c, hc, within.1 written, within.2 q h⟩
  refine ⟨v, d, w, n, enter, went, seen, left, ran n d went, ?_, ?_, ?_⟩
  · intro is fr' e disj p hp
    have hp_fr : p ∈ fr := by
      rw [← e] at hp
      obtain ⟨idx, _, there⟩ := List.mem_filterMap.mp hp
      exact List.mem_of_getElem? there
    obtain ⟨fit, old⟩ := slots p hp_fr
    have far : K ≤ p.1 := of_decide_eq_true (List.all_eq_true.mp high p hp_fr)
    have disj_p := List.all_eq_true.mp disj p hp
    refine ⟨fit, old.carry fun j hj => ?_⟩
    refine left.others _ fun a mem written near => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨t', ht', eq⟩ := near
      dsimp only at ht' eq
      rw [below_v v enter (by omega)] at eq
      have eq' := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq'
      omega
    · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem mem
      obtain ⟨hsI, hoI, wrI, ownI, ⟨ho, within⟩, szI, stkI⟩ := data_spec v enter idx hidx
      cases hpidx : allOwn[idx] with
      | obj r =>
        simp only [ownerOf, hoI, List.getElem?_eq_getElem, hpidx] at ho within
        have inStack : Claim.bytes (below s N) N (below s N + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
          refine ⟨p.1 + j, by omega, ?_⟩
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact apart_bytes now.apart (i := 0) (j := r + 1) (Nat.succ_pos _) ho (Nat.succ_ne_zero _).symm (Or.inl rfl)
          inStack (within.2 _ near)
      | stack ks =>
        have hok := List.all_eq_true.mp disj_p _ (List.getElem_mem hsI)
        have hbound := List.all_eq_true.mp sepBounds _ (List.getElem_mem hsI)
        rw [ownI, hpidx] at hok hbound
        rw [wrI, written] at hok
        cases hszI : specs[idx].2.1 with
        | none => simp [hszI] at hbound
        | some sz =>
          rw [hszI] at hok hbound
          have hsep : p.1 + p.2.bytes ≤ ks ∨ ks + sz ≤ p.1 := by simpa using hok
          have hkb : K ≤ ks ∧ ks + sz ≤ N := by simpa using hbound
          have hle := szI sz hszI
          obtain ⟨t', ht', eq⟩ := near
          have ht'' : t' < sz := Nat.lt_of_lt_of_le ht' hle
          rw [stkI ks hpidx] at eq
          have eq' := congrArg BitVec.toNat eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq'
          omega
  · intro m o there quietB quietA
    obtain ⟨hm, e⟩ := List.getElem?_eq_some_iff.mp there
    subst e
    have quietAll : (specs.all fun sp => sp.2.2 != .obj m || !sp.1) = true := by
      simp only [specs, callAreaSpecs, List.all_append, List.all_map, Bool.and_eq_true]
      exact ⟨quietB, quietA⟩
    refine (os[m]).carry (V := out.V) (fun j hj => ?_) (now.holds _ (List.mem_cons_of_mem _ (List.getElem_mem hm)))
    refine left.others _ fun a mem written near => ?_
    have hm' : m + 1 < (⟨true, below s N, N⟩ :: os.map Obj.area).length := by simpa using Nat.succ_lt_succ hm
    have here : Claim.bytes (⟨true, below s N, N⟩ :: os.map Obj.area)[m + 1].start
        (⟨true, below s N, N⟩ :: os.map Obj.area)[m + 1].size (os[m].area.start + BitVec.ofNat 64 j) := by
      exact ⟨j, by simpa using hj, by simp⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact apart_bytes now.apart (i := 0) (j := m + 1) (Nat.succ_pos _) (by simpa using Nat.succ_lt_succ hm)
        (Nat.succ_ne_zero _).symm (Or.inl rfl) (Joint.lent_inside room (by omega) (spvF v enter) near) here
    · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem mem
      obtain ⟨hsI, hoI, wrI, ownI, ⟨ho, within⟩, _, _⟩ := data_spec v enter idx hidx
      cases hpidx : allOwn[idx] with
      | stack ks =>
        simp only [ownerOf, hoI, List.getElem?_eq_getElem, hpidx] at ho within
        exact apart_bytes now.apart (i := 0) (j := m + 1) (Nat.succ_pos _) (by simpa using Nat.succ_lt_succ hm)
          (Nat.succ_ne_zero _).symm (Or.inl rfl) (within.2 _ near) here
      | obj r =>
        simp only [ownerOf, hoI, List.getElem?_eq_getElem, hpidx] at ho within
        by_cases same : r = m
        · subst same
          have hok := List.all_eq_true.mp quietAll _ (List.getElem_mem hsI)
          rw [ownI, hpidx, wrI, written] at hok
          simp at hok
        · exact apart_bytes now.apart (i := r + 1) (j := m + 1) ho (by simpa using Nat.succ_lt_succ hm)
            (fun eq => same (Nat.succ.inj eq)) (Or.inl (within.1 written)) (within.2 _ near) here
  · intro os' same holds
    refine ⟨by simp [same], now.apart, now.low, fun o ho => ?_, others⟩
    rcases List.mem_cons.mp ho with rfl | ho
    · trivial
    · exact holds o ho

/-- Call rule allowing callee structs and fixed-length arrays to be either caller objects in `os` or local variables on the caller's stack. -/
theorem Now.callLocalRows {plan : AccessPlan} {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i K most kept : Nat}
    {f : Code} {reaches : List Code} {u : State} {out : StateSnap} {fr : Slots}
    {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {free18 : Bool} {answer : Answer} {results : List RegBits}
    {allowed : State → Ins blocks → Rows arrays → Prop} {stack : State → Ins blocks → Rows arrays → Nat}
    {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}
    (now : Now s T (stackObj s N :: os) out.V) (room : StackGiven N E s) (slots : Saves s N fr out.V)
    (caller : Layout.Placed plan E base t width) (good : E.Safe) (det : CodeDet E.code)
    (loaded : Loaded plan E (f :: reaches)) (live : 0 < f.text.count)
    (ok : Layout.callOK base t i (f.pc + f.text.entry) = true)
    (back : ∀ c ∈ f :: reaches, c.returnsTo (Layout.pc base t i + 4#64) = true)
    (cert : Works f reaches blocks arrays inputs [] free18 kept answer results allowed stack none value) (saves : kept ≤ 30)
    (cursor : At E (Layout.pc base t i) u) (path : ∃ k, Run E k s u) (snap : atSnap s out u)
    (sp : out.sp = below s N + BitVec.ofNat 64 K) (high : (fr.all fun q => decide (K ≤ q.1)) = true)
    (sizes : most ≤ K ∧ K ≤ N ∧ K % 16 = 0 ∧ N % 16 = 0) (xs : Ins blocks) (ys : Rows arrays)
    (numbers : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v → (∀ w ∈ inputs, w.ok v.regs.gpr) ∧
      allowed v xs ys ∧ stack v xs ys ≤ most ∧ stack v xs ys % 16 = 0)
    (ps qs : List Owner) (sep : OwnersApartRows K N blocks ps arrays qs = true)
    (given : ∀ v, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v →
      PassedLocal (only E (f :: reaches) (Layout.pc base t i + 4#64)) s v N os blocks xs ps ∧
      PassedLocalRows (only E (f :: reaches) (Layout.pc base t i + 4#64)) s v N os arrays ys qs) :
    ∃ v d w n, Entry E (Layout.pc f.pc f.text 0) (Layout.pc base t i) s out v ∧
      Run E n u d ∧ Recorded plan E (InAreas T) n u d ∧ At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧
      Left blocks arrays answer results free18 kept (stack v xs ys) (Layout.pc base t i + 4#64) v out w xs ys (value v xs ys) ∧
      ReturnedLocalRows plan E s T N fr os ps qs blocks arrays d w := by
  obtain ⟨k0, path⟩ := path
  obtain ⟨v, d, w, n, enter, ⟨run, log, after⟩, seen, left, rest⟩ :=
    now.callLocalRowsFrom (fs := f :: reaches) (next := Layout.pc base t i + 4#64) (value := value) (results := results) (answer := answer) (free18 := free18) (kept := kept)
      (Went := fun n d => Run E n u d ∧ Recorded plan E (InAreas T) n u d ∧ At E (Layout.pc base t i + 4#64) d)
      room slots (fun _ _ went => ⟨_, path.append went.1⟩) sp high sizes xs ys numbers ps qs sep given fun supplied inside => by
        obtain ⟨v, d, w, n, enter, run, log, after, seen, left⟩ :=
          callWorksAt (more := []) (scope := InAreas T) caller good det loaded live ok back cursor path snap (fun _ _ => worksAt cert) saves
            (fun _ h => nomatch h) xs ys supplied inside
        exact ⟨v, d, w, _, enter, ⟨run, log, after⟩, seen, left⟩
  exact ⟨v, d, w, n, enter, run, log, after, seen, left, rest⟩

end LocalCallRows

end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
