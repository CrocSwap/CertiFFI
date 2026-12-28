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
    have old : BlockHolds s (Joint.frame (N - K) [⟨p.1 - K, 8, 1, []⟩]) out.V ((#v[p.2], ()) : Contents [⟨p.1 - K, 8, 1, []⟩]) :=
      ⟨⟨fun i hi => by obtain rfl : i = 0 := by simpa using hi
                       exact slot, trivial⟩, fun no => nomatch no⟩
    have new := frame_ [⟨p.1 - K, 8, 1, []⟩] _ (fun q hq => by cases List.mem_singleton.mp hq; show p.1 - K + 8 * 1 ≤ N - K; omega) old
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
end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
