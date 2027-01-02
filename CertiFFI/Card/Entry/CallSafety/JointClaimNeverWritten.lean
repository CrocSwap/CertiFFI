/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimNeverFixed
/-! # Which memory and registers a description asks for (second half of `JointClaimNever`)
`quiet_views`: for a sound and fair description there are a memory and registers that hold everything it promises, and they differ from the state at the call only where the function may write.
A return with the same page tables also keeps the named pages unguarded. NOT SAID HERE: that the real function writes this. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

open IsaWitness.Release.Export.KitMem (Untagged TagEq)
variable {E E' : Env} {s : State} {base : BitVec 64} {own : Own} {V U : Bytes}
variable {d : Described} {value : d.Model} {hist : History} {H : Header} {a : Assumption}

/- The next two proofs extend the constructions in AssumedConsistent.lean. -/
theorem blocks_write (s : State) : (bs : List Block) → (x : Ins bs) → (y : Outs bs) →
    (∀ b ∈ bs, partsSound b.size 0 b.parts = true ∧ b.size ≤ 2^55 ∧ b.use ≠ .scratch) → Separate s bs x → KeepsNull bs x y → KeepsValid bs x y →
    ∃ V, BlocksAfter s V bs x y ∧ OthersUnchanged s (areas s bs x) V ∧ ∀ q, V q = memory s q ∨ (V q).isSome = true
  | [], _, _, _, _, _, _ => ⟨memory s, trivial, fun _ _ => rfl, fun _ => .inl rfl⟩
  | b :: bs, x, y, ok, sep, null_, valid => by
    obtain ⟨V, after, others, tot⟩ := blocks_write s bs x.2 y.2 (fun c m => ok c (List.mem_cons_of_mem _ m)) sep.2 null_.2 valid.2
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
    | scratch => exact (reads rfl).elim
    | read =>
      cases null with
      | false => exact ⟨V, ⟨Or.inl rfl, after⟩, out, tot⟩
      | true =>
        rcases hx : x.1 with _ | x1
        · exact ⟨V, ⟨by simp [OrNull.option, Back.option, hx], after⟩, out, tot⟩
        · exact ⟨V, ⟨by simp [OrNull.option, Back.option, hx], after⟩, out, tot⟩
    | fill | update =>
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

theorem arrays_write {E : Env} {l : List Nat} (s : State) : (i : Nat) → (more : List ArrayArg) → (x : Rows more) → (z : Results more) → (∀ a ∈ more, 0 < a.size) →
    SupplySome l E s i more x → ApartAll [] (arrayAreas s more x) → KeepsLength more x z → (V : Bytes) →
    ∃ U, ArraysAfter s U more x z ∧ (∀ q, (∀ a ∈ arrayAreas s more x, a.written = true → ¬ bytes a.start a.size q) → U q = V q) ∧ ∀ q, U q = V q ∨ (U q).isSome = true
  | _, [], _, _, _, _, _, _, V => ⟨V, trivial, fun _ _ => rfl, fun _ => .inl rfl⟩
  | i, a :: more, x, z, pos, given, apart, len, V0 => by
    obtain ⟨V, after, others, tot⟩ := arrays_write s (i+1) more x.2 z.2 (fun c m => pos c (List.mem_cons_of_mem _ m)) given.2 (apart_tail apart) len.2 V0
    have p := pos a List.mem_cons_self
    have small : a.size * x.1.length ≤ 2^55 := by
      have g := given.1
      split at g
      · rw [g]; simp
      · have := g.low; omega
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

def VarChecks (vs : List Variable) : Prop :=
  ∀ v ∈ vs, partsSound v.size 0 v.parts = true ∧ v.size ≤ 2^55

theorem variable_writes (v : Variable) (y : Back v.use false (Contents v.parts)) {z : Contents v.parts}
    (h : Back.option v.use false y = some z) : v.written = true := by
  obtain ⟨_,_,_,_,w⟩ := v
  cases w
  · cases h
  · rfl

theorem vars_on : (vs : List Variable) → (y : After vs) → VarChecks vs →
    (∀ a ∈ variableAreas base vs, a.written = true → ∀ q, bytes a.start a.size q → U q = V q) →
    VariablesAfter base s V vs y → VariablesAfter base s U vs y
  | [], _, _, _, _ => trivial
  | v :: vs, y, ok, same, h => by
    refine ⟨?_, vars_on vs y.2 (fun b m => ok b (List.mem_cons_of_mem _ m))
      (fun a m => same a (List.mem_cons_of_mem _ m)) h.2⟩
    have g := h.1
    have first := same _ List.mem_cons_self
    have rise := parts_rise _ (ok v List.mem_cons_self).1
    split
    · next z hz =>
      rw [hz] at g
      have wr := variable_writes v y.1 hz
      have eq : ∀ j < v.size, U (v.start base + BitVec.ofNat 64 j) = V (v.start base + BitVec.ofNat 64 j) :=
        fun j hj => first wr _ ⟨j, hj, rfl⟩
      exact ⟨Holds.onParts _ z (rising_pos _ rise.1) (fun j ⟨p, m, _, k⟩ =>
        eq j (Nat.lt_of_lt_of_le k (rise.2 p m))) g.1, fun j hj n => (eq j hj).trans (g.2 j hj n)⟩
    · trivial

theorem vars_write (base : BitVec 64) (s : State) : (vs : List Variable) → (y : After vs) → VarChecks vs →
    ApartAll [] (variableAreas base vs) →
    ∃ V, VariablesAfter base s V vs y ∧ OthersUnchanged s (variableAreas base vs) V ∧
      ∀ q, V q = memory s q ∨ (V q).isSome = true
  | [], _, _, _ => ⟨memory s, trivial, fun _ _ => rfl, fun _ => .inl rfl⟩
  | v :: vs, y, ok, ap => by
    have tail : VarChecks vs := fun b m => ok b (List.mem_cons_of_mem _ m)
    obtain ⟨V, after, far, total⟩ := vars_write base s vs y.2 tail (apart_tail ap)
    have out : OthersUnchanged s (variableAreas base (v :: vs)) V :=
      fun q h => far q fun a m => h a (List.mem_cons_of_mem _ m)
    rcases e : Back.option v.use false y.1 with _ | z
    · exact ⟨V, ⟨by rw [e]; trivial, after⟩, out, total⟩
    have wr := variable_writes v y.1 e
    obtain ⟨sound, small⟩ := ok v List.mem_cons_self
    obtain ⟨r, f⟩ := parts_rise _ sound
    obtain ⟨U, h, gap, off, tot⟩ := fill_parts (base := v.start base) small v.parts r f z V
    refine ⟨U, ⟨?_, vars_on vs y.2 tail (fun c m _ q hq => off q fun hit =>
      apart_first ap wr hit m hq) after⟩, fun q no => (off q (no _ List.mem_cons_self wr)).trans (out q no), fun q => ?_⟩
    · rw [e]
      exact ⟨h, fun j hj n => (gap j hj n).trans (far _ fun c m _ => apart_first ap wr ⟨j,hj,rfl⟩ m)⟩
    · rcases tot q with eq | has
      · rw [eq]; exact total q
      · exact .inr has

def ErrByte (own : Own) (e : Bool) (q : BitVec 64) := e = true ∧ bytes own.errno 4 q

theorem errno_write (own : Own) (V : Bytes) : (e : Bool) → (x : Errno e) →
    ∃ U, Errno.Holds U own.errno e x ∧ (∀ q, ¬ ErrByte own e q → U q = V q) ∧
      ∀ q, ErrByte own e q → (U q).isSome = true
  | false, _ => ⟨V, trivial, fun _ _ => rfl, fun _ h => by cases h.1⟩
  | true, x => by
    obtain ⟨U, h, far, _⟩ := fill_list (base := own.errno) (k := 4) (n := 1) (by decide) (by decide) [x] rfl V
    have holds : Versions.wordView U own.errno 4 x := by
      have e := h 0 (Nat.zero_lt_succ 0)
      simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at e
      exact e
    refine ⟨U, holds, fun q no => far q fun b => no ⟨rfl, b⟩, ?_⟩
    rintro q ⟨_, j, hj, rfl⟩
    rw [holds j hj]; rfl

/-- Consequences of the checked header used by the construction. -/
structure Checked (H : Header) (a : Assumption) (d : Described) : Prop where
  blocks : ∀ b ∈ d.blocks, partsSound b.size 0 b.parts = true ∧ b.size ≤ 2^55 ∧ b.use ≠ .scratch
  arrays : ∀ x ∈ d.arrays, 0 < x.size
  vars : VarChecks d.vars
  errno : d.errno = true → d.library = true
  answer : d.answer.sound d.arrays = true
  tell : tellable d.answer = true
  float : ∀ w, d.float = some w → w ≤ 64
  keeps : ∀ r ∈ a.keeps, r ∉ answerRegisters d.answer

theorem checked (sound : Assumption.sound H a = true) (said : a.says = .described d) : Checked H a d := by
  have ar := array_checks sound said
  unfold Assumption.sound at sound
  rw [said] at sound
  simp only [Bool.and_eq_true] at sound
  have k := sound.1.1.1.2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, en⟩, header⟩, bl⟩, _⟩, tell, _⟩, fl⟩, _⟩, _⟩, _⟩, vs⟩, _⟩ := sound.2
  simp only [Works.headerSound, Bool.and_eq_true] at header
  refine ⟨?_, fun x hx => (ar x hx).1, ?_, ?_, header.1.2, tell, ?_, ?_⟩
  · intro b m
    have h := List.all_eq_true.1 header.1.1.1.1.1.1.1.1.1.1.1.1.1.2 b m
    simp only [Block.sound, Bool.and_eq_true, decide_eq_true_eq] at h
    have sz : b.size ≤ 65536 := by simp only [h]
    exact ⟨by simp only [h], by omega, by simpa using List.all_eq_true.1 bl b m⟩
  · intro v m
    simp only [variablesSound, Bool.and_eq_true] at vs
    have h := List.all_eq_true.1 vs.1.1 v m
    simp only [Variable.fine, Bool.and_eq_true, decide_eq_true_eq] at h
    have sz := h.1.1.1.2
    exact ⟨h.1.2, by omega⟩
  · intro e
    simp [e] at en
    exact en.1
  · intro w e
    simp [widths, e] at fl
    omega
  · intro r m
    have h := List.all_eq_true.1 k r m
    simp [Says.results] at h
    exact h.2

theorem library_of (mem : a ∈ H.assumed) (said : a.says = .described d)
    (lib : d.library = true) : H.library = true :=
  List.any_eq_true.2 ⟨a, mem, by simp [said, Says.library?, lib]⟩

theorem quiet_of (mem : a ∈ H.assumed) (quiet : H.outside = .quiet) : a.outside = .quiet := by
  have aux : ∀ l : List Assumption, a ∈ l → (l.map (·.outside)).foldr Outside.join .quiet = .quiet →
      a.outside = .quiet := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      intro m h
      simp only [List.map_cons, List.foldr_cons] at h
      have both : b.outside = .quiet ∧ (l.map (·.outside)).foldr Outside.join .quiet = .quiet := by
        revert h; generalize b.outside = x; generalize (l.map (·.outside)).foldr Outside.join .quiet = y; cases x <;> cases y <;> simp [Outside.join]
      rcases List.mem_cons.1 m with rfl | m
      · exact both.1
      · exact ih m both.2
  exact aux _ mem quiet

/-- Every slice of a tellable, sound answer starts at bit zero and is nonempty. -/
theorem register_slice {arrays : List ArrayArg} : (r : Answer) → tellable r = true → r.sound arrays = true →
    ∀ i ∈ answerRegisters r, i ≤ 17 ∧ ∃ w, 0 < w ∧ (i,0,w) ∈ r.slices
  | .void, _, _, _, m => absurd m List.not_mem_nil
  | .bits r l w, t, h, i, m => by
    simp [tellable] at t
    simp [Answer.sound] at h
    simp [answerRegisters] at m
    subst i
    exact ⟨h.1.1, w, by omega, by simp [Answer.slices, t.1]⟩
  | .wide lo hi, _, h, i, m => by
    simp [Answer.sound] at h
    simp [answerRegisters] at m
    exact ⟨by omega, 64, by decide, by simp [Answer.slices, m]⟩
  | .both r t, ht, hs, i, m => by
    simp only [tellable, Answer.sound, Bool.and_eq_true] at ht hs
    rcases List.mem_append.1 m with m | m
    · obtain ⟨le,w,pos,k⟩ := register_slice r ht.1 hs.1.2 i m
      exact ⟨le,w,pos,List.mem_append_left _ k⟩
    · obtain ⟨le,w,pos,k⟩ := register_slice t ht.2 hs.2 i m
      exact ⟨le,w,pos,List.mem_append_right _ k⟩
  | .input .., h, _, _, _ | .elementAt .., h, _, _, _ | .found .., h, _, _, _ | .either .., h, _, _, _ => by cases h

abbrev GPR := Vector (BitVec 64) 31

/-- The result may be placed in any initial register file. It is stable under
further writes to registers outside its own list. -/
theorem write_answer (s : State) {arrays : List ArrayArg} :
    (r : Answer) → tellable r = true → r.sound arrays = true → (x : r.Value) → (old : GPR) →
    ∃ g : GPR, (∀ i (hi : i < 31), i ∉ answerRegisters r → g[i] = old[i]) ∧
      ∀ u : GPR, (∀ i (hi : i < 31), i ∈ answerRegisters r → u[i] = g[i]) →
        ∀ n, r.Holds s u x n
  | .void, _, _, _, old => ⟨old, fun _ _ _ => rfl, fun _ _ _ => trivial⟩
  | .bits r low w, ht, hs, x, old => by
    simp [tellable] at ht
    simp [Answer.sound] at hs
    have hr : r < 31 := by omega
    obtain ⟨rfl, hw⟩ := ht
    revert x
    intro (x : BitVec w)
    refine ⟨old.set r (x.setWidth 64), fun i hi m => ?_, fun u same n => ?_⟩
    · simp [answerRegisters] at m
      rw [Vector.getElem_set_ne _ _ (by omega)]
    · show reg w u r = x
      rw [reg_low _ r hr hw, same _ hr List.mem_cons_self, Vector.getElem_set_self]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi, show i < 64 by omega]
  | .wide lo hi, _, hs, x, old => by
    simp [Answer.sound] at hs
    have hl : lo < 31 := by omega
    have hh : hi < 31 := by omega
    revert x
    intro (x : BitVec (64+64))
    refine ⟨(old.set lo (x.extractLsb' 0 64)).set hi (x.extractLsb' 64 64),
      fun i h m => ?_, fun u same n => ?_⟩
    · simp [answerRegisters] at m
      rw [Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set_ne _ _ (by omega)]
    · show BitVec.append (reg 64 u hi) (reg 64 u lo) = x
      rw [reg_low u hi hh (by decide), reg_low u lo hl (by decide), BitVec.extractLsb'_eq_self,
        BitVec.extractLsb'_eq_self, same _ hh (by simp [answerRegisters]), same _ hl List.mem_cons_self,
        Vector.getElem_set_self, Vector.getElem_set_ne _ _ (by omega), Vector.getElem_set_self]
      exact BitVec.extractLsb'_append_extractLsb'
  | .both r t, ht, hs, x, old => by
    simp only [tellable, Answer.sound, Bool.and_eq_true] at ht hs
    obtain ⟨g, fg, ag⟩ := write_answer s r ht.1 hs.1.2 x.1 old
    obtain ⟨k, fk, ak⟩ := write_answer s t ht.2 hs.2 x.2 g
    refine ⟨k, fun i hi m => (fk i hi fun p => m (List.mem_append_right _ p)).trans
      (fg i hi fun p => m (List.mem_append_left _ p)), fun u same n =>
      ⟨ag u (fun i hi m => (same i hi (List.mem_append_left _ m)).trans (fk i hi ?_)) n,
       ak u (fun i hi m => same i hi (List.mem_append_right _ m)) n⟩⟩
    intro m'
    obtain ⟨_, w, pw, mw⟩ := register_slice r ht.1 hs.1.2 _ m
    obtain ⟨_, z, pz, mz⟩ := register_slice t ht.2 hs.2 _ m'
    have ap := List.all_eq_true.1 (List.all_eq_true.1 hs.1.1 _ mw) _ mz
    simp [Slice.apart] at ap
    omega
  | .input .., h, _, _, _ | .elementAt .., h, _, _, _ | .found .., h, _, _, _ | .either .., h, _, _, _ => by cases h

theorem write_float : (r : Option Nat) → (∀ w, r = some w → w ≤ 64) → (x : FloatResult r) →
    ∃ z : BitVec 64, ∀ t : State, t.regs._Z[0].extractLsb' 0 64 = z → FloatResult.Holds t r x
  | none, _, _ => ⟨0, fun _ _ => trivial⟩
  | some w, ok, x => by
    have le := ok w rfl
    revert x
    intro (x : BitVec w)
    refine ⟨x.setWidth 64, fun t eq => ?_⟩
    simp only [FloatResult.Holds, lane, Nat.zero_lt_succ, dite_true]
    rw [← BitVec.extractLsb'_extractLsb'_of_le (len' := 64) (by omega), eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show i < 64 by omega]

/- All bytes selected by the construction have write permission in the original state. -/
def InWrite (l : List Area) (q : BitVec 64) := ∃ b ∈ l, b.written = true ∧ bytes b.start b.size q

def Target (d : Described) (base : BitVec 64) (own : Own) (s : State) (m : d.Input) (q : BitVec 64) :=
  InWrite (d.areas base s m) q ∨ ErrByte own d.errno q

theorem block_grants : (bs : List Block) → (x : Ins bs) → All E s bs x →
    ∀ b ∈ areas s bs x, b.written = true → 0 < b.size → Access.WriteGrant E s b.start b.size
  | [], _, _, _, m, _, _ => absurd m List.not_mem_nil
  | b :: bs, x, g, c, m, w, pos => by
    rcases List.mem_cons.1 m with rfl | m
    · have h := g.1
      cases e : OrNull.option b.null x.1 <;> simp only [e, Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ite_false, ite_true] at pos h ⊢
      · omega
      · exact h.write (by simpa [Use.writes] using w)
    · exact block_grants bs x.2 g.2 c m w pos

theorem array_grants {l : List Nat} : (i : Nat) → (as_ : List ArrayArg) → (x : Rows as_) →
    SupplySome l E s i as_ x → ∀ b ∈ arrayAreas s as_ x, b.written = true → 0 < b.size →
      Access.WriteGrant E s b.start b.size
  | _, [], _, _, _, m, _, _ => absurd m List.not_mem_nil
  | i, a :: more, x, g, b, m, w, pos => by
    rcases List.mem_cons.1 m with rfl | m
    · have h := g.1
      split at h
      · simp [h] at pos
      · exact h.write (by simpa [Use.writes] using w)
    · exact array_grants (i+1) more x.2 g.2 b m w pos

theorem coded_read : (cs : List CodedArg) → (x : Codes cs) →
    ∀ b ∈ codedAreas s cs x, b.written ≠ true
  | [], _, _, m => absurd m List.not_mem_nil
  | _ :: cs, x, b, m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact Bool.noConfusion
    · exact coded_read cs x.2 b m

theorem var_grants : (vs : List Variable) → (x : Before vs) → VariablesGiven base E s vs x →
    ∀ b ∈ variableAreas base vs, b.written = true → Access.WriteGrant E s b.start b.size
  | [], _, _, _, m, _ => absurd m List.not_mem_nil
  | v :: vs, x, g, b, m, w => by
    rcases List.mem_cons.1 m with rfl | m
    · exact g.1.write w
    · exact var_grants vs x.2 g.2 b m w

theorem errno_grant {e : Bool} {x : Errno e} (g : ErrnoGiven own hist E s e x) (h : e = true) :
    Access.WriteGrant E s own.errno 4 ∧ ∀ q, bytes own.errno 4 q → own.bytes hist q := by
  subst e
  exact ⟨g.2.2.2.2.2.1, fun q ⟨i,hi,eq⟩ => eq.symm ▸ g.2.2.2.1 i hi⟩

theorem target_grant {m : d.Input} (g : d.Finds base own hist E s m) {q : BitVec 64}
    (h : Target d base own s m q) :
    ∃ p n, Access.WriteGrant E s p n ∧ bytes p n q := by
  rcases h with ⟨b,mem,w,hq⟩ | ⟨e,hq⟩
  · have pos : 0 < b.size := by obtain ⟨i,hi,_⟩ := hq; omega
    refine ⟨_,_,?_,hq⟩
    simp only [Described.areas, List.mem_append] at mem
    rcases mem with ((m1|m1)|m1)|m1
    · exact block_grants _ _ g.1 _ m1 w pos
    · exact array_grants _ _ _ (supplies_some g.2.1) _ m1 w pos
    · exact (coded_read _ _ _ m1 w).elim
    · exact var_grants _ _ g.2.2.2.1 _ m1 w
  · exact ⟨_,_,(errno_grant g.2.2.2.2.1 e).1,hq⟩

theorem target_access {m : d.Input} (g : d.Finds base own hist E s m) {q : BitVec 64}
    (h : Target d base own s m q) : Untagged q ∧ StoreAccess s q 1 ∧
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) q ∧
      CertiFFI.Card.Rules.Release.Export.KitMem.TagClosed E.writes q := by
  obtain ⟨p,n,gr,j,hj,rfl⟩ := target_grant g h
  exact ⟨low_byte gr.low ⟨j,hj,rfl⟩, gr.byte j hj, gr.normal j hj, gr.inW _ ⟨j,hj,rfl⟩⟩

/- Transfer to any other input of the same call and to any agreeing byte view. -/
theorem blocks_after_fixed : (bs : List Block) → {x x' : Ins bs} → (y : Outs bs) →
    SameBlocks bs x x' → BlocksAfter s V bs x y → BlocksAfter s V bs x' y
  | [], _, _, _, _, _ => trivial
  | b :: bs, x, x', y, same, h => by
    refine ⟨?_, blocks_after_fixed bs y.2 same.2 h.2⟩
    have eq : (OrNull.option b.null x.1).isSome = (OrNull.option b.null x'.1).isSome := by
      have a := same.1
      split at a
      · rw [a]
      · exact a
    have a := h.1
    cases e : OrNull.option b.null x.1 <;> cases f : OrNull.option b.null x'.1 <;>
      simp only [e, f, Option.isSome_some, Option.isSome_none] at eq a ⊢ <;> first | cases eq | exact a
    all_goals cases t : Back.option b.use b.null y.1 <;> rw [t] at a <;> exact a

theorem arrays_after_fixed : (as_ : List ArrayArg) → {x x' : Rows as_} → (z : Results as_) →
    SameArrays as_ x x' → ArraysAfter s V as_ x z → ArraysAfter s V as_ x' z
  | [], _, _, _, _, _ => trivial
  | a :: more, x, x', z, same, h => by
    refine ⟨?_, arrays_after_fixed more z.2 same.2 h.2⟩
    have eq : x.1.length = x'.1.length := by
      have r := same.1
      split at r
      · rw [r]
      · exact r
    rw [← eq]
    exact h.1

theorem errno_on {e : Bool} {x : Errno e} (h : Errno.Holds V own.errno e x)
    (same : ∀ q, ErrByte own e q → U q = V q) : Errno.Holds U own.errno e x := by
  cases e with
  | false => trivial
  | true => exact fun j hj => (same _ ⟨rfl,j,hj,rfl⟩).trans (h j hj)

theorem left_on (ok : Checked H a d) {m : d.Input} {out : d.Output}
    (h : out.left.Holds base own.errno s V m)
    (same : ∀ q, Target d base own s m q → U q = V q) :
    out.left.Holds base own.errno s U m := by
  refine ⟨BlocksAfter.onAreas _ _ _ (fun b mb => (ok.blocks b mb).1) ?_ h.1,
    ArraysAfter.onAreas _ _ _ ok.arrays ?_ h.2.1, vars_on _ _ ok.vars ?_ h.2.2.1,
    errno_on h.2.2.2.1 (fun q e => same q (.inr e)), trivial, trivial⟩
  all_goals
    intro b mem w q hq
    apply same q
    refine .inl ⟨b, ?_, w, hq⟩
    simp only [Described.areas, List.mem_append]
    first | exact .inl (.inl (.inl mem)) | exact .inl (.inl (.inr mem)) | exact .inr mem

theorem left_fixed {m m' : d.Input} {out : d.Output} (b : SameBlocks d.blocks m.blocks m'.blocks)
    (r : SameArrays d.arrays m.arrays m'.arrays) (h : out.left.Holds base own.errno s V m) :
    out.left.Holds base own.errno s V m' :=
  ⟨blocks_after_fixed _ _ b h.1, arrays_after_fixed _ _ r h.2.1, h.2.2.1, h.2.2.2.1, trivial, trivial⟩

def AvoidsOwn (own : Own) (hist : History) (l : List Area) : Prop :=
  ∀ b ∈ l, ∀ q, bytes b.start b.size q → ¬ own.bytes hist q

/-- Memory in plain addresses. The only write beyond the ordinary areas is to
the four bytes of errno, when the description gives it a value. -/
theorem write_memory (ok : Checked H a d) (member : a ∈ H.assumed) (said : a.says = .described d)
    {m : d.Input} (g : d.Finds base own hist E s m) (apart : ApartAll [] (d.areas base s m))
    (away : H.library = true → AvoidsOwn own hist (d.areas base s m))
    (out : d.Output) (nulls : KeepsNull d.blocks m.blocks out.left.blocks)
    (valid : KeepsValid d.blocks m.blocks out.left.blocks)
    (len : KeepsLength d.arrays m.arrays out.left.arrays) :
    ∃ W, out.left.Holds base own.errno s W m ∧
      (∀ q, ¬ Target d base own s m q → W q = memory s q) ∧
      ∀ q, W q = memory s q ∨ (W q).isSome = true := by
  classical
  unfold Described.areas at apart
  have ab := apart_left (apart_left apart)
  obtain ⟨B, bh, bf, bt⟩ := blocks_write s d.blocks m.blocks out.left.blocks ok.blocks
    (separate_of _ _ _ (apart_left ab)) nulls valid
  obtain ⟨A, ah, af, atot⟩ := arrays_write s 0 d.arrays m.arrays out.left.arrays ok.arrays
    (supplies_some g.2.1) (apart_right ab) len B
  obtain ⟨X, xh, xf, xt⟩ := vars_write base s d.vars out.left.vars ok.vars (apart_right apart)
  let V : Bytes := fun q => if InWrite (variableAreas base d.vars) q then X q else A q
  obtain ⟨W, eh, ef, et⟩ := errno_write own V d.errno out.left.errno
  have off : ∀ b ∈ d.areas base s m, ∀ q, bytes b.start b.size q → W q = V q := by
    intro b mb q hq
    apply ef q
    rintro ⟨e,he⟩
    exact away (library_of member said (ok.errno e)) b mb q hq ((errno_grant g.2.2.2.2.1 e).2 q he)
  have first : ∀ b ∈ areas s d.blocks m.blocks ++ arrayAreas s d.arrays m.arrays,
      b.written = true → ∀ q, bytes b.start b.size q → W q = A q := by
    intro b mb w q hq
    have mem := List.mem_append_left (codedAreas s d.coded m.coded) mb
    rw [off b (List.mem_append_left _ mem) q hq]
    apply ite_eq_right
    rintro ⟨c,mc,_,hc⟩
    exact apart_across apart mem mc w hq hc
  refine ⟨W, ⟨BlocksAfter.onAreas _ _ _ (fun b mb => (ok.blocks b mb).1) ?_ bh,
    ArraysAfter.onAreas _ _ _ ok.arrays (fun b mb => first b (List.mem_append_right _ mb)) ah,
    vars_on _ _ ok.vars ?_ xh, eh, trivial, trivial⟩, ?_, ?_⟩
  · intro b mb w q hq
    exact (first b (List.mem_append_left _ mb) w q hq).trans
      (af q fun c mc _ => apart_across ab mb mc w hq)
  · intro b mb w q hq
    exact (off b (List.mem_append_right _ mb) q hq).trans (ite_eq_left ⟨b,mb,w,hq⟩)
  · intro q no
    rw [ef q (fun e => no (.inr e))]
    have nv : ¬ InWrite (variableAreas base d.vars) q := fun ⟨b,mb,h⟩ => no (.inl ⟨b,List.mem_append_right _ mb,h⟩)
    dsimp [V]
    rw [ite_eq_right nv]
    refine (af q fun b mb w hq => no (.inl ⟨b,?_,w,hq⟩)).trans (bf q fun b mb w hq => no (.inl ⟨b,?_,w,hq⟩))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mb))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ mb))
  · intro q
    by_cases e : ErrByte own d.errno q
    · exact .inr (et q e)
    rw [ef q e]
    dsimp [V]
    split
    · exact xt q
    · rcases atot q with eq | h
      · rw [eq]; exact bt q
      · exact .inr h

/- `fill` need not come with a read grant. A strict gap, unlike a field,
must keep its old Option byte. Fill any other absent target byte with zero. -/
def StrictGap (s : State) (bs : List Block) (q : BitVec 64) : Prop :=
  ∃ b ∈ bs, b.use = .fill ∧ b.base s ≠ 0 ∧ b.loose = false ∧
    ∃ j < b.size, ¬ inPart b.parts j ∧ q = b.base s + BitVec.ofNat 64 j

theorem strict_gap_kept {q : BitVec 64} : (bs : List Block) → {x : Ins bs} → {y : Outs bs} →
    All E s bs x → BlocksAfter s V bs x y → StrictGap s bs q →
    InWrite (areas s bs x) q ∧ V q = memory s q
  | [], _, _, _, _, ⟨_,m,_⟩ => absurd m List.not_mem_nil
  | b :: bs, x, y, g, h, gap => by
    obtain ⟨c,mc,f,n,l,j,hj,miss,rfl⟩ := gap
    rcases List.mem_cons.1 mc with rfl | m
    · have a := g.1
      have r := h.1
      cases e : OrNull.option c.null x.1 with
      | none =>
        rw [e] at a
        exact (n (absent_zero _ _ a)).elim
      | some z =>
        rw [e] at r
        refine ⟨⟨_,List.mem_cons_self,by simp [Use.writes, f],j,by simpa [e] using hj,rfl⟩,?_⟩
        cases k : Back.option c.use c.null y.1 with
        | none =>
          rw [k] at r
          simp [f] at r
        | some w =>
          rw [k] at r
          exact r.2.2 l j hj miss
    · obtain ⟨⟨a,ma,hit⟩,eq⟩ := strict_gap_kept bs g.2 h.2 ⟨c,m,f,n,l,j,hj,miss,rfl⟩
      exact ⟨⟨a,List.mem_cons_of_mem _ ma,hit⟩,eq⟩

def ExtendsBytes (V U : Bytes) := ∀ q, (V q).isSome = true → U q = V q

theorem fields_extend (more : ExtendsBytes V U) : (ps : List Part) → {y : Contents ps} →
    Memory.Holds V base ps y → Memory.Holds U base ps y
  | [], _, _ => trivial
  | _ :: ps, _, h => ⟨fun i hi j hj => (more _ (by rw [h.1 i hi j hj]; rfl)).trans (h.1 i hi j hj),
      fields_extend more ps h.2⟩

theorem blocks_extend (more : ExtendsBytes V U) : (bs : List Block) → {x : Ins bs} → {y : Outs bs} →
    (∀ b ∈ bs, b.use ≠ .scratch) → All E s bs x → BlocksAfter s V bs x y →
    (∀ q, StrictGap s bs q → U q = V q) → BlocksAfter s U bs x y
  | [], _, _, _, _, _, _ => trivial
  | b :: bs, x, y, ok, g, h, same => by
    refine ⟨?_, blocks_extend more bs (fun c m => ok c (List.mem_cons_of_mem _ m)) g.2 h.2
      (fun q ⟨c,m,u⟩ => same q ⟨c,List.mem_cons_of_mem _ m,u⟩)⟩
    have r := h.1
    have a := g.1
    cases e : OrNull.option b.null x.1 <;> cases f : Back.option b.use b.null y.1 <;>
      simp only [e,f] at r a ⊢ <;> try exact r
    refine ⟨fields_extend more _ r.1, r.2.1, fun l j hj gap => Eq.trans ?_ (r.2.2 l j hj gap)⟩
    by_cases fill : b.use = .fill
    · exact same _ ⟨b,List.mem_cons_self,fill,a.some,l,j,hj,gap,rfl⟩
    · have ns := ok b List.mem_cons_self
      have read : b.use = .read ∨ b.use = .update := by
        cases k : b.use
        · exact .inl rfl
        · exact .inr rfl
        · exact (fill k).elim
        · exact (ns k).elim
      apply more
      rw [r.2.2 l j hj gap]
      exact (a.read read).1.present j hj

theorem arrays_extend (more : ExtendsBytes V U) : (as_ : List ArrayArg) → {x : Rows as_} → {z : Results as_} →
    ArraysAfter s V as_ x z → ArraysAfter s U as_ x z
  | [], _, _, _ => trivial
  | a :: as_, x, z, h => by
    refine ⟨?_, arrays_extend more as_ h.2⟩
    have r := h.1
    split
    · next w e =>
      rw [e] at r
      exact ⟨r.1, fun i hi j hj => (more _ (by rw [r.2 i hi j hj]; rfl)).trans (r.2 i hi j hj)⟩
    · trivial

theorem vars_extend (more : ExtendsBytes V U) : (vs : List Variable) → {x : Before vs} → {y : After vs} →
    VariablesGiven base E s vs x → VariablesAfter base s V vs y → VariablesAfter base s U vs y
  | [], _, _, _, _ => trivial
  | v :: vs, _, y, g, h => by
    refine ⟨?_, vars_extend more vs g.2 h.2⟩
    have r := h.1
    split
    · next z e =>
      rw [e] at r
      refine ⟨fields_extend more _ r.1, fun j hj n => Eq.trans (more _ ?_) (r.2 j hj n)⟩
      rw [r.2 j hj n]
      exact g.1.read.1.present j hj
    · trivial

theorem errno_extend (more : ExtendsBytes V U) {e : Bool} {x : Errno e}
    (h : Errno.Holds V base e x) : Errno.Holds U base e x := by
  cases e with
  | false => trivial
  | true => exact fun j hj => (more _ (by rw [h j hj]; rfl)).trans (h j hj)

/-- Every targeted byte can be made present exactly when no strict gap
of a fill block is initially absent. No read requirement is added to Owes. -/
theorem complete_view (ok : Checked H a d) {m : d.Input} (g : d.Finds base own hist E s m)
    {out : d.Output} (h : out.left.Holds base own.errno s V m)
    (far : ∀ q, ¬ Target d base own s m q → V q = memory s q)
    (tot : ∀ q, V q = memory s q ∨ (V q).isSome = true) :
    ∃ W, out.left.Holds base own.errno s W m ∧
      (∀ q, ¬ Target d base own s m q → W q = memory s q) ∧
      ∀ q, Target d base own s m q →
        ((W q).isSome = true ↔ (StrictGap s d.blocks q → (memory s q).isSome = true)) := by
  classical
  let W : Bytes := fun q => if Target d base own s m q ∧ ¬StrictGap s d.blocks q then some ((V q).getD 0) else V q
  have ext : ExtendsBytes V W := by
    intro q k
    dsimp [W]
    split
    · cases eq : V q <;> simp [eq] at k ⊢
    · rfl
  have gaps : ∀ q, StrictGap s d.blocks q → W q = V q :=
    fun q j => ite_eq_right (fun u => u.2 j)
  refine ⟨W, ⟨blocks_extend ext _ (fun b mb => (ok.blocks b mb).2.2) g.1 h.1 gaps,
    arrays_extend ext _ h.2.1, vars_extend ext _ g.2.2.2.1 h.2.2.1, errno_extend ext h.2.2.2.1,
    trivial, trivial⟩, fun q no => (ite_eq_right (fun u => no u.1)).trans (far q no), fun q hit => ?_⟩
  by_cases gap : StrictGap s d.blocks q
  · rw [gaps q gap]
    constructor
    · intro some_ _
      rw [← (strict_gap_kept _ g.1 h.1 gap).2]
      exact some_
    · intro old
      rcases tot q with e | e
      · rw [e]; exact old gap
      · exact e
  · simp [W, hit, gap]

open IsaWitness.Release.Export.KitMem (untag)

theorem plain_untag {q : BitVec 64} (h : Untagged q) : untag q = q := by
  apply BitVec.eq_of_toNat_eq
  unfold untag
  rw [BitVec.toNat_and]
  change q.toNat &&& (2^56 - 1) = q.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod]
  unfold Untagged at h
  exact Nat.mod_eq_of_lt (by omega)

/-- A view indexed by canonical addresses. This convention makes the value
independent of the tag, even when hardware lookup of a tagged address fails. -/
def byAddress (V : Bytes) : Bytes := fun q => V (untag q)

theorem byAddress_tag (V : Bytes) {p q : BitVec 64} (h : TagEq p q) :
    byAddress V p = byAddress V q := congrArg V h

theorem byAddress_plain (V : Bytes) {q : BitVec 64} (h : Untagged q) :
    byAddress V q = V q := congrArg V (plain_untag h)

structure View (H : Header) (d : Described) (base : BitVec 64) (own : Own) (hist : History)
    (s : State) (m : d.Input) (W : Bytes) : Prop where
  tags : ∀ p q, TagEq p q → W p = W q
  outside : ∀ q, ¬ Target d base own s m (untag q) → W q = memory s (untag q)
  plain : ∀ q, Untagged q → ¬ Target d base own s m q → W q = memory s q
  present : ∀ q, Target d base own s m q →
    ((W q).isSome = true ↔ (StrictGap s d.blocks q → (memory s q).isSome = true))
  library : H.library = true → ∀ q, Untagged q → own.bytes hist q → ¬ ErrByte own d.errno q → W q = memory s q
  changed : ∀ q, Untagged q → W q ≠ memory s q → Target d base own s m q ∧ (W q).isSome = true

theorem canonical_view {m : d.Input} (g : d.Finds base own hist E s m)
    (away : H.library = true → AvoidsOwn own hist (d.areas base s m))
    (far : ∀ q, ¬ Target d base own s m q → V q = memory s q)
    (tot : ∀ q, Target d base own s m q →
      ((V q).isSome = true ↔ (StrictGap s d.blocks q → (memory s q).isSome = true)))
    {out : d.Output} (h : out.left.Holds base own.errno s V m) : View H d base own hist s m (byAddress V) := by
  refine ⟨fun _ _ e => byAddress_tag V e, fun q => far (untag q),
    fun q low no => (byAddress_plain V low).trans (far q no), fun q hit => ?_, ?_, ?_⟩
  · rw [byAddress_plain V (target_access g hit).1]
    exact tot q hit
  · intro lib q low mine no
    rw [byAddress_plain V low]
    apply far
    rintro (⟨b,m,_,hq⟩|e)
    · exact away lib b m q hq mine
    · exact no e
  · intro q low diff
    rw [byAddress_plain V low] at diff ⊢
    have hit : Target d base own s m q := Classical.byContradiction fun no => diff (far q no)
    exact ⟨hit, (tot q hit).2 fun gap => (diff (strict_gap_kept _ g.1 h.1 gap).2).elim⟩

theorem same_block_areas (s : State) : (bs : List Block) → {x y : Ins bs} → SameBlocks bs x y →
    areas s bs x = areas s bs y
  | [], _, _, _ => rfl
  | b :: bs, x, y, h => by
    have eq : (OrNull.option b.null x.1).isSome = (OrNull.option b.null y.1).isSome := by
      have r := h.1
      split at r
      · rw [r]
      · exact r
    rw [areas, areas, eq, same_block_areas s bs h.2]

theorem same_array_areas (s : State) : (as_ : List ArrayArg) → {x y : Rows as_} → SameArrays as_ x y →
    arrayAreas s as_ x = arrayAreas s as_ y
  | [], _, _, _ => rfl
  | a :: more, x, y, h => by
    have eq : x.1.length = y.1.length := by
      have r := h.1
      split at r
      · rw [r]
      · exact r
    rw [arrayAreas, arrayAreas, eq, same_array_areas s more h.2]

theorem same_areas (sound : Assumption.sound H a = true) (said : a.says = .described d)
    (fair : Says.Fair (.described d) value) {m m' : d.Input}
    (g : d.Finds base own hist E s m) (h : d.Finds base own hist E' s m') :
    d.areas base s m = d.areas base s m' := by
  obtain ⟨b,ar,_,_,c,_⟩ := finds_fixed sound said fair g h
  unfold Described.areas
  rw [same_block_areas s _ b, same_array_areas s _ ar, c]

/-- The same registers and the same memory work for every input witness.
The final implication needs equality only on targeted bytes. -/
structure Written (H : Header) (a : Assumption) (d : Described) (value : d.Model)
    (base : BitVec 64) (own : Own) (hist : History) (s : State) (m : d.Input) (out : d.Output)
    (g : GPR) (z : BitVec 64) (W : Bytes) : Prop where
  view : View H d base own hist s m W
  saved : ∀ i (hi : i < 31), 18 ≤ i → g[i] = s.regs.gpr[i]
  keeps : ∀ i ∈ a.keeps, ∀ hi : i < 31, g[i] = s.regs.gpr[i]
  float : ∀ t : State, t.regs._Z[0].extractLsb' 0 64 = z → FloatResult.Holds t d.float out.float
  gives : ∀ E' m', d.Finds base own hist E' s m' →
    value (seen d.floats s) m' out ∧ d.answer.Holds s g out.result (lengths d.arrays m'.arrays) ∧
    out.left.Holds base own.errno s W m' ∧
    ∀ U, (∀ q, Target d base own s m q → U q = W q) → out.left.Holds base own.errno s U m'

/-- One output, chosen by the user of the theorem. Owes may be witnessed by
a different input from m. The proof also works for arbitrary outside modes. -/
theorem written (member : a ∈ H.assumed) (sound : Assumption.sound H a = true) (said : a.says = .described d)
    (fair : Says.Fair (.described d) value)
    (owes : (d.contract value H.library base own hist).Owes a.room E s)
    {m : d.Input} (finds : d.Finds base own hist E s m) {out : d.Output}
    (allowed : value (seen d.floats s) m out) :
    ∃ g z W, Written H a d value base own hist s m out g z W := by
  have ok := checked sound said
  obtain ⟨_,_,m₀,h,apart,away⟩ := owes
  have eq := same_areas sound said fair h finds
  rw [eq] at apart away
  have off : H.library = true → AvoidsOwn own hist (d.areas base s m) :=
    fun lib b mb => away lib b (List.mem_cons_of_mem _ mb)
  obtain ⟨nulls,valid,len⟩ := (fair.2.1 _ m finds.2.2.2.2.2).2 out allowed
  obtain ⟨B,bh,bf,bt⟩ := write_memory ok member said finds (apart_tail apart) off out nulls valid len
  obtain ⟨V,vh,vf,vt⟩ := complete_view ok finds (out := out) bh bf bt
  have view := canonical_view finds off vf vt (out := out) vh
  have left := left_on ok (out := out) vh (U := byAddress V) (fun _ hit => byAddress_plain V (target_access finds hit).1)
  obtain ⟨g,fg,ag⟩ := write_answer s _ ok.tell ok.answer out.result s.regs.gpr
  obtain ⟨z,hz⟩ := write_float _ ok.float out.float
  refine ⟨g,z,byAddress V,view,fun i hi le => fg i hi ?_,
    fun i mi hi => fg i hi (ok.keeps i mi), hz, ?_⟩
  · intro m
    have := (register_slice _ ok.tell ok.answer i m).1
    omega
  · intro F m' h'
    obtain ⟨b,ar,_,_,_,e⟩ := finds_fixed sound said fair finds h'
    refine ⟨e ▸ allowed, ag g (fun _ _ _ => rfl) _, left_fixed (out := out) b ar left, fun U same =>
      left_fixed (out := out) b ar (left_on ok (out := out) left same)⟩

open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)

/-- Interface to the state construction. Only changed plain bytes need stores.
A state realizing these registers and plain bytes satisfies the full Gives. -/
structure QuietView (c : Library.Contract) (E : Env) (s : State) (g : GPR) (z : BitVec 64) (W : Bytes) : Prop where
  saved : ∀ i (hi : i < 31), 18 ≤ i → g[i] = s.regs.gpr[i]
  tags : ∀ p q, TagEq p q → W p = W q
  same : ∀ q, Untagged q → ¬ c.Changes s q → W q = memory s q
  change : ∀ q, Untagged q → W q ≠ memory s q →
    (W q).isSome = true ∧ StoreAccess s q 1 ∧ NormalLeaf (seeReset s) q ∧ TagClosed E.writes q
  gives : ∀ t : State, t.regs.gpr = g → t.regs._Z[0].extractLsb' 0 64 = z → t.regs.FPCR = s.regs.FPCR →
    (Simd.Enabled s → Simd.Enabled t) → ThreadSame s t → (∀ q, Untagged q → memory t q = W q) → Walks (seeReset s) (seeReset t) → c.Gives s t

theorem vector_control {t : State} (same : t.regs.FPCR = s.regs.FPCR)
    (en : Simd.Enabled s → Simd.Enabled t) (w : Vectors) :
    match w with | .kept => True | v => (Simd.Enabled s → Simd.Enabled t) ∧ (v.Control s → v.Control t) := by
  cases w with
  | kept => trivial
  | used => exact ⟨en, id⟩
  | float => exact ⟨en, fun h => same.trans h⟩

theorem dealing_fair {may : List Place} {x : d.Dealing}
    (fair : Says.Fair (.dealing d may) x) :
    Says.Fair (.described d) (fun c m y => ∃ l, x c m y l) := by
  refine ⟨fair.1, ?_, ?_⟩
  · intro c m ok
    obtain ⟨⟨y,l,h,_⟩,all⟩ := fair.2.1 c m ok
    refine ⟨⟨y,l,h⟩, ?_⟩
    rintro z ⟨r,hr⟩
    obtain ⟨n,v,len,_⟩ := all z r hr
    exact ⟨n,v,len⟩
  · intro c c' m m' a b e f g i j
    obtain ⟨eq,ok⟩ := fair.2.2 c c' m m' a b e f g i j
    exact ⟨by funext y; dsimp; rw [eq],ok⟩

def NoNew (w : Says) (r : Dealt) : Prop :=
  r.new = [] ∧ match w with | .dealing .. => True | _ => r = .none

/-- For a function that comes back (`stays`): there is an answer without a new block. -/
theorem dealing_views {may : List Place} {x : d.Dealing}
    (member : a ∈ H.assumed) (sound : Assumption.sound H a = true)
    (said : a.says = .dealing d may) (fair : Says.Fair (.dealing d may) x)
    (due : (d.dealing x may H.library base own hist).Owes a.room E s) (stays : d.mayEnd = false) :
    ∃ g z W r, NoNew (.dealing d may) r ∧
      QuietView ({ a with says := .dealing d may }.contract x H.caller base own hist) E s g z W ∧
      (∀ t : State, t.regs.gpr = g → t.regs._Z[0].extractLsb' 0 64 = z →
        (∀ q, Untagged q → memory t q = W q) → d.Deals x base own hist s t r) ∧
      ∀ p ∈ may, ∀ q, own.Block hist (p.address s) q → Untagged q → ¬ ErrByte own d.errno q → W q = memory s q := by
  let b : Assumption := {a with outside := .quiet, says := .described d}
  let K : Header := {H with assumed := b :: H.assumed}
  have lib : K.library = H.library := by
    have e : d.library = true → H.library = true := by
      intro hd
      exact List.any_eq_true.mpr ⟨a,member,by rw [said]; exact hd⟩
    change (b.says.library? || H.library) = H.library
    change (d.library || H.library) = H.library
    cases h : d.library with
    | false => rfl
    | true => rw [e h]; rfl
  have good : Assumption.sound K b = true := by
    unfold Assumption.sound at sound
    rw [said] at sound
    simp only [Bool.and_eq_true] at sound
    simp only [Assumption.sound, K, b, Assumption.everywhere, Says.results,
      Bool.and_eq_true, beq_self_eq_true, Bool.true_or, true_and]
    exact ⟨⟨sound.1.1,by simp [Says.mayEnd, stays]⟩,
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sound.2.1.1.1.1.1.1.1.1.1.1.2, sound.2.1.1.1.1.1.1.1.1.1.2⟩, sound.2.1.1.1.1.1.1.1.1.2⟩, sound.2.1.1.1.1.1.1.1.2⟩, sound.2.1.1.1.1.1.1.2⟩, sound.2.1.1.1.1.1.2⟩, sound.2.1.1.1.1.2⟩, sound.2.1.1.1.2⟩, sound.2.1.1.2⟩, sound.2.1.2⟩, sound.2.2⟩⟩
  let f : d.Model := fun c m y => ∃ l, x c m y l
  have owes : (d.contract f K.library base own hist).Owes b.room E s := by
    rw [lib]; exact due.1
  have proj : Says.Fair (.described d) f := dealing_fair fair
  have bs : b.says = .described d := rfl
  obtain ⟨m,finds,_⟩ := owes.2.2
  obtain ⟨out,gone,allowed,empty⟩ := (fair.2.1 _ m finds.2.2.2.2.2).1
  have empty : out.fresh = [] := by rw [stays] at empty; exact empty
  obtain ⟨g,z,W,h⟩ := written (value := f) (out := out) List.mem_cons_self good bs proj owes finds ⟨gone,allowed⟩
  have deals : ∀ t : State, t.regs.gpr = g → t.regs._Z[0].extractLsb' 0 64 = z →
      (∀ q, Untagged q → memory t q = W q) → d.Deals x base own hist s t ⟨[],gone⟩ := by
    intro t rg rz eq F m' h'
    obtain ⟨bl,ar,v,e,c,_⟩ := finds_fixed good bs proj finds h'
    have same := (fair.2.2 (seen d.floats s) (seen d.floats s) m m' (d.same_self _) rfl bl ar v e c).1
    obtain ⟨_,r,_,left⟩ := h.gives F m' h'
    refine ⟨out,by rw [← same]; exact allowed,by simp [empty],by simp [empty],
      rg.symm ▸ r,h.float t rz,left _ (fun q hit => eq q (target_access finds hit).1)⟩
  refine ⟨g,z,W,⟨[],gone⟩,⟨rfl,trivial⟩,⟨h.saved,h.view.tags,?_,?_,?_⟩,deals,?_⟩
  · intro q low no
    apply h.view.plain q low
    rintro (hit|⟨e,hq⟩)
    · exact no (.inl (.inr ⟨E,m,finds,hit⟩))
    · exact no (.inl (.inl ⟨(checked good bs).errno e, (errno_grant finds.2.2.2.2.1 e).2 q hq⟩))
  · intro q low diff
    obtain ⟨hit,there⟩ := h.view.changed q low diff
    exact ⟨there,(target_access finds hit).2⟩
  · intro t rg rz fp en th eq walk
    refine ⟨⟨fun hf => fp.trans (owes.2.1 hf), ?_⟩, ?_, PagesStay.of_walks walk (th.stays _ (vector_control fp en H.vectors))⟩
    · intro F m' h'
      obtain ⟨y,ok,_,_,regs,fl,left⟩ := deals t rg rz eq F m' h'
      exact ⟨y,⟨gone,ok⟩,regs,fl,left⟩
    · intro i mi hi
      rw [rg]
      exact h.keeps i mi hi
  · intro p mp q block low ne
    apply h.view.plain q low
    rintro (⟨u,mu,w,hit⟩|err)
    · exact due.2 m finds u mu w q hit p mp block
    · exact ne err

theorem quiet_views_record (H : Header) (a : Assumption) (model : a.says.Model)
    (base : BitVec 64) (own : Own) (E : Env) (s : State)
    (member : a ∈ H.assumed)
    (sound : Assumption.sound H a = true) (desc : a.says.described? = true)
    (fair : a.says.Fair model)
    (owes : (a.contract model H.caller base own hist).Owes a.room E s) (stays : a.says.mayEnd = false) :
    ∃ g z W r, NoNew a.says r ∧ (∀ t : State, t.regs.gpr = g → t.regs._Z[0].extractLsb' 0 64 = z →
      (∀ q, Untagged q → memory t q = W q) → a.says.Fits base own hist s t r model) ∧
      QuietView (a.contract model H.caller base own hist) E s g z W := by
  obtain ⟨entry,room,calls,jumps,inner,keeps,o,w,lends⟩ := a
  cases w with
  | library => cases desc
  | dealing d may =>
    obtain ⟨g,z,W,r,n,v,f,_⟩ := dealing_views (x := model) member sound rfl fair owes.1 stays
    exact ⟨g,z,W,r,n,f,v⟩
  | described d =>
    let a : Assumption := ⟨entry,room,calls,jumps,inner,keeps,o,.described d,lends⟩
    have said : a.says = .described d := rfl
    have due : (d.contract model H.library base own hist).Owes room E s := owes.1
    obtain ⟨m,finds,_⟩ := due.2.2
    obtain ⟨out,allowed⟩ := (fair.2.1 _ m finds.2.2.2.2.2).1
    obtain ⟨g,z,W,h⟩ := written (value := model) member sound said fair due finds allowed
    refine ⟨g,z,W,.none,⟨rfl,rfl⟩,fun _ _ _ _ => trivial,h.saved,h.view.tags,?_,?_,?_⟩
    · intro q low no
      apply h.view.plain q low
      rintro (hit|⟨e,hq⟩)
      · exact no (.inl (.inr ⟨E,m,finds,hit⟩))
      · exact no (.inl (.inl ⟨(checked sound said).errno e, (errno_grant finds.2.2.2.2.1 e).2 q hq⟩))
    · intro q low diff
      obtain ⟨hit,there⟩ := h.view.changed q low diff
      exact ⟨there,(target_access finds hit).2⟩
    · intro t rg rz fp en th eq walk
      refine ⟨⟨fun hf => fp.trans (due.2.1 hf), ?_⟩, ?_, PagesStay.of_walks walk (th.stays _ (vector_control fp en H.vectors))⟩
      · intro F m' h'
        obtain ⟨v,r,_,left⟩ := h.gives F m' h'
        exact ⟨out,v,rg.symm ▸ r,h.float t rz,left _ (fun q hit => eq q (target_access finds hit).1)⟩
      · intro i mi hi
        rw [rg]
        exact h.keeps i mi hi

theorem quiet_views (H : Header) (a : Assumption) (model : a.says.Model)
    (base : BitVec 64) (own : Own) (E : Env) (s : State)
    (member : a ∈ H.assumed)
    (sound : Assumption.sound H a = true) (desc : a.says.described? = true)
    (fair : a.says.Fair model)
    (owes : (a.contract model H.caller base own hist).Owes a.room E s) (stays : a.says.mayEnd = false) :
    ∃ g z W, QuietView (a.contract model H.caller base own hist) E s g z W := by
  obtain ⟨g,z,W,_,_,_,v⟩ := quiet_views_record H a model base own E s member sound desc fair owes stays
  exact ⟨g,z,W,v⟩

/- Exact boundaries of the stronger, informal frame requirements. -/

/-- A missing strict gap prevents *every* proposed view from being present
throughout the written areas. Conversely its absence is the only obstruction. -/
theorem written_total_iff (member : a ∈ H.assumed) (sound : Assumption.sound H a = true)
    (said : a.says = .described d) (fair : Says.Fair (.described d) value)
    (owes : (d.contract value H.library base own hist).Owes a.room E s)
    {m : d.Input} (finds : d.Finds base own hist E s m) {out : d.Output}
    (allowed : value (seen d.floats s) m out) :
    (∃ g z W, Written H a d value base own hist s m out g z W ∧
      ∀ q, Target d base own s m q → (W q).isSome = true) ↔
    ∀ q, StrictGap s d.blocks q → (memory s q).isSome = true := by
  constructor
  · rintro ⟨g,z,W,h,full⟩ q gap
    have left := (h.gives E m finds).2.2.1
    obtain ⟨⟨b,mb,w⟩,eq⟩ := strict_gap_kept _ finds.1 left.1 gap
    rw [← eq]
    exact full q (.inl ⟨b,List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ mb)),w⟩)
  · intro present
    obtain ⟨g,z,W,h⟩ := written member sound said fair owes finds allowed
    exact ⟨g,z,W,h,fun q hit => (h.view.present q hit).2 (present q)⟩

/-- Described.areas never includes a separate errno entry. A literal frame
outside that list would freeze errno even for a description allowed to set it. -/
theorem literal_frame_freezes_errno (member : a ∈ H.assumed) (sound : Assumption.sound H a = true)
    (said : a.says = .described d) (fair : Says.Fair (.described d) value)
    (owes : (d.contract value H.library base own hist).Owes a.room E s)
    {m : d.Input} (finds : d.Finds base own hist E s m) {out : d.Output}
    (left : out.left.Holds base own.errno s V m)
    (frame : OthersUnchanged s (d.areas base s m) V) : out.left.errno = m.errno := by
  have eq : ∀ q, ErrByte own d.errno q → memory s q = V q := by
    rintro q ⟨e,hq⟩
    obtain ⟨m₀,f,_,away⟩ := owes.2.2
    rw [same_areas sound said fair f finds] at away
    have lib := library_of member said ((checked sound said).errno e)
    exact (frame q fun b mb _ h => away lib b (List.mem_cons_of_mem _ mb) q h
      ((errno_grant finds.2.2.2.2.1 e).2 q hq)).symm
  have both : ∀ e (x y : Errno e), Errno.Holds (memory s) own.errno e x → ErrnoGiven own hist E s e y → x = y := by
    intro e x y hx hy
    cases e with
    | false => rfl
    | true => exact word_one (n := 4) hx hy.2.2.2.2.2.2
  exact both _ _ _ (errno_on left.2.2.2.1 eq) finds.2.2.2.2.1

/-- The raw frame cannot ignore tagged copies. At any alias outside the
raw target set it would prescribe the entire tag class. -/
theorem literal_frame_at_alias {m : d.Input} {p q : BitVec 64}
    (tags : ∀ x y, TagEq x y → V x = V y)
    (frame : ∀ x, ¬ Target d base own s m x → V x = memory s x)
    (g : d.Finds base own hist E s m) (alias : TagEq p q) (high : ¬ Untagged q) :
    V p = memory s q :=
  (tags p q alias).trans (frame q fun hit => high (target_access g hit).1)

/-- With no library, Owes ignores the ownership predicate. In particular
one may mark every byte as owned without changing this premise. -/
theorem owes_ignores_owner {room : Nat} (off : d.errno = false) (other : Own)
    (owes : (d.contract value false base own hist).Owes room E s) :
    (d.contract value false base other hist).Owes room E s := by
  obtain ⟨i,f,m,⟨b,ar,c,v,e,l⟩,ap,_⟩ := owes
  have anyOwner : ∀ k (x : Errno k), k = false → ErrnoGiven other hist E s k x := by
    intro k x eq; subst k; trivial
  exact ⟨i,f,m,⟨b,ar,c,v,anyOwner _ _ off,l⟩,ap,by intro h; cases h⟩

/-- Apply a view to an already supplied return. No state is constructed here. -/
theorem QuietView.kept {c : Library.Contract} {g : GPR} {z : BitVec 64} {W : Bytes}
    (h : QuietView c E s g z W) {t : State} {how : How} {signs : Bool} {room : Nat}
    (returned : Library.Returned s.regs.gpr[30] s.regs.SP_EL0 t)
    (ready : how ≠ .last → At E s.regs.gpr[30] t)
    (walk : Walks (seeReset s) (seeReset t))
    (rg : t.regs.gpr = g) (rz : t.regs._Z[0].extractLsb' 0 64 = z)
    (fp : t.regs.FPCR = s.regs.FPCR) (en : Simd.Enabled s → Simd.Enabled t) (th : ThreadSame s t)
    (floats : Library.LowFloats s t) (key : how ≠ .last → signs = true → Pac.SameKey s t)
    (eq : ∀ q, Untagged q → memory t q = W q) :
    Kept .quiet signs how c E room s t own hist := by
  have saved : ∀ i (hi : i < 31), 19 ≤ i → i ≠ 30 → t.regs.gpr[i] = s.regs.gpr[i] := by
    intro i hi le _
    rw [rg]
    exact h.saved i hi (by omega)
  have same : ∀ q, Untagged q → ¬ c.Changes s q → ¬ Library.Stack room s q → memory t q = memory s q :=
    fun q low no _ => (eq q low).trans (h.same q low no)
  have gives := h.gives t rg rz fp en th eq walk
  cases how with
  | last => exact ⟨walk, saved, floats, same, gives⟩
  | call | inner =>
    exact ⟨⟨ready (by decide),walk,returned.2,saved,floats,same,gives⟩,key (by decide)⟩
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
