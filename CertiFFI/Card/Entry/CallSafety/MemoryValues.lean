/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.CompareValue
public import CertiFFI.Card.Entry.CallSafety.WorksWrite
public import CertiFFI.Card.Entry.CallSafety.Finish

/-! The memory of a function as a list of objects with values: structs, arrays, pointers that may be NULL. `Now` says what all of them hold at one
moment of the run and that nothing else has changed. A load reads from it, a store leads to the next `Now`. That objects lie apart, that the bytes are
mapped, and that the others keep their values is used here once, not in the proof of a function. These are rules for proofs of `Works`; the claim is `Works`. -/
@[expose] public noncomputable section
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt (SpanAt)
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open WriteGen (two_w_lo two_w_hi two_x_lo two_x_hi)
variable {E : Env} {s : State} {V U : Bytes} {T : List Area}

/-! ## 1. Objects -/
/-- One struct or one array with what it holds. `carry`: this depends on its own bytes only. -/
structure Obj where
  area : Area
  holds : Bytes → Prop
  carry : ∀ {V U : Bytes}, Versions.SameOn V U area.start area.size → holds V → holds U

/-- The bytes below the stack pointer that the caller lends. Nothing is said about what they hold. -/
def stackObj (s : State) (n : Nat) : Obj := ⟨⟨true, below s n, n⟩, fun _ => True, fun _ h => h⟩
def blockObj (s : State) (b : Block) (inside : Inside b.size b.parts) (y : Contents b.parts) : Obj :=
  ⟨⟨b.use.writes, b.base s, b.size⟩, fun V => BlockHolds s b V y, fun same old =>
    ⟨Holds.carry same b.parts y inside old.parts, fun tight j hj pad => (same j hj).trans (old.padding tight j hj pad)⟩⟩
/-- A struct whose pointer may be NULL: for `none` an object of 0 bytes. -/
def maybeObj (s : State) (b : Block) (inside : Inside b.size b.parts) : Option (Contents b.parts) → Obj
  | some y => blockObj s b inside y
  | none => ⟨⟨b.use.writes, b.base s, 0⟩, fun _ => True, fun _ h => h⟩
/-! For `simp` Lean makes helper theorems about `blockObj` and `maybeObj`, such as `blockObj.congr_simp`. It writes them into the first file that
needs them. If that is a `Memory.lean`, two such files hold the same name, and `check` refuses them together. The four theorems here use
them, so they stand in this file, and no `Memory.lean` gets them. -/
theorem blockObj_same (s : State) (b : Block) (inside : Inside b.size b.parts) {y z : Contents b.parts} (h : y = z) :
    blockObj s b inside y = blockObj s b inside z := blockObj.congr_simp s s rfl b inside y z h
theorem blockObj_area (s : State) (b : Block) (inside : Inside b.size b.parts) (y : Contents b.parts) :
    (blockObj s b inside y).area = ⟨b.use.writes, b.base s, b.size⟩ := by rw [blockObj.eq_1]
theorem maybeObj_same (s : State) (b : Block) (inside : Inside b.size b.parts) {y z : Option (Contents b.parts)} (h : y = z) :
    maybeObj s b inside y = maybeObj s b inside z := maybeObj.congr_simp s s rfl b inside y z h
theorem maybeObj_area (s : State) (b : Block) (inside : Inside b.size b.parts) (y : Option (Contents b.parts)) :
    (maybeObj s b inside y).area = ⟨b.use.writes, b.base s, if y.isSome then b.size else 0⟩ := by
  cases y with
  | none => rw [maybeObj.eq_2]; rfl
  | some z => rw [maybeObj.eq_1, blockObj_area]; rfl
theorem items_fit {size i k n : Nat} (hi : i + k ≤ n) : size * i + size * k ≤ size * n := by
  rw [← Nat.mul_add]; exact Nat.mul_le_mul_left size hi
/-- An array of `n` elements. `n` is fixed at the call. -/
def arrayObj (s : State) (a : ArrayArg) (n : Nat) (ys : List (BitVec (a.size * 8))) : Obj :=
  ⟨⟨a.use.writes, a.place.address s, a.size * n⟩, fun V => ArrayHolds s a V n ys, fun same old => by
    obtain ⟨len, words⟩ := old
    subst len
    exact ⟨rfl, fun i hi => (words i hi).carry (same.slice (a.size * i) a.size (by simpa using items_fit (size := a.size) (k := 1) hi))⟩⟩

/-! ## 2. All objects at one moment -/
/-- Memory `V` holds what the objects `os` say, and outside the written areas it is as at the call. `T`: the areas of the claim. `areas` fixes
place and size of each object: one that is there at the call stays there, and a NULL pointer stays NULL. -/
structure Now (s : State) (T : List Area) (os : List Obj) (V : Bytes) : Prop where
  areas : os.map Obj.area = T
  apart : ApartAll [] T
  low : ∀ a ∈ T, a.size = 0 ∨ a.start.toNat + a.size ≤ 2^55
  holds : ∀ o ∈ os, o.holds V
  rest : OthersUnchanged s T V

theorem Now.mem {os : List Obj} (now : Now s T os V) {o : Obj} (h : o ∈ os) : o.area ∈ T := now.areas ▸ List.mem_map_of_mem h

/-- A store into object `i`: this object holds what `o'` says, all others hold what they held. -/
theorem Now.store {os : List Obj} (now : Now s T os V) {i : Nat} {o o' : Obj} (there : os[i]? = some o) (same : o'.area = o.area)
    (written : o.area.written = true) {off n : Nat} (fit : off + n ≤ o.area.size)
    (eff : Versions.Effect V U (o.area.start + BitVec.ofNat 64 off) n) (new : o'.holds U) : Now s T (os.set i o') U := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp there
  have areas := now.areas
  subst areas
  have mem : o.area ∈ os.map Obj.area := List.mem_map_of_mem (e ▸ List.getElem_mem hi)
  refine ⟨?_, now.apart, now.low, ?_, now.rest.store mem written fit eff⟩
  · rw [List.map_set, same]
    apply List.ext_getElem (by simp)
    intro k h1 h2
    rw [List.getElem_set]
    split
    · next h => subst h; rw [List.getElem_map, e]
    · rfl
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [List.length_set] at hj
    rw [List.getElem_set]
    split
    · exact new
    · next ne =>
      refine (os[j]).carry (V := V) ?_ (now.holds _ (List.getElem_mem hj))
      by_cases z : os[j].area.size = 0
      · intro k hk; exact absurd hk (by omega)
      by_cases z' : n = 0
      · subst z'; exact eff.keep fun _ _ => Nat.zero_le _
      have lowJ := (now.low _ (List.mem_map_of_mem (List.getElem_mem hj))).resolve_left z
      have lowI := (now.low _ mem).resolve_left (by omega)
      have h := now.apart.store (i := i) (j := j) (by simpa using hi) (by simpa using hj) ne (by simpa [e] using written)
        (fun _ => ⟨nofun, nofun⟩) (by simpa [e] using lowI) (by simpa using lowJ) (off := off) (n := n) (by simpa [e] using fit)
      simp only [List.getElem_map, e] at h
      exact eff.keep h

/-! ## 3. Fields -/
variable {b : Block} {inside : Inside b.size b.parts} {os : List Obj}
/-- What a step needs in order to load `n` bytes of a struct, and what it loads. -/
theorem Now.loadField {x y : Contents b.parts} (now : Now s T os V) (g : BlockGiven b E s x) (r : b.use = .read ∨ b.use = .update)
    (there : blockObj s b inside y ∈ os) {p : BitVec 64} {off n al : Nat} (at_ : p = b.base s + BitVec.ofNat 64 off) (fit : off + n ≤ b.size)
    (unit : b.align % al = 0) (lane : off % al = 0) {d : BitVec (n * 8)}
    (value : Holds V (b.base s) b.parts y → Versions.wordView V (b.base s + BitVec.ofNat 64 off) n d) :
    SpanAt (InAreas T) p n al ∧ ReadOK s V p n d := by
  subst at_
  exact ⟨g.span (now.mem there) fit unit lane, g.loadNow r fit (value (now.holds _ there).parts)⟩

/-- The same for a store: what the step needs, and the memory after it. `d` is the number as the instruction stores it. -/
theorem Now.storeField {x y y' : Contents b.parts} (now : Now s T os V) (g : BlockGiven b E s x) (w : b.use.writes = true) {i : Nat}
    (there : os[i]? = some (blockObj s b inside y)) {p : BitVec 64} {off n al : Nat} (at_ : p = b.base s + BitVec.ofNat 64 off)
    {d v : BitVec (n * 8)} (data : d = v) (fit : off + n ≤ b.size) (unit : b.align % al = 0) (lane : off % al = 0) (size : n ≤ 2^64)
    (small : b.size ≤ 2^55) (covered : b.loose = false → coveredBy b.parts off n = true) (up : Updated off n v b.parts y y') :
    SpanAt (InAreas T) p n al ∧ WriteNormalOK E s p n ∧
      Now s T (os.set i (blockObj s b inside y')) (patch V p n (fun j => d.extractLsb' (8 * j) 8)) := by
  subst at_
  have mem := List.mem_of_getElem? there
  have eff := Versions.Effect.ofWord V (b.base s + BitVec.ofNat 64 off) n d
  have use : b.use ≠ .read := fun h => by rw [h] at w; exact absurd w (by decide)
  exact ⟨g.span (now.mem mem) fit unit lane, g.store use fit, now.store there rfl w fit eff
    ((now.holds _ mem).store eff (stored_view V _ n data size) fit small inside covered up)⟩

/-! ## 4. Elements. `itemAt` is the address of element `i`; a proof needs only the three rules below, not its definition. -/
variable {a : ArrayArg}
def itemAt (s : State) (a : ArrayArg) (i : Nat) : BitVec 64 := a.place.address s + BitVec.ofNat 64 (a.size * i)
theorem itemAt_zero (s : State) (a : ArrayArg) : a.place.address s = itemAt s a 0 := by simp [itemAt]
/-- `k` elements further. -/
theorem itemAt_add (s : State) (a : ArrayArg) (i k : Nat) : itemAt s a i + BitVec.ofNat 64 (a.size * k) = itemAt s a (i + k) := by
  rw [itemAt, itemAt, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
/-- `add x, base, w, lsl #k` and the like: as many elements further as the number says. -/
theorem itemAt_shift (s : State) (a : ArrayArg) (i : Nat) {w : Nat} (x : BitVec w) (k : Nat) (size : a.size = 2 ^ k) :
    itemAt s a i + (x.setWidth 64) <<< k = itemAt s a (i + x.toNat) := by
  rw [← itemAt_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq, size, Nat.mul_comm (2 ^ k), Nat.mod_mul_mod]
/-- Two positions in the array, or right behind its end, have the same address only if they are the same. -/
theorem itemAt_inj {n : Nat} (low : (a.place.address s).toNat + a.size * n ≤ 2^55) (pos : 0 < a.size) {i j : Nat} (hi : i ≤ n) (hj : j ≤ n) :
    itemAt s a i = itemAt s a j ↔ i = j := by
  have one := Nat.mul_le_mul_left a.size hi
  have two := Nat.mul_le_mul_left a.size hj
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  have e := congrArg BitVec.toNat e
  simp only [itemAt, BitVec.toNat_add, BitVec.toNat_ofNat] at e
  exact Nat.eq_of_mul_eq_mul_left pos (by omega)

theorem item_span {xs : List (BitVec (a.size * 8))} (h : ArrayGiven a E s xs) (mem : (⟨a.use.writes, a.place.address s, a.size * xs.length⟩ : Area) ∈ T)
    {i k : Nat} (hi : i + k ≤ xs.length) : SpanAt (InAreas T) (itemAt s a i) (a.size * k) a.size := by
  have low := h.low
  have fit := items_fit (size := a.size) hi
  have sum : (itemAt s a i).toNat = (a.place.address s).toNat + a.size * i := by
    rw [itemAt, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.size * i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [sum]; omega, ?_, fun j hj => ⟨_, mem, a.size * i + j, ?_, ?_⟩⟩
  · rw [sum]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_of_mod_eq_zero h.aligned) (Nat.dvd_mul_right _ _))
  · show a.size * i + j < a.size * xs.length
    omega
  · rw [itemAt, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A load of element `i`. The only question about the program is `i < ys.length`. -/
theorem Now.loadItem {xs ys : List (BitVec (a.size * 8))} (now : Now s T os V) (g : ArrayGiven a E s xs) (r : a.use = .read ∨ a.use = .update)
    (there : arrayObj s a xs.length ys ∈ os) {p : BitVec 64} {i : Nat} (at_ : p = itemAt s a i) (hi : i < ys.length) :
    SpanAt (InAreas T) p a.size a.size ∧ ReadOK s V p a.size ys[i] := by
  subst at_
  have h : ArrayHolds s a V xs.length ys := now.holds _ there
  have hx : i < xs.length := h.length ▸ hi
  have view := h.element hx
  rw [List.getElem?_eq_getElem hi, Option.getD_some] at view
  exact ⟨by simpa using item_span g (now.mem there) (k := 1) hx, g.loadNow r hx view⟩

/-- A store of element `i`. -/
theorem Now.storeItem {xs ys : List (BitVec (a.size * 8))} (now : Now s T os V) (g : ArrayGiven a E s xs) (w : a.use.writes = true) {k : Nat}
    (there : os[k]? = some (arrayObj s a xs.length ys)) {p : BitVec 64} {i : Nat} (at_ : p = itemAt s a i) (hi : i < ys.length)
    {d v : BitVec (a.size * 8)} (data : d = v) (size : a.size ≤ 2^64) :
    SpanAt (InAreas T) p a.size a.size ∧ WriteNormalOK E s p a.size ∧
      Now s T (os.set k (arrayObj s a xs.length (ys.set i v))) (patch V p a.size (fun j => d.extractLsb' (8 * j) 8)) := by
  subst at_
  have mem := List.mem_of_getElem? there
  have h : ArrayHolds s a V xs.length ys := now.holds _ mem
  have hx : i < xs.length := h.length ▸ hi
  have eff := Versions.Effect.ofWord V (itemAt s a i) a.size d
  have use : a.use ≠ .read := fun h => by rw [h] at w; exact absurd w (by decide)
  exact ⟨by simpa using item_span g (now.mem mem) (k := 1) hx, g.store use hx,
    now.store there rfl w (by simpa [arrayObj] using items_fit (size := a.size) (k := 1) hx) eff (h.store g.low hx eff (stored_view V _ _ data size))⟩

/-! ## 5. Two at once: `ldp` and `stp` -/
/-- One store of `n + m` bytes is a store of the first `n` and then one of the other `m`. -/
theorem patch_split (V : Bytes) (p : BitVec 64) (n m : Nat) (f : Nat → BitVec 8) (small : n + m ≤ 2^64) :
    patch V p (n + m) f = patch (patch V p n f) (p + BitVec.ofNat 64 n) m (fun j => f (n + j)) := by
  funext q
  by_cases z : m = 0
  · subst z; simp [patch]
  have e : (q - (p + BitVec.ofNat 64 n)).toNat = ((q - p).toNat + (2^64 - n)) % 2^64 := by
    rw [← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64), Nat.add_comm]
  have lt := (q - p).isLt
  show (if (q - p).toNat < n + m then some (f (q - p).toNat) else V q) =
    if (q - (p + BitVec.ofNat 64 n)).toNat < m then some (f (n + (q - (p + BitVec.ofNat 64 n)).toNat))
    else if (q - p).toNat < n then some (f (q - p).toNat) else V q
  rw [e]
  generalize (q - p).toNat = c at lt
  by_cases h : c < n
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h]
  · by_cases h' : c < n + m
    · rw [ite_eq_left h', ite_eq_left (by omega)]
      congr 2; omega
    · rw [ite_eq_right h', ite_eq_right (by omega), ite_eq_right h]

private theorem byte_of {N w o : Nat} (z : BitVec N) (v : BitVec w) (e : z.extractLsb' (8 * o) w = v) (j : Nat) (h : 8 * j + 8 ≤ w) :
    z.extractLsb' (8 * (o + j)) 8 = v.extractLsb' (8 * j) 8 := by
  subst e
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_extractLsb', show 8 * j + k < w by omega, decide_true, Bool.true_and, Nat.mul_add, Nat.add_assoc]

theorem patch_congr (V : Bytes) (p : BitVec 64) (n : Nat) {f g : Nat → BitVec 8} (h : ∀ j < n, f j = g j) : patch V p n f = patch V p n g := by
  funext q
  unfold patch
  split
  · next lt => exact congrArg some (h _ lt)
  · rfl

/-- `stp w, w`. -/
theorem patch_two_w (V : Bytes) (p : BitVec 64) {d : BitVec (8 * 8)} {v w : BitVec 32} (e : d = Pair32.pair8 v w) :
    patch V p 8 (fun j => d.extractLsb' (8 * j) 8) =
      patch (patch V p 4 (fun j => v.extractLsb' (8 * j) 8)) (p + BitVec.ofNat 64 4) 4 (fun j => w.extractLsb' (8 * j) 8) := by
  subst e
  refine (patch_split V p 4 4 _ (by decide)).trans ?_
  rw [patch_congr V p 4 (g := fun j => v.extractLsb' (8 * j) 8) fun j h => by
    have := byte_of (o := 0) (Pair32.pair8 v w) v (two_w_lo v w) j (by omega); simpa using this]
  exact patch_congr _ _ 4 fun j h => byte_of (o := 4) (Pair32.pair8 v w) w (two_w_hi v w) j (by omega)
/-- `stp x, x`. -/
theorem patch_two_x (V : Bytes) (p : BitVec 64) {d : BitVec (16 * 8)} {v w : BitVec 64} (e : d = IsaWitness.Release.Export.SvebM1b.pair16 v w) :
    patch V p 16 (fun j => d.extractLsb' (8 * j) 8) =
      patch (patch V p 8 (fun j => v.extractLsb' (8 * j) 8)) (p + BitVec.ofNat 64 8) 8 (fun j => w.extractLsb' (8 * j) 8) := by
  subst e
  refine (patch_split V p 8 8 _ (by decide)).trans ?_
  rw [patch_congr V p 8 (g := fun j => v.extractLsb' (8 * j) 8) fun j h => by
    have := byte_of (o := 0) (IsaWitness.Release.Export.SvebM1b.pair16 v w) v (two_x_lo v w) j (by omega); simpa using this]
  exact patch_congr _ _ 8 fun j h => byte_of (o := 8) (IsaWitness.Release.Export.SvebM1b.pair16 v w) w (two_x_hi v w) j (by omega)

/-! ## 6. The end of a run -/
/-- One struct at the return, in the words of `Works`. -/
theorem Now.block {os : List Obj} {b : Block} {inside : Inside b.size b.parts} {y : Contents b.parts} (now : Now s T os V)
    (mem : blockObj s b inside y ∈ os) (free : ∀ p ∈ b.parts, p.valid = []) : WrittenBlock s b V y :=
  (now.holds _ mem).written (valid_free _ free _)
/-- The run comes to a return instruction: what is left of a claim `Works` without a named number of instructions. -/
theorem ofRun {pc : BitVec 64} {text : Listing.Text} {width : Nat → Nat} {plan : AccessPlan} {scope : BitVec 64 → Prop} {Done : State → Prop}
    (l : Layout.Placed plan E pc text width) (good : E.Safe) (det : CodeDet E.code) {i k : Nat} {u : State} {out : StateSnap}
    (run : Run E k s u) (here : At E (Layout.pc pc text i) u) (ret : Layout.retOK text i = true) (snap : atSnap s out u)
    (log : Recorded plan E scope k s u) (kept : Kept 18 s out.g) (done : ∀ t, atSnap s out t → Done t) : Stops plan E s scope Done :=
  fun low lr => ⟨k + 1, Finish.atRet l good det ret run here snap log low lr (kept 30 (by decide) (by decide)) done rfl⟩

/-- A result register in the words of `Works`. -/
theorem slice_reg (g : Vector (BitVec 64) 31) (r w : Nat) (small : w = 64 ∨ w = 32 ∨ w = 16 ∨ w = 8) : slice g r w 0 = reg w g r := by
  rcases small with rfl | rfl | rfl | rfl <;> simp [slice, reg]
/-- What `Works` asks at the return of a struct whose pointer may be NULL. `x`: at the call. -/
def MaybeAfter (s : State) (V : Bytes) (b : Block) (x y : Option (Contents b.parts)) : Prop :=
  match x, y with | some _, some y => WrittenBlock s b V y | some _, none => b.use = .read ∨ b.use = .scratch | none, y => y = none
/-- A struct whose pointer may be NULL, at the return. `size`: that of the area at the call, 0 for NULL. -/
theorem maybe_after {os : List Obj} {V : Bytes} {b : Block} {inside : Inside b.size b.parts} {x y : Option (Contents b.parts)} (now : Now s T os V) {i : Nat}
    (there : os[i]? = some (maybeObj s b inside y)) (size : (T[i]?).map Area.size = some (if x.isSome then b.size else 0)) (ok : 0 < b.size ∧ ∀ p ∈ b.parts, p.valid = []) :
    MaybeAfter s V b x y := by
  have mem := List.mem_of_getElem? there
  have e : (T[i]?).map Area.size = some (maybeObj s b inside y).area.size := by rw [← now.areas, List.getElem?_map, there]; rfl
  have e := Option.some.inj (e.symm.trans size)
  cases x <;> cases y
  · rfl
  · exact absurd e (Nat.pos_iff_ne_zero.mp ok.1)
  · exact absurd e.symm (Nat.pos_iff_ne_zero.mp ok.1)
  · exact now.block (inside := inside) mem ok.2
/-- `k` for each count in a field. -/
theorem amount_length {b : Block} {x : Contents b.parts} {o z k : Nat} {d : BitVec (z * 8)} (given : BlockGiven b E s x)
    (field : Versions.wordView (memory s) (b.base s + BitVec.ofNat 64 o) z d) : (Amount.stored b.place o z false).length s 0 1 k = k * d.toNat := by
  have there : b.place.address s ≠ 0 := given.some
  simp only [Amount.length, Amount.value, Bool.false_eq_true, ite_false]
  rw [ite_eq_right there]
  have e : number (memory s) (b.place.address s + BitVec.ofNat 64 o) z = d := number_of_view field
  rw [e]
  show (((d.toNat : Int) + (0 : Nat)) / (1 : Nat) * (k : Int)).toNat = k * d.toNat
  rw [Int.natCast_zero, Int.add_zero, Int.natCast_one, Int.ediv_one, ← Int.natCast_mul, Int.toNat_natCast, Nat.mul_comm]
/-- The length of an array that is a multiple of a field. -/
theorem computed_count {b : Block} {x : Contents b.parts} {size o z k : Nat} {place : Place} {use : Use} {xs : List (BitVec (size * 8))} {d : BitVec (z * 8)}
    (h : ArrayGiven ⟨size, place, .computed (.stored b.place o z false) 0 1 k, use⟩ E s xs) (given : BlockGiven b E s x)
    (field : Versions.wordView (memory s) (b.base s + BitVec.ofNat 64 o) z d) : xs.length = k * d.toNat :=
  Eq.trans (Eq.symm h.count) (amount_length given field)

/-! ## 7. Registers: small rules that nearly every proof needs -/
/-- Register 31 is no register: a comparison writes nothing. -/
theorem set31 (g : Vector (BitVec 64) 31) (x : BitVec 64) : g.setIfInBounds 31 x = g := by
  apply Vector.ext; intro i hi; exact Vector.getElem_setIfInBounds_ne hi (by omega)
theorem kept_set {k : Nat} {g : Vector (BitVec 64) 31} (h : Kept k s g) (r : Nat) (x : BitVec 64) (small : r < k) : Kept k s (g.setIfInBounds r x) :=
  fun j hj le => (Vector.getElem_setIfInBounds_ne hj (by omega)).trans (h j hj le)
theorem low32 (v : BitVec 64) : v.extractLsb' 0 32 = v.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat]
/-- `add wd, wn, #imm` -/
theorem addImmW (g : Vector (BitVec 64) 31) (pc sp : BitVec 64) (rd rn : BitVec 5) (imm : BitVec 12) (hn : rn.toNat < 31) {n : BitVec 32}
    (h : g[rn.toNat] = n.setWidth 64) : (IsaWitness.Release.Export.KitL1.addSubImmU false ⟨0, rd, rn, imm, 0⟩ (snapRegs pc g sp 0#4)).1 = (n + imm.setWidth 32).setWidth 64 := by
  rw [IsaWitness.Release.Export.KitL1.addSubImmU_val32 _ _ _ (show (0#1 : BitVec 1) ≠ 1#1 by decide)]
  simp only [IsaWitness.Release.Export.KitL1.op64U, dite_eq_left hn]
  change ((g[rn.toNat]).setWidth 32 + imm.setWidth 32).setWidth 64 = _
  rw [h]; simp

/-- `add xd, xn, wm, uxtw #k`: the address of `p[i]` for a number `i` of 32 bits. -/
theorem addUxtw (g : Vector (BitVec 64) 31) (sp : BitVec 64) (rm rn rd : BitVec 5) (k : BitVec 3) (small : k.toNat ≤ 4) (hm : rm.toNat < 31) (hn : rn.toNat < 31) :
    (extendedValue false (IsaWitness.Forms.Impl.Forms.AddSubExtend.Add.operands ⟨1, rm, 2, k, rn, rd⟩) g sp).1 =
      g[rn.toNat] + (((g[rm.toNat]).setWidth 32).setWidth 64) <<< k.toNat := by
  have l : IsaWitness.Forms.Impl.Forms.AddSubImm.op64 rn { IsaWitness.Release.Export.KitL1.onGpr g with SP_EL0 := sp } = g[rn.toNat] := by
    simp [IsaWitness.Forms.Impl.Forms.AddSubImm.op64, hn, IsaWitness.Release.Export.KitL1.onGpr]
  have r : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 rm { IsaWitness.Release.Export.KitL1.onGpr g with SP_EL0 := sp } = g[rm.toNat] := by
    simp [IsaWitness.Forms.Impl.Forms.AddSubShift.rd64, hm, IsaWitness.Release.Export.KitL1.onGpr]
    intro h; omega
  change (ArmFull.Functions.AddWithCarry (IsaWitness.Forms.Impl.Forms.AddSubImm.op64 rn _) (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 false
    (IsaWitness.Forms.Impl.Forms.AddSubExtend.regValue (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 2) k.toNat (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 rm _))) _).1 = _
  rw [IsaWitness.Release.Export.KitL1.awc_add64, l, r, IsaWitness.Release.Export.Entry.CallSafety.CompareValue.uxtw small]

/-! ## 8. Rules that the ways of `memory.py` use -/
theorem narrow_wide {w : Nat} (h : w ≤ 64) (x : BitVec w) : (x.setWidth 64).setWidth w = x :=
  (BitVec.setWidth_setWidth_of_le x h).trans (BitVec.setWidth_eq x)
theorem narrow32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := narrow_wide (by decide) x
/-- A narrow value in a register is 0 only if it is 0. -/
theorem narrow_zero {w : Nat} (h : w ≤ 32) (x : BitVec w) : (x.setWidth 64).setWidth 32 = 0#32 ↔ x = 0#w := by
  have b := x.isLt
  have p : 2 ^ w ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) h
  have s : x.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le b p
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.zero_mod, Nat.zero_mod, Nat.mod_eq_of_lt (Nat.lt_trans s (by decide)), Nat.mod_eq_of_lt s]
theorem itemAt_shift64 (s : State) (a : ArrayArg) (i : Nat) (x : BitVec 64) (k : Nat) (size : a.size = 2 ^ k) :
    itemAt s a i + x <<< k = itemAt s a (i + x.toNat) := by simpa using itemAt_shift s a i x k size
/-- The same with a step of `more` elements for each count. -/
theorem itemAt_shift_more (s : State) (a : ArrayArg) (i : Nat) {w : Nat} (x : BitVec w) (k more : Nat) (size : 2 ^ k = a.size * more) :
    itemAt s a i + (x.setWidth 64) <<< k = itemAt s a (i + more * x.toNat) := by
  rw [← itemAt_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod, Nat.mul_comm, size, Nat.mul_assoc]
theorem itemAt_shift64_more (s : State) (a : ArrayArg) (i : Nat) (x : BitVec 64) (k more : Nat) (size : 2 ^ k = a.size * more) :
    itemAt s a i + x <<< k = itemAt s a (i + more * x.toNat) := by simpa using itemAt_shift_more s a i x k more size
private theorem itemAt_toNat {n : Nat} (low : (a.place.address s).toNat + a.size * n ≤ 2^55) {i : Nat} (hi : i ≤ n) :
    (itemAt s a i).toNat = (a.place.address s).toNat + a.size * i := by
  have one := Nat.mul_le_mul_left a.size hi
  simp only [itemAt, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega
/-- How far an element stands from the first one. -/
theorem item_diff (s : State) (a : ArrayArg) (i : Nat) : itemAt s a i - itemAt s a 0 = BitVec.ofNat 64 (a.size * i) := by
  rw [← itemAt_zero, itemAt, BitVec.add_comm, BitVec.add_sub_cancel]
/-- That distance, shifted right: the number of elements, or a part of it. -/
theorem item_far {s : State} {a : ArrayArg} {n i : Nat} (low : (a.place.address s).toNat + a.size * n ≤ 2^55) (hi : i ≤ n) {k more : Nat}
    (size : 2 ^ k = a.size * more) (pos : 0 < a.size) : (BitVec.ofNat 64 (a.size * i)).sshiftRight k = BitVec.ofNat 64 (i / more) := by
  have le := Nat.mul_le_mul_left a.size hi
  have small : a.size * i < 2 ^ 63 := by omega
  have value : (BitVec.ofNat 64 (a.size * i)).toNat = a.size * i := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have less : i / more ≤ a.size * i := Nat.le_trans (Nat.div_le_self _ _) (Nat.le_mul_of_pos_left _ pos)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sshiftRight_of_msb_false (BitVec.msb_eq_false_iff_two_mul_lt.mpr (by rw [value]; omega)), value, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, size, Nat.mul_div_mul_left _ _ pos, Nat.mod_eq_of_lt (by omega)]
theorem item_far_one {s : State} {a : ArrayArg} {n i : Nat} (low : (a.place.address s).toNat + a.size * n ≤ 2^55) (hi : i ≤ n) {k : Nat}
    (size : 2 ^ k = a.size) (pos : 0 < a.size) : (BitVec.ofNat 64 (a.size * i)).sshiftRight k = BitVec.ofNat 64 i := by
  rw [item_far low hi (more := 1) (by rw [size, Nat.mul_one]) pos, Nat.div_one]
theorem narrow_ofNat (n : Nat) : (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := BitVec.setWidth_ofNat_of_le (by decide) n
/-- `ubfiz`: the low `w` bits, times 2^k. -/
theorem field_index {x mask : BitVec 64} {r k w : Nat} (all : r + k = 64) (some_ : 0 < k ∧ 0 < r) (fit : k + w ≤ 64)
    (bits : ∀ i : Fin 64, mask.getLsbD i = decide (k ≤ i.val ∧ i.val < k + w)) :
    x.rotateRight r &&& mask = (((x.setWidth w).setWidth 64) <<< k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have b := bits ⟨i, hi⟩
  simp only at b
  rw [BitVec.getLsbD_and, BitVec.getLsbD_rotateRight, b, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, Nat.mod_eq_of_lt (by omega)]
  by_cases h : i < k
  · simp [h, Nat.not_le.mpr h]
  · have e : 64 - r = k := by omega
    rw [e, ite_eq_right h]
    by_cases h2 : i < k + w
    · have : i - k < w := by omega
      have : i - k < 64 := by omega
      simp [*]; intro; omega
    · have : ¬ i - k < w := by omega
      simp [*]
/-- The order of two addresses in one array is the order of the positions. -/
theorem itemAt_lt {n : Nat} (low : (a.place.address s).toNat + a.size * n ≤ 2^55) (pos : 0 < a.size) {i j : Nat} (hi : i ≤ n) (hj : j ≤ n) :
    itemAt s a i < itemAt s a j ↔ i < j := by
  rw [BitVec.lt_def, itemAt_toNat low hi, itemAt_toNat low hj, Nat.add_lt_add_iff_left, Nat.mul_lt_mul_left pos]
theorem itemAt_le {n : Nat} (low : (a.place.address s).toNat + a.size * n ≤ 2^55) (pos : 0 < a.size) {i j : Nat} (hi : i ≤ n) (hj : j ≤ n) :
    itemAt s a i ≤ itemAt s a j ↔ i ≤ j := by
  rw [BitVec.le_def, itemAt_toNat low hi, itemAt_toNat low hj, Nat.add_le_add_iff_left, Nat.mul_le_mul_left_iff pos]
/-- What `stp` stores from a register, and from the zero register. -/
theorem read_x (g : Vector (BitVec 64) 31) (r : BitVec 5) (h : r.toNat < 31) {v : BitVec 64} (e : g[r.toNat] = v) : IsaWitness.Release.Export.KitL1.rd64G r g = v :=
  (WordResult.read64 g r h).trans e
theorem read_w (g : Vector (BitVec 64) 31) (r : BitVec 5) (h : r.toNat < 31) {v : BitVec 64} (e : g[r.toNat] = v) : IsaWitness.Release.Export.KitL1.rd32G r g = v.extractLsb' 0 32 := by
  subst e; rw [WordResult.read g r h]; exact (CompareValue.lowPart (w := 64) 32 (by decide) g[r.toNat]).symm
theorem read_x_zero (g : Vector (BitVec 64) 31) : IsaWitness.Release.Export.KitL1.rd64G 31 g = 0#64 := by simp [IsaWitness.Release.Export.KitL1.rd64G]
theorem read_w_zero (g : Vector (BitVec 64) 31) : IsaWitness.Release.Export.KitL1.rd32G 31 g = 0#32 := by simp [IsaWitness.Release.Export.KitL1.rd32G]
/-- The low part of a register, as a result and as an argument. -/
theorem reg_low (g : Vector (BitVec 64) 31) (r : Nat) (hr : r < 31) {w : Nat} (h : w ≤ 64) : reg w g r = g[r].extractLsb' 0 w := by
  by_cases e : w = 64
  · subst e; simp [reg, hr]
  · simp [reg, hr, e]
theorem arg_64 (s : State) (r : Nat) (hr : r < 31) : arg 64 s r = s.regs.gpr[r] := by simp [arg, reg, hr]
theorem arg_low (s : State) (r : Nat) (hr : r < 31) {w : Nat} (h : w ≤ 64) : arg w s r = s.regs.gpr[r].setWidth w :=
  (reg_low s.regs.gpr r hr h).trans (BitVec.setWidth_eq_extractLsb' h).symm

/-- The offset of an access with an index register, from what the register holds. -/
theorem index_offset {k rm : Nat} {opt : BitVec 3} {g : Vector (BitVec 64) 31} {v : BitVec 64} (hr : rm < 31) (hk : k ≤ 4) (ho : opt = 3#3)
    (eq : g[rm] = v) : CertiFFI.Card.Walk.OpStep.regOffsetG (BitVec.ofNat 5 rm) opt k g = v <<< k := by
  subst ho
  have same : (BitVec.ofNat 5 rm).toNat = rm := by rw [BitVec.toNat_ofNat]; omega
  refine Eq.trans (CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KitLoadReg.regOff_uxtx (BitVec.ofNat 5 rm) k hk (IsaWitness.Release.Export.KitL1.onGpr g)) ?_
  change IsaWitness.Release.Export.KitL1.rd64G (BitVec.ofNat 5 rm) g <<< k = _
  rw [WordResult.read64 g _ (by omega)]
  simp only [same, eq]
private theorem index_half {k rm : Nat} {opt : BitVec 3} {g : Vector (BitVec 64) 31} {v : BitVec 64} (hr : rm < 31) (eq : g[rm] = v) :
    CertiFFI.Card.Walk.OpStep.regOffsetG (BitVec.ofNat 5 rm) opt k g =
      IsaWitness.Forms.Impl.Forms.AddSubExtend.regValue (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind opt) k v := by
  have same : (BitVec.ofNat 5 rm).toNat = rm := by rw [BitVec.toNat_ofNat]; omega
  rw [CertiFFI.Card.Walk.OpStep.regOffsetG, WordResult.read64 g _ (by omega)]
  simp only [same, eq]
/-- The same for `uxtw`: the low 32 bits of the register, made longer with zeros. -/
theorem index_low {k rm : Nat} {opt : BitVec 3} {g : Vector (BitVec 64) 31} {v : BitVec 64} (hr : rm < 31) (hk : k ≤ 4) (ho : opt = 2#3)
    (eq : g[rm] = v) : CertiFFI.Card.Walk.OpStep.regOffsetG (BitVec.ofNat 5 rm) opt k g = ((v.setWidth 32).setWidth 64) <<< k := by
  subst ho; exact (index_half hr eq).trans (IsaWitness.Release.Export.Entry.CallSafety.CompareValue.uxtw hk v)
/-- The same for `sxtw`: the low 32 bits of the register, made longer with their sign. A negative index is a very large number here, so
the premise that it lies inside the array rules it out. -/
theorem index_signed {k rm : Nat} {opt : BitVec 3} {g : Vector (BitVec 64) 31} {v : BitVec 64} (hr : rm < 31) (hk : k ≤ 4) (ho : opt = 6#3)
    (eq : g[rm] = v) : CertiFFI.Card.Walk.OpStep.regOffsetG (BitVec.ofNat 5 rm) opt k g = ((v.setWidth 32).signExtend 64) <<< k := by
  subst ho; exact (index_half hr eq).trans (CompareValue.sxtw hk v)
theorem congr_two {α β γ : Type} (f : α → β → γ) {a a' : α} {b b' : β} (h : a = a') (k : b = b') : f a b = f a' b' := by rw [h, k]
theorem le_length {i n m : Nat} (h : i ≤ n) (e : n = m) : i ≤ m := e ▸ h

/-! ## 9. The example call -/
/-- Areas at known addresses, one behind the other. The first area has no byte: the stack of a function that uses none. -/
theorem apart_sorted {meet : List (Nat × Nat × Meet)} {w : Bool} {p : BitVec 64} {all : List Area}
    (h : all.Pairwise fun a b => a.start.toNat + a.size ≤ b.start.toNat ∧ b.start.toNat + b.size ≤ 2^64) : ApartAll meet (⟨w, p, 0⟩ :: all) := by
  intro i j hi hj lt
  refine .inr (.inl ?_)
  match i, j, hi, hj, lt with
  | 0, _, _, _, _ => exact fun _ _ => Nat.zero_le _
  | i + 1, j + 1, hi, hj, lt =>
    have hi : i < all.length := Nat.lt_of_succ_lt_succ hi
    have hj : j < all.length := Nat.lt_of_succ_lt_succ hj
    have one := List.pairwise_iff_getElem.mp h i j hi hj (Nat.lt_of_succ_lt_succ lt)
    show Versions.Apart all[i].start all[i].size all[j].start all[j].size
    intro k hk
    have := all[i].start.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-! ## 10. Write-only (`fill`) structs: written fields collected one by one -/
/-- One written field of a `fill` block: offset, byte size, and value. -/
structure WrittenField where
  off : Nat
  size : Nat
  val : BitVec (size * 8)

/-- A `fill` block whose padding is untouched and whose written fields `ws` hold their values. -/
def FillHolds (s : State) (b : Block) (ws : List WrittenField) (V : Bytes) : Prop :=
  PaddingKept s b V ∧
    ∀ w ∈ ws, w.off + w.size ≤ b.size ∧ Versions.wordView V (b.base s + BitVec.ofNat 64 w.off) w.size w.val

/-- The new write misses every written field still remembered in `ws`. -/
abbrev FillFree (ws : List WrittenField) (off n : Nat) : Prop :=
  (ws.all fun w => decide (w.off + w.size ≤ off ∨ off + n ≤ w.off)) = true

theorem FillFree.sub {ws : List WrittenField} {a m a' m' : Nat}
    (h : FillFree ws a m) (lo : a ≤ a') (hi : a' + m' ≤ a + m) : FillFree ws a' m' := by
  simp only [FillFree, List.all_eq_true] at h ⊢
  intro w hw
  have h1 := of_decide_eq_true (h w hw)
  exact decide_eq_true (by omega)

theorem FillFree.cons {ws : List WrittenField} {w : WrittenField} {off n : Nat}
    (head : w.off + w.size ≤ off ∨ off + n ≤ w.off) (tail : FillFree ws off n) :
    FillFree (w :: ws) off n := by
  simp only [FillFree, List.all_cons, decide_eq_true head, tail, Bool.and_self]

theorem FillHolds.empty (s : State) (b : Block) : FillHolds s b [] (memory s) :=
  ⟨PaddingKept.start s b, fun _ h => nomatch h⟩

theorem FillHolds.field {b : Block} {ws : List WrittenField} (h : FillHolds s b ws V)
    (idx : Nat) {off sz : Nat} {val : BitVec (sz * 8)}
    (there : ws[idx]? = some ⟨off, sz, val⟩) :
    Versions.wordView V (b.base s + BitVec.ofNat 64 off) sz val :=
  (h.2 _ (List.mem_of_getElem? there)).2

theorem FillHolds.pick {b : Block} {ws : List WrittenField} (h : FillHolds s b ws V)
    (is : List Nat) {ws' : List WrittenField} (e : is.filterMap (fun i => ws[i]?) = ws') :
    FillHolds s b ws' V := by
  subst e
  refine ⟨h.1, fun w hw => ?_⟩
  obtain ⟨i, _, there⟩ := List.mem_filterMap.mp hw
  exact h.2 w (List.mem_of_getElem? there)

theorem FillHolds.cons {b : Block} {ws : List WrittenField} (h : FillHolds s b ws V)
    {off sz : Nat} {val : BitVec (sz * 8)} (fit : off + sz ≤ b.size)
    (view : Versions.wordView V (b.base s + BitVec.ofNat 64 off) sz val) :
    FillHolds s b (⟨off, sz, val⟩ :: ws) V :=
  ⟨h.1, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact ⟨fit, view⟩; exact h.2 w hw⟩

/-- Object for an `outStruct` while its fields are being filled. Same area as `blockObj`. -/
def fillObj (s : State) (b : Block) (ws : List WrittenField) : Obj :=
  ⟨⟨b.use.writes, b.base s, b.size⟩, FillHolds s b ws, fun same old =>
    ⟨fun tight j hj pad => (same j hj).trans (old.1 tight j hj pad),
     fun w hw => let h := old.2 w hw; ⟨h.1, Versions.wordView.carry h.2 (same.slice w.off w.size h.1)⟩⟩⟩

theorem fillObj_same (s : State) (b : Block) {ws ws' : List WrittenField} (h : ws = ws') :
    fillObj s b ws = fillObj s b ws' := fillObj.congr_simp s s rfl b b rfl ws ws' h

theorem fillObj_area (s : State) (b : Block) (ws : List WrittenField) :
    (fillObj s b ws).area = ⟨b.use.writes, b.base s, b.size⟩ := by rw [fillObj.eq_1]

/-- Drop or reorder written fields of `fillObj` at index `i` (for overwriting a field or matching a cut). -/
theorem Now.pickFill {os : List Obj} {b : Block} {ws ws' : List WrittenField}
    (now : Now s T os V) {i : Nat} (there : os[i]? = some (fillObj s b ws))
    (is : List Nat) (e : is.filterMap (fun k => ws[k]?) = ws') :
    Now s T (os.set i (fillObj s b ws')) V := by
  obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp there
  refine ⟨?_, now.apart, now.low, ?_, now.rest⟩
  · rw [List.map_set, ← now.areas]
    apply List.ext_getElem (by simp)
    intro k h1 h2
    rw [List.getElem_set]
    split
    · next h => subst h; rw [List.getElem_map, eq]; rfl
    · rfl
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [List.length_set] at hj
    rw [List.getElem_set]
    split
    · exact (now.holds _ (List.mem_of_getElem? there)).pick is e
    · exact now.holds _ (List.getElem_mem hj)

/-- A store of one field into a `fill` block. Uses write permission only. -/
theorem Now.storeFill {os : List Obj} {b : Block} {x : Contents b.parts} {ws : List WrittenField}
    (now : Now s T os V) (g : BlockGiven b E s x) (w : b.use.writes = true) {i : Nat}
    (there : os[i]? = some (fillObj s b ws)) {p : BitVec 64} {off n al : Nat}
    (at_ : p = b.base s + BitVec.ofNat 64 off) {d v : BitVec (n * 8)} (data : d = v)
    (fit : off + n ≤ b.size) (unit : b.align % al = 0) (lane : off % al = 0) (size : n ≤ 2^64)
    (small : b.size ≤ 2^55) (covered : b.loose = false → coveredBy b.parts off n = true)
    (free : FillFree ws off n) :
    SpanAt (InAreas T) p n al ∧ WriteNormalOK E s p n ∧
      Now s T (os.set i (fillObj s b (⟨off, n, v⟩ :: ws)))
        (patch V p n (fun j => d.extractLsb' (8 * j) 8)) := by
  subst at_
  have mem := List.mem_of_getElem? there
  have eff := Versions.Effect.ofWord V (b.base s + BitVec.ofNat 64 off) n d
  have use : b.use ≠ .read := fun h => by rw [h] at w; exact absurd w (by decide)
  have old : FillHolds s b ws V := now.holds _ mem
  refine ⟨g.span (now.mem mem) fit unit lane, g.store use fit, now.store there rfl w fit eff ?_⟩
  refine ⟨old.1.store eff fit small covered, fun q hq => ?_⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨fit, stored_view V _ n data size⟩
  · have away := of_decide_eq_true (List.all_eq_true.mp free q hq)
    have hq' := old.2 q hq
    exact ⟨hq'.1, Versions.wordView.carry hq'.2 (eff.keep (apart_within (b.base s) fit hq'.1 small away))⟩

/-- Turn a `fillObj` into a `blockObj` once every field of `b` has been written. -/
theorem Now.finishFill {os : List Obj} {b : Block} {inside : Inside b.size b.parts} {ws : List WrittenField}
    {y : Contents b.parts} (now : Now s T os V) {i : Nat} (there : os[i]? = some (fillObj s b ws))
    (all : FillHolds s b ws V → Holds V (b.base s) b.parts y) :
    Now s T (os.set i (blockObj s b inside y)) V := by
  obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp there
  refine ⟨?_, now.apart, now.low, ?_, now.rest⟩
  · rw [List.map_set, ← now.areas]
    apply List.ext_getElem (by simp)
    intro k h1 h2
    rw [List.getElem_set]
    split
    · next h => subst h; rw [List.getElem_map, eq]; rfl
    · rfl
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [List.length_set] at hj
    rw [List.getElem_set]
    split
    · have fh := now.holds _ (List.mem_of_getElem? there)
      exact ⟨all fh, fh.1⟩
    · exact now.holds _ (List.getElem_mem hj)

/-- A load of one written field from a `fill` block. Uses the `Normal` grant inside write permission and the value recorded in `ws`. -/
theorem Now.loadFill {os : List Obj} {b : Block} {x : Contents b.parts} {ws : List WrittenField}
    (now : Now s T os V) (g : BlockGiven b E s x) (w : b.use.writes = true)
    (there : fillObj s b ws ∈ os) {p : BitVec 64} {off n al : Nat}
    (at_ : p = b.base s + BitVec.ofNat 64 off) (fit : off + n ≤ b.size)
    (unit : b.align % al = 0) (lane : off % al = 0)
    (idx : Nat) {v : BitVec (n * 8)} (has : ws[idx]? = some ⟨off, n, v⟩) :
    SpanAt (InAreas T) p n al ∧ ReadOK s V p n v := by
  subst at_
  have use : b.use ≠ .read := fun h => by rw [h] at w; exact absurd w (by decide)
  have sub := (g.write use).toNormal.sub off n fit
  have fh : FillHolds s b ws V := now.holds _ there
  exact ⟨g.span (now.mem there) fit unit lane, ⟨fh.field idx has, sub.normal, sub.low⟩⟩

/-- A load of two neighbouring written 32-bit fields from a `fill` block (`ldp w, w`). -/
theorem Now.loadFillPairW {os : List Obj} {b : Block} {x : Contents b.parts} {ws : List WrittenField}
    (now : Now s T os V) (g : BlockGiven b E s x) (w : b.use.writes = true)
    (there : fillObj s b ws ∈ os) {p : BitVec 64} {off : Nat}
    (at_ : p = b.base s + BitVec.ofNat 64 off) (fit : off + 8 ≤ b.size)
    (unit : b.align % 4 = 0) (lane : off % 4 = 0)
    (i1 : Nat) {v1 : BitVec 32} (h1 : ws[i1]? = some ⟨off, 4, v1⟩)
    (i2 : Nat) {v2 : BitVec 32} (h2 : ws[i2]? = some ⟨off + 4, 4, v2⟩) :
    SpanAt (InAreas T) p 8 4 ∧ ReadOK s V p 8 (Pair32.pair8 v1 v2) := by
  subst at_
  have use : b.use ≠ .read := fun h => by rw [h] at w; exact absurd w (by decide)
  have sub := (g.write use).toNormal.sub off 8 fit
  have fh : FillHolds s b ws V := now.holds _ there
  have view := two_words (fh.field i1 h1) (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact fh.field i2 h2)
  exact ⟨g.span (now.mem there) fit unit lane, ⟨view, sub.normal, sub.low⟩⟩

/-- A load of two neighbouring written 64-bit fields from a `fill` block (`ldp x, x`). -/
theorem Now.loadFillPairX {os : List Obj} {b : Block} {x : Contents b.parts} {ws : List WrittenField}
    (now : Now s T os V) (g : BlockGiven b E s x) (w : b.use.writes = true)
    (there : fillObj s b ws ∈ os) {p : BitVec 64} {off : Nat}
    (at_ : p = b.base s + BitVec.ofNat 64 off) (fit : off + 16 ≤ b.size)
    (unit : b.align % 8 = 0) (lane : off % 8 = 0)
    (i1 : Nat) {v1 : BitVec 64} (h1 : ws[i1]? = some ⟨off, 8, v1⟩)
    (i2 : Nat) {v2 : BitVec 64} (h2 : ws[i2]? = some ⟨off + 8, 8, v2⟩) :
    SpanAt (InAreas T) p 16 8 ∧ ReadOK s V p 16 (IsaWitness.Release.Export.SvebM1b.pair16 v1 v2) := by
  subst at_
  have use : b.use ≠ .read := fun h => by rw [h] at w; exact absurd w (by decide)
  have sub := (g.write use).toNormal.sub off 16 fit
  have fh : FillHolds s b ws V := now.holds _ there
  have view := WriteGen.two_longs (fh.field i1 h1) (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact fh.field i2 h2)
  exact ⟨g.span (now.mem there) fit unit lane, ⟨view, sub.normal, sub.low⟩⟩

/-! ## 11. Write-only (`fill`) arrays, element by element -/
/-- A `fill` array of `n` elements whose written elements `ws` (pairs `(index, value)`) hold their values. -/
def FillArrayHolds (s : State) (a : ArrayArg) (n : Nat) (ws : List (Nat × BitVec (a.size * 8))) (V : Bytes) : Prop :=
  ∀ w ∈ ws, w.1 < n ∧ Versions.wordView V (itemAt s a w.1) a.size w.2

/-- The new write at elements `[idx, idx + k)` misses every written element still remembered in `ws`. -/
abbrev FillArrayFree {sz : Nat} (ws : List (Nat × BitVec sz)) (idx k : Nat) : Prop :=
  (ws.all fun w => decide (w.1 + 1 ≤ idx ∨ idx + k ≤ w.1)) = true

theorem FillArrayFree.sub {sz : Nat} {ws : List (Nat × BitVec sz)} {a m a' m' : Nat}
    (h : FillArrayFree ws a m) (lo : a ≤ a') (hi : a' + m' ≤ a + m) : FillArrayFree ws a' m' := by
  simp only [FillArrayFree, List.all_eq_true] at h ⊢
  intro w hw
  have h1 := of_decide_eq_true (h w hw)
  exact decide_eq_true (by omega)

theorem FillArrayFree.cons {sz : Nat} {ws : List (Nat × BitVec sz)} {w : Nat × BitVec sz} {idx k : Nat}
    (head : w.1 + 1 ≤ idx ∨ idx + k ≤ w.1) (tail : FillArrayFree ws idx k) :
    FillArrayFree (w :: ws) idx k := by
  simp only [FillArrayFree, List.all_cons, decide_eq_true head, tail, Bool.and_self]

theorem FillArrayHolds.empty (s : State) (a : ArrayArg) (n : Nat) : FillArrayHolds s a n [] (memory s) :=
  fun _ h => nomatch h

theorem FillArrayHolds.nil (s : State) (a : ArrayArg) (n : Nat) (V : Bytes) : FillArrayHolds s a n [] V :=
  fun _ h => nomatch h

theorem FillArrayHolds.item {a : ArrayArg} {n : Nat} {ws : List (Nat × BitVec (a.size * 8))}
    (h : FillArrayHolds s a n ws V) (k : Nat) {idx : Nat} {val : BitVec (a.size * 8)}
    (there : ws[k]? = some (idx, val)) :
    Versions.wordView V (itemAt s a idx) a.size val :=
  (h _ (List.mem_of_getElem? there)).2

theorem FillArrayHolds.pick {a : ArrayArg} {n : Nat} {ws : List (Nat × BitVec (a.size * 8))}
    (h : FillArrayHolds s a n ws V) (is : List Nat) {ws' : List (Nat × BitVec (a.size * 8))}
    (e : is.filterMap (fun i => ws[i]?) = ws') :
    FillArrayHolds s a n ws' V := by
  subst e
  intro w hw
  obtain ⟨i, _, there⟩ := List.mem_filterMap.mp hw
  exact h w (List.mem_of_getElem? there)

theorem FillArrayHolds.cons {a : ArrayArg} {n : Nat} {ws : List (Nat × BitVec (a.size * 8))}
    (h : FillArrayHolds s a n ws V) {idx : Nat} {val : BitVec (a.size * 8)}
    (hi : idx < n) (view : Versions.wordView V (itemAt s a idx) a.size val) :
    FillArrayHolds s a n ((idx, val) :: ws) V := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact ⟨hi, view⟩
  · exact h w hw

theorem FillArrayHolds.ofWords {a : ArrayArg} {n : Nat} {new : List (BitVec (a.size * 8))}
    (len : new.length = n) (words : StoreLoop.Words V (a.place.address s) a.size new)
    {idx : Nat} (hi : idx < n) :
    Versions.wordView V (itemAt s a idx) a.size (new.getD idx 0) := by
  have w := words idx (len.symm ▸ hi)
  rw [← List.getD_eq_getElem?_getD] at w
  exact w

/-- Object for a fixed-length `outArray` while its elements are being filled one by one. Same area as `arrayObj`. -/
def fillArrayObj (s : State) (a : ArrayArg) (n : Nat) (ws : List (Nat × BitVec (a.size * 8))) : Obj :=
  ⟨⟨a.use.writes, a.place.address s, a.size * n⟩, FillArrayHolds s a n ws, fun same old w hw => by
    have h := old w hw
    exact ⟨h.1, Versions.wordView.carry h.2 (same.slice (a.size * w.1) a.size (by simpa using items_fit (size := a.size) (k := 1) h.1))⟩⟩

theorem fillArrayObj_same (s : State) (a : ArrayArg) (n : Nat) {ws ws' : List (Nat × BitVec (a.size * 8))} (h : ws = ws') :
    fillArrayObj s a n ws = fillArrayObj s a n ws' := fillArrayObj.congr_simp s s rfl a n n rfl ws ws' h

theorem fillArrayObj_area (s : State) (a : ArrayArg) (n : Nat) (ws : List (Nat × BitVec (a.size * 8))) :
    (fillArrayObj s a n ws).area = ⟨a.use.writes, a.place.address s, a.size * n⟩ := by rw [fillArrayObj.eq_1]

/-- Drop or reorder written elements of `fillArrayObj` at index `k` (for overwriting an element or matching a cut). -/
theorem Now.pickFillArray {os : List Obj} {a : ArrayArg} {n : Nat} {ws ws' : List (Nat × BitVec (a.size * 8))}
    (now : Now s T os V) {k : Nat} (there : os[k]? = some (fillArrayObj s a n ws))
    (is : List Nat) (e : is.filterMap (fun j => ws[j]?) = ws') :
    Now s T (os.set k (fillArrayObj s a n ws')) V := by
  obtain ⟨hk, eq⟩ := List.getElem?_eq_some_iff.mp there
  refine ⟨?_, now.apart, now.low, ?_, now.rest⟩
  · rw [List.map_set, ← now.areas]
    apply List.ext_getElem (by simp)
    intro j h1 h2
    rw [List.getElem_set]
    split
    · next h => subst h; rw [List.getElem_map, eq]; rfl
    · rfl
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [List.length_set] at hj
    rw [List.getElem_set]
    split
    · exact (now.holds _ (List.mem_of_getElem? there)).pick is e
    · exact now.holds _ (List.getElem_mem hj)

/-- A store of one element into a `fill` array. Uses write permission only. -/
theorem Now.storeFillArray {os : List Obj} {a : ArrayArg} {xs : List (BitVec (a.size * 8))}
    {ws : List (Nat × BitVec (a.size * 8))}
    (now : Now s T os V) (g : ArrayGiven a E s xs) (w : a.use.writes = true) {k : Nat}
    (there : os[k]? = some (fillArrayObj s a xs.length ws)) {p : BitVec 64} {i : Nat}
    (at_ : p = itemAt s a i) (hi : i < xs.length) {d v : BitVec (a.size * 8)} (data : d = v)
    (size : a.size ≤ 2^64) (free : FillArrayFree ws i 1) :
    SpanAt (InAreas T) p a.size a.size ∧ WriteNormalOK E s p a.size ∧
      Now s T (os.set k (fillArrayObj s a xs.length ((i, v) :: ws)))
        (patch V p a.size (fun j => d.extractLsb' (8 * j) 8)) := by
  subst at_
  have mem := List.mem_of_getElem? there
  have eff := Versions.Effect.ofWord V (itemAt s a i) a.size d
  have use : a.use ≠ .read := fun h => by rw [h] at w; exact absurd w (by decide)
  have old : FillArrayHolds s a xs.length ws V := now.holds _ mem
  have fit_i : a.size * i + a.size ≤ a.size * xs.length := by simpa using items_fit (size := a.size) (k := 1) hi
  refine ⟨by simpa using item_span g (now.mem mem) (k := 1) hi, g.store use hi, now.store there rfl w fit_i eff ?_⟩
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨hi, stored_view V _ _ data size⟩
  · have away := of_decide_eq_true (List.all_eq_true.mp free q hq)
    have hq' := old q hq
    have fit_q : a.size * q.1 + a.size ≤ a.size * xs.length := by simpa using items_fit (size := a.size) (k := 1) hq'.1
    have disj : a.size * q.1 + a.size ≤ a.size * i ∨ a.size * i + a.size ≤ a.size * q.1 := by
      rcases away with h1 | h2
      · left; simpa [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left a.size h1
      · right; simpa [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left a.size h2
    have small : a.size * xs.length ≤ 2^55 := by have := g.low; omega
    exact ⟨hq'.1, Versions.wordView.carry hq'.2 (eff.keep (apart_within (a.place.address s) fit_i fit_q small disj))⟩

theorem words_suffix_nil {a : ArrayArg} {j : Nat} :
    ∀ (i : Nat), i < ([] : List (BitVec (a.size * 8))).length →
      Versions.wordView V (itemAt s a (j + i)) a.size (([] : List (BitVec (a.size * 8)))[i]?.getD 0) :=
  fun _ h => nomatch h

theorem words_suffix_cons {a : ArrayArg} {j : Nat} {v : BitVec (a.size * 8)} {vs : List (BitVec (a.size * 8))}
    (head : Versions.wordView V (itemAt s a j) a.size v)
    (tail : ∀ (i : Nat), i < vs.length →
      Versions.wordView V (itemAt s a (j + 1 + i)) a.size (vs[i]?.getD 0)) :
    ∀ (i : Nat), i < (v :: vs).length →
      Versions.wordView V (itemAt s a (j + i)) a.size ((v :: vs)[i]?.getD 0) := by
  intro i hi
  cases i with
  | zero => simpa using head
  | succ i =>
    have := tail i (Nat.lt_of_succ_lt_succ hi)
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- Turn a `fillArrayObj` into an `arrayObj` once every element `0 .. n - 1` has been written. -/
theorem Now.finishFillArray {os : List Obj} {a : ArrayArg} {n : Nat}
    {ws : List (Nat × BitVec (a.size * 8))} {ys : List (BitVec (a.size * 8))}
    (now : Now s T os V) {k : Nat} (there : os[k]? = some (fillArrayObj s a n ws))
    (len : ys.length = n)
    (all : FillArrayHolds s a n ws V →
      ∀ (i : Nat), i < ys.length → Versions.wordView V (itemAt s a (0 + i)) a.size (ys[i]?.getD 0)) :
    Now s T (os.set k (arrayObj s a n ys)) V := by
  obtain ⟨hk, eq⟩ := List.getElem?_eq_some_iff.mp there
  refine ⟨?_, now.apart, now.low, ?_, now.rest⟩
  · rw [List.map_set, ← now.areas]
    apply List.ext_getElem (by simp)
    intro j h1 h2
    rw [List.getElem_set]
    split
    · next h => subst h; rw [List.getElem_map, eq]; rfl
    · rfl
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [List.length_set] at hj
    rw [List.getElem_set]
    split
    · have fh := now.holds _ (List.mem_of_getElem? there)
      exact ⟨len, fun i hi => by simpa [itemAt] using all fh i hi⟩
    · exact now.holds _ (List.getElem_mem hj)

/-- A load of one written element from a `fill` array. Uses the `Normal` grant inside write permission and the value recorded in `ws`. -/
theorem Now.loadFillArray {os : List Obj} {a : ArrayArg} {xs : List (BitVec (a.size * 8))}
    {ws : List (Nat × BitVec (a.size * 8))}
    (now : Now s T os V) (g : ArrayGiven a E s xs) (w : a.use.writes = true)
    (there : fillArrayObj s a xs.length ws ∈ os) {p : BitVec 64} {i : Nat}
    (at_ : p = itemAt s a i) (hi : i < xs.length)
    (idx : Nat) {v : BitVec (a.size * 8)} (has : ws[idx]? = some (i, v)) :
    SpanAt (InAreas T) p a.size a.size ∧ ReadOK s V p a.size v := by
  subst at_
  have use : a.use ≠ .read := fun h => by rw [h] at w; exact absurd w (by decide)
  have fit : a.size * i + a.size ≤ a.size * xs.length := by simpa using items_fit (size := a.size) (k := 1) hi
  have sub := (g.write use).toNormal.sub (a.size * i) a.size fit
  have fh : FillArrayHolds s a xs.length ws V := now.holds _ there
  exact ⟨by simpa using item_span g (now.mem there) (k := 1) hi, ⟨fh.item idx has, sub.normal, sub.low⟩⟩

/-- A load of two neighbouring written 32-bit elements from a `fill` array (`ldp w, w`). -/
theorem Now.loadFillArrayPairW {os : List Obj} {place : Place} {length : Length} {use_ : Use}
    {xs : List (BitVec (4 * 8))} {ws : List (Nat × BitVec (4 * 8))}
    (now : Now s T os V) (g : ArrayGiven ⟨4, place, length, use_⟩ E s xs) (w : use_.writes = true)
    (there : fillArrayObj s ⟨4, place, length, use_⟩ xs.length ws ∈ os) {p : BitVec 64} {i : Nat}
    (at_ : p = itemAt s ⟨4, place, length, use_⟩ i) (hi : i + 1 < xs.length)
    (i1 : Nat) {v1 : BitVec 32} (h1 : ws[i1]? = some (i, v1))
    (i2 : Nat) {v2 : BitVec 32} (h2 : ws[i2]? = some (i + 1, v2)) :
    SpanAt (InAreas T) p 8 4 ∧ ReadOK s V p 8 (Pair32.pair8 v1 v2) := by
  subst at_
  have use : use_ ≠ .read := fun h => by rw [h] at w; exact absurd w (by decide)
  have fit : 4 * i + 8 ≤ 4 * xs.length := by
    have := items_fit (size := 4) (i := i) (k := 2) (n := xs.length) (by omega)
    omega
  have sub := (g.write use).toNormal.sub (4 * i) 8 fit
  have fh : FillArrayHolds s ⟨4, place, length, use_⟩ xs.length ws V := now.holds _ there
  have view := two_words (fh.item i1 h1) (by
    have h := fh.item i2 h2
    rw [← itemAt_add (k := 1)] at h
    exact h)
  exact ⟨by simpa using item_span g (now.mem there) (k := 2) (by omega), ⟨view, sub.normal, sub.low⟩⟩

/-- A load of two neighbouring written 64-bit elements from a `fill` array (`ldp x, x`). -/
theorem Now.loadFillArrayPairX {os : List Obj} {place : Place} {length : Length} {use_ : Use}
    {xs : List (BitVec (8 * 8))} {ws : List (Nat × BitVec (8 * 8))}
    (now : Now s T os V) (g : ArrayGiven ⟨8, place, length, use_⟩ E s xs) (w : use_.writes = true)
    (there : fillArrayObj s ⟨8, place, length, use_⟩ xs.length ws ∈ os) {p : BitVec 64} {i : Nat}
    (at_ : p = itemAt s ⟨8, place, length, use_⟩ i) (hi : i + 1 < xs.length)
    (i1 : Nat) {v1 : BitVec 64} (h1 : ws[i1]? = some (i, v1))
    (i2 : Nat) {v2 : BitVec 64} (h2 : ws[i2]? = some (i + 1, v2)) :
    SpanAt (InAreas T) p 16 8 ∧ ReadOK s V p 16 (IsaWitness.Release.Export.SvebM1b.pair16 v1 v2) := by
  subst at_
  have use : use_ ≠ .read := fun h => by rw [h] at w; exact absurd w (by decide)
  have fit : 8 * i + 16 ≤ 8 * xs.length := by
    have := items_fit (size := 8) (i := i) (k := 2) (n := xs.length) (by omega)
    omega
  have sub := (g.write use).toNormal.sub (8 * i) 16 fit
  have fh : FillArrayHolds s ⟨8, place, length, use_⟩ xs.length ws V := now.holds _ there
  have view := WriteGen.two_longs (fh.item i1 h1) (by
    have h := fh.item i2 h2
    rw [← itemAt_add (k := 1)] at h
    exact h)
  exact ⟨by simpa using item_span g (now.mem there) (k := 2) (by omega), ⟨view, sub.normal, sub.low⟩⟩

/-! ## 12. Write-only (`fill`) arrays, filled sequentially from 0 by a loop -/
/-- A `fill` array of `n` elements whose prefix `0 .. ys.length - 1` has been written with values `ys`. -/
structure PrefixHolds (s : State) (a : ArrayArg) (n : Nat) (ys : List (BitVec (a.size * 8))) (V : Bytes) : Prop where
  le : ys.length ≤ n
  words : StoreLoop.Words V (a.place.address s) a.size ys

theorem PrefixHolds.empty (s : State) (a : ArrayArg) (n : Nat) : PrefixHolds s a n [] (memory s) :=
  ⟨Nat.zero_le n, fun _ h => nomatch h⟩

/-- Object for an `outArray` filled sequentially from element 0 by a loop. Same area as `arrayObj`. -/
def prefixObj (s : State) (a : ArrayArg) (n : Nat) (ys : List (BitVec (a.size * 8))) : Obj :=
  ⟨⟨a.use.writes, a.place.address s, a.size * n⟩, fun V => PrefixHolds s a n ys V, fun same old =>
    ⟨old.le, fun i hi => (old.words i hi).carry (same.slice (a.size * i) a.size (by
      have hi' : i < n := Nat.lt_of_lt_of_le hi old.le
      simpa using items_fit (size := a.size) (k := 1) hi'))⟩⟩

theorem prefixObj_same (s : State) (a : ArrayArg) (n : Nat) {ys ys' : List (BitVec (a.size * 8))} (h : ys = ys') :
    prefixObj s a n ys = prefixObj s a n ys' := prefixObj.congr_simp s s rfl a n n rfl ys ys' h

theorem prefixObj_area (s : State) (a : ArrayArg) (n : Nat) (ys : List (BitVec (a.size * 8))) :
    (prefixObj s a n ys).area = ⟨a.use.writes, a.place.address s, a.size * n⟩ := by rw [prefixObj.eq_1]

/-- A sequential store of the next element `i = ys.length` into a `prefixObj`. Uses write permission only. -/
theorem Now.storePrefix {os : List Obj} {a : ArrayArg} {xs ys : List (BitVec (a.size * 8))}
    (now : Now s T os V) (g : ArrayGiven a E s xs) (w : a.use.writes = true) {k : Nat}
    (there : os[k]? = some (prefixObj s a xs.length ys)) {p : BitVec 64} {i : Nat}
    (at_ : p = itemAt s a i) (atEnd : i = ys.length) (hi : i < xs.length)
    {d v : BitVec (a.size * 8)} (data : d = v) (size : a.size ≤ 2^64) :
    SpanAt (InAreas T) p a.size a.size ∧ WriteNormalOK E s p a.size ∧
      Now s T (os.set k (prefixObj s a xs.length (ys ++ [v])))
        (patch V p a.size (fun j => d.extractLsb' (8 * j) 8)) := by
  subst at_
  have mem := List.mem_of_getElem? there
  have eff := Versions.Effect.ofWord V (itemAt s a i) a.size d
  have use : a.use ≠ .read := fun h => by rw [h] at w; exact absurd w (by decide)
  have old : PrefixHolds s a xs.length ys V := now.holds _ mem
  have fit_i : a.size * i + a.size ≤ a.size * xs.length := by simpa using items_fit (size := a.size) (k := 1) hi
  refine ⟨by simpa using item_span g (now.mem mem) (k := 1) hi, g.store use hi, now.store there rfl w fit_i eff ?_⟩
  refine ⟨by rw [List.length_append]; simp only [List.length_singleton]; omega, fun j hj => ?_⟩
  rw [List.length_append, List.length_singleton] at hj
  by_cases hlt : j < ys.length
  · have get_eq : ((ys ++ [v])[j]?.getD 0) = (ys[j]?.getD 0) := by
      rw [List.getElem?_append_left hlt]
    rw [get_eq]
    have fit_j : a.size * j + a.size ≤ a.size * xs.length := by
      simpa using items_fit (size := a.size) (k := 1) (show j < xs.length by omega)
    have disj : a.size * j + a.size ≤ a.size * i ∨ a.size * i + a.size ≤ a.size * j :=
      Or.inl (by simpa [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left a.size (show j + 1 ≤ i by omega))
    have small : a.size * xs.length ≤ 2^55 := by have := g.low; omega
    exact Versions.wordView.carry (old.words j hlt) (eff.keep (apart_within (a.place.address s) fit_i fit_j small disj))
  · have jeq : j = ys.length := by omega
    subst jeq
    have get_eq : ((ys ++ [v])[ys.length]?.getD 0) = v := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    rw [get_eq, ← atEnd]
    exact stored_view V _ _ data size

/-- Turn a `prefixObj` into an `arrayObj` once every element `0 .. n - 1` has been written (`ys.length = n`). -/
theorem Now.finishPrefix {os : List Obj} {a : ArrayArg} {n : Nat} {ys : List (BitVec (a.size * 8))}
    (now : Now s T os V) {k : Nat} (there : os[k]? = some (prefixObj s a n ys))
    (full : ys.length = n) :
    Now s T (os.set k (arrayObj s a n ys)) V := by
  obtain ⟨hk, eq⟩ := List.getElem?_eq_some_iff.mp there
  refine ⟨?_, now.apart, now.low, ?_, now.rest⟩
  · rw [List.map_set, ← now.areas]
    apply List.ext_getElem (by simp)
    intro j h1 h2
    rw [List.getElem_set]
    split
    · next h => subst h; rw [List.getElem_map, eq]; rfl
    · rfl
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    rw [List.length_set] at hj
    rw [List.getElem_set]
    split
    · exact ⟨full, (now.holds _ (List.mem_of_getElem? there)).words⟩
    · exact now.holds _ (List.getElem_mem hj)

end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
