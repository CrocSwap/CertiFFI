/- SPDX-License-Identifier: Apache-2.0 -/
module
public meta import Lean.Elab.Tactic
public import CertiFFI.Card.Entry.CallSafety.WorksRules
public import CertiFFI.Card.Entry.CallSafety.ReverseValue
public import CertiFFI.Card.Entry.CallSafety.BranchValue
public import CertiFFI.Card.Entry.CallSafety.LoopBranch
public import CertiFFI.Card.Entry.CallSafety.PlatformOutput
public import CertiFFI.Card.Entry.CallSafety.DivideValue

/-! What every generated proof of a function that writes one struct uses: checks that are made once, the value of a field, one lemma for each kind
of store, and the tactics for "the code computes what the model says". After a store the memory is again just "a memory that holds these contents". -/
@[expose] public noncomputable section
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen

/-! ## Checks that are made once
The kernel needs about 12 s for the first word, or the first byte, of such a check and very little for each further one. So one check for all. -/
theorem edge_of {text : Listing.Text} {i target : Nat} {imm : BitVec 19}
    (place : decide (i + 1 < text.count ∧ target < text.count ∧
      Table.destination (BitVec.ofNat 64 (4 * i)) imm = BitVec.ofNat 64 (4 * target)) = true)
    (goes : wordContinuesOk (text.words i) = true) (plain : decide ((text.words i).extractLsb' 12 20 ≠ 0xD69F0#20) = true) :
    Loop.edgeOK text i target imm = true := by
  show (_ && _ && _) = true
  rw [place, goes, plain]; rfl
theorem range_part {m : Platform.Linked.Mapping} {base n a k : Nat} (h : m.rangeOK base n = true) (low : base ≤ a) (high : a + k ≤ base + n) :
    m.rangeOK a k = true := by
  simp only [Platform.Linked.Mapping.rangeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h ⊢
  refine ⟨⟨h.1.1, by omega⟩, fun j hj => ?_⟩
  have := h.2 (a - base + j) (by omega)
  rwa [show base + (a - base + j) = a + j by omega] at this
theorem range_of_output {m : Platform.Linked.Mapping} {base n : Nat} (h : m.outputOK base n = true) : m.rangeOK base n = true := by
  simp only [Platform.Linked.Mapping.outputOK, Bool.and_eq_true] at h
  exact h.1.2

/-! ## The value of one field -/
theorem low_bits {n m : Nat} (x : BitVec m) : x.extractLsb' 0 n = x.setWidth n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth]
theorem back {n m : Nat} (h : n ≤ m) (x : BitVec n) : (x.setWidth m).setWidth n = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := Nat.pow_le_pow_right (n := 2) (by decide) h
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (a := x.toNat) (b := 2 ^ m) (by omega), Nat.mod_eq_of_lt (by omega)]
theorem between {n m k : Nat} (h : n ≤ m) (x : BitVec n) : (x.setWidth m).setWidth k = x.setWidth k := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := Nat.pow_le_pow_right (n := 2) (by decide) h
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (a := x.toNat) (b := 2 ^ m) (by omega)]
theorem wide_zero {n m : Nat} (h : n ≤ m) (x : BitVec n) : (x.setWidth m = 0#m) = (x = 0#n) := by
  apply propext
  constructor
  · intro e
    have := congrArg (BitVec.setWidth n) e
    rw [back h] at this
    simpa using this
  · intro e; subst e; simp
theorem wide_nat {n m : Nat} (h : n ≤ m) (x : BitVec n) : (x.setWidth m).toNat = x.toNat := by
  have := x.isLt
  have := Nat.pow_le_pow_right (n := 2) (by decide) h
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
theorem one {α : Type} (a : α) : (#v[a])[0] = a := rfl
theorem one_ext {α : Type} {v w : Vector α 1} (h : v[0] = w[0]) : v = w := by
  apply Vector.ext
  intro i hi
  obtain rfl : i = 0 := by omega
  exact h
theorem one_eta {α : Type} (v : Vector α 1) : #v[v[0]] = v := one_ext rfl
/-! ## Bit by bit -/
theorem each_bit {n : Nat} {x y : BitVec n} (h : ∀ i, i < n → x.getLsbD i = y.getLsbD i) : x = y :=
  BitVec.eq_of_getLsbD_eq fun i hi => h i hi
theorem below_zero (P : Nat → Prop) : ∀ i, i < 0 → P i := fun _ h => absurd h (Nat.not_lt_zero _)
theorem below_step {P : Nat → Prop} {n : Nat} (less : ∀ i, i < n → P i) (last : P n) : ∀ i, i < n + 1 → P i := fun i h =>
  (Nat.lt_succ_iff_lt_or_eq.mp h).elim (less i) (fun e => e ▸ last)
/-- `REV` of a W or an X register as the plain term that a model can use. -/
theorem rev_w (x : BitVec 64) : Scalar.reverseValue false x = (StoreLoop.reverse32 (x.setWidth 32)).setWidth 64 := by
  have h := StoreLoop.Low.rev32 (k := 64) (x := x) (Nat.le_refl _) rfl
  rwa [BitVec.setWidth_eq] at h
theorem rev_x (x : BitVec 64) : Scalar.reverseValue true x = StoreLoop.reverse64 x := by
  have h := StoreLoop.Low.rev64 (k := 64) (x := x) (BitVec.setWidth_eq x)
  rwa [BitVec.setWidth_eq, BitVec.setWidth_eq] at h

/-! `min` and `max` as decisions; a division by a power of two as a shift. -/
theorem min_is {n : Nat} (x y : BitVec n) : min x y = if x ≤ y then x else y := rfl
theorem max_is {n : Nat} (x y : BitVec n) : max x y = if x ≤ y then y else x := rfl
theorem div_two {n : Nat} (x d : BitVec n) (h : d.toNat = 2 ^ Nat.log2 d.toNat) : x / d = x >>> Nat.log2 d.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← h]
theorem mul_two {n : Nat} (x d : BitVec n) (h : d.toNat = 2 ^ Nat.log2 d.toNat) : x * d = x <<< Nat.log2 d.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← h]
theorem mod_two {n : Nat} (x d : BitVec n) (h : d.toNat = 2 ^ Nat.log2 d.toNat) : x % d = x &&& (d - 1#n) := by
  have pos : 0 < d.toNat := by rw [h]; exact Nat.two_pow_pos _
  have less := d.isLt
  have e : (d - 1#n).toNat = d.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; exact Nat.le_trans (Nat.mod_le _ _) pos), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_and, e, h, Nat.and_two_pow_sub_one_eq_mod]

open Lean Elab Tactic in
/-- `within n do t`: runs `t` with a limit of its own (n thousand heartbeats) and fails when it is reached, so that the next attempt gets its turn
and the author sees an open goal, not a time-out. What an attempt used still counts against the limit of the whole declaration: in `write_gen_cell`
the limits add up to 280 million heartbeats for one goal that stays open. With many open goals in one theorem (about 7 at a limit of 2000 million)
the declaration can therefore end with a time-out first. -/
elab "within " n:num " do " t:tactic : tactic => do
  let before ← saveState
  let failed ← tryCatchRuntimeEx
    (do withTheReader Core.Context (fun c => { c with maxHeartbeats := n.getNat * 1000 }) (withCurrHeartbeats (evalTactic t)); pure false)
    (fun _ => pure true)
  if failed then
    before.restore
    throwError "no proof within the limit"

/-- For masks, shifts, fields and rotations by a fixed number: one goal for each bit. -/
macro "write_gen_bits" : tactic => `(tactic|
  (refine each_bit ?_
   repeat (first | exact below_zero _ | refine below_step ?_ ?_)
   all_goals (simp [BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft, BitVec.getLsbD_append, BitVec.getLsbD_signExtend,
     BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ofNat, StoreLoop.reverse32, StoreLoop.reverse64] <;> grind)))
/-- Products, quotients and remainders of powers of two as shifts and masks. This can already close the goal. -/
macro "write_gen_powers" : tactic => `(tactic|
  simp (disch := decide) only [div_two, mul_two, mod_two, BitVec.reduceToNat, Nat.reduceLog2, BitVec.reduceSub])

/-- `write_gen_cell [model, value] [names]`: unfold the model, remove the detours, split every `if` WHILE the fields are still closed (afterwards
`split` cannot enter: the type of a struct is then hidden behind `Contents`), then open the fields and close each case. What stays open is shown.
The first `simp only` does not use `eq_self`: for two fields of closed structs that proof can make the kernel compare the whole structs, which takes
many minutes for a wrong model of a struct with 16 fields. The second one, with the fields open, uses it. -/
macro "write_gen_cell" "[" ms:Lean.Parser.Tactic.simpLemma,* "]" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (try simp (disch := decide) only [-eq_self, $ms,*, rev_w, rev_x, min_is, max_is, low_bits, back, between, wide_zero, wide_nat, BitVec.setWidth_eq, BitVec.reduceSetWidth]
   repeat' split
   all_goals try simp (disch := decide) only [$ts,*, one] at *
   all_goals first | done | (within 20000 do rfl) | (within 40000 do bv_omega) | (within 20000 do (write_gen_powers; done)) | (within 100000 do ((try write_gen_powers); write_gen_bits)) | (within 40000 do (simp_all; done)) | (within 60000 do (grind; done)) | skip))

/-- The place of a store into an array lies inside. The premises: the length, `requires`, and the conditions on the way to the store. -/
macro "write_gen_index" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (try simp (disch := decide) only [$ts,*, one, low_bits, back, between, wide_nat, BitVec.setWidth_eq] at *
   first | done | omega | bv_omega | skip))

/-! ## One store -/
open IsaWitness.Forms.Impl.LdstKit in
theorem data_w (g : Vector (BitVec 64) 31) (r : BitVec 5) (h : r.toNat < 31) {v : BitVec 64} (e : g[r.toNat] = v) :
    Sail.BitVec.castWidth (m := 4 * 8) (storeData 32 r (KitL1.onGpr g)) = v.extractLsb' 0 32 :=
  (Sail.BitVec.castWidth_eq _).trans ((stored_w g r h).trans (congrArg (fun z : BitVec 64 => z.extractLsb' 0 32) e))
open IsaWitness.Forms.Impl.LdstKit in
theorem data_x (g : Vector (BitVec 64) 31) (r : BitVec 5) (h : r.toNat < 31) {v : BitVec 64} (e : g[r.toNat] = v) :
    Sail.BitVec.castWidth (m := 8 * 8) (storeData 64 r (KitL1.onGpr g)) = v :=
  (Sail.BitVec.castWidth_eq _).trans ((stored_x g r h).trans e)
open IsaWitness.Forms.Impl.LdstKit in
theorem data_b (g : Vector (BitVec 64) 31) (r : BitVec 5) (h : r.toNat < 31) {v : BitVec 64} (e : g[r.toNat] = v) :
    Sail.BitVec.castWidth (m := 1 * 8) (storeData 8 r (KitL1.onGpr g)) = v.extractLsb' 0 8 :=
  (Sail.BitVec.castWidth_eq _).trans ((stored_byte g r h).trans (congrArg (fun z : BitVec 64 => z.extractLsb' 0 8) e))

open IsaWitness.Forms.Impl.LdstKit in
theorem data_h (g : Vector (BitVec 64) 31) (r : BitVec 5) (h : r.toNat < 31) {v : BitVec 64} (e : g[r.toNat] = v) :
    Sail.BitVec.castWidth (m := 2 * 8) (storeData 16 r (KitL1.onGpr g)) = v.extractLsb' 0 16 := by
  subst e
  refine (Sail.BitVec.castWidth_eq _).trans ?_
  simp only [storeData, Nat.ne_of_lt h, ↓reduceIte, KitL1.onGpr, Vector.getElem?_eq_getElem h, Option.getD_some]
  rfl

/-! ### Two registers at once (`stp`): one store of both halves -/
open IsaWitness.Forms.Impl.LdstKit in
theorem half_w (g : Vector (BitVec 64) 31) (r : BitVec 5) (h : r.toNat < 31) {v : BitVec 64} (e : g[r.toNat] = v) :
    storeData 32 r (KitL1.onGpr g) = v.extractLsb' 0 32 :=
  (stored_w g r h).trans (congrArg (fun z : BitVec 64 => z.extractLsb' 0 32) e)
open IsaWitness.Forms.Impl.LdstKit in
theorem half_x (g : Vector (BitVec 64) 31) (r : BitVec 5) (h : r.toNat < 31) {v : BitVec 64} (e : g[r.toNat] = v) :
    storeData 64 r (KitL1.onGpr g) = v := (stored_x g r h).trans e
theorem two_w {a b x y : BitVec 32} (hx : a = x) (hy : b = y) : (KitStp.stpLEW a b : BitVec (8 * 8)) = Pair32.pair8 x y := by
  subst hx hy
  unfold KitStp.stpLEW Pair32.pair8
  rfl
theorem two_x {a b x y : BitVec 64} (hx : a = x) (hy : b = y) : (KitStp.stpLE a b : BitVec (16 * 8)) = SvebM1b.pair16 x y := by
  subst hx hy
  exact stp_pair a b
theorem two_w_lo (x y : BitVec 32) : (Pair32.pair8 x y).extractLsb' 0 32 = x := BitVec.extractLsb'_append_eq_right
theorem two_w_hi (x y : BitVec 32) : (Pair32.pair8 x y).extractLsb' 32 32 = y := BitVec.extractLsb'_append_eq_left
theorem two_x_lo (x y : BitVec 64) : (SvebM1b.pair16 x y).extractLsb' 0 64 = x := BitVec.extractLsb'_append_eq_right
theorem two_x_hi (x y : BitVec 64) : (SvebM1b.pair16 x y).extractLsb' 64 64 = y := BitVec.extractLsb'_append_eq_left

/-- Two loads of 8 bytes side by side, as one of 16 (`ldp`). -/
theorem two_longs {V : Bytes} {p : BitVec 64} {x y : BitVec 64} (lo : Versions.wordView V p 8 x)
    (hi : Versions.wordView V (p + BitVec.ofNat 64 8) 8 y) : Versions.wordView V p 16 (SvebM1b.pair16 x y) := by
  refine wordView_join (n := 8) (m := 8) rfl ?_ ?_
  · show Versions.wordView V p 8 ((SvebM1b.pair16 x y).extractLsb' 0 64)
    rw [two_x_lo]; exact lo
  · show Versions.wordView V (p + BitVec.ofNat 64 8) 8 ((SvebM1b.pair16 x y).extractLsb' 64 64)
    rw [two_x_hi]; exact hi
/-- The model gives the struct back, and it is `v`. -/
theorem some_of {α : Type} {m : Option α} {d v : α} (there : m.isSome = true) (e : v = m.getD d) : some v = m := by
  cases m with
  | none => exact nomatch there
  | some w => exact congrArg some e

/-- A store into the block. `p`: the address as the instruction computes it; `d`: the number as the instruction stores it. -/
theorem struct_store {b : Block} {s : State} {V : Bytes} {all : List Area} {x y : Contents b.parts} {p : BitVec 64} {off n : Nat}
    {d v : BitVec (n * 8)} (addr : p = b.base s + BitVec.ofNat 64 off) (data : d = v) (old : BlockHolds s b V x)
    (rest : OthersUnchanged s all V) (mem : (⟨true, b.base s, b.size⟩ : Area) ∈ all) (size : n ≤ 2 ^ 64) (fit : off + n ≤ b.size)
    (small : b.size ≤ 2^55) (inside : Inside b.size b.parts) (covered : b.loose = false → coveredBy b.parts off n = true)
    (up : Updated off n v b.parts x y) :
    BlockHolds s b (patch V p n (fun j => d.extractLsb' (8 * j) 8)) y ∧
      OthersUnchanged s all (patch V p n (fun j => d.extractLsb' (8 * j) 8)) := by
  subst addr
  have eff := Versions.Effect.ofWord V (b.base s + BitVec.ofNat 64 off) n d
  exact ⟨old.store eff (stored_view V _ n data size) fit small inside covered up, rest.store mem rfl fit eff⟩

/-! ## A struct and an array whose pointer and length are fields of the struct -/
/-- The areas: no stack, the struct, the array with `n` elements. -/
noncomputable abbrev areas2 (s : State) (b : Block) (a : ArrayArg) (n : Nat) : List Area :=
  [⟨true, below s 0, 0⟩, ⟨true, b.base s, b.size⟩, ⟨true, a.place.address s, a.size * n⟩]
theorem inside_struct (s : State) (b : Block) (a : ArrayArg) (n : Nat) : (⟨true, b.base s, b.size⟩ : Area) ∈ areas2 s b a n :=
  List.Mem.tail _ (List.Mem.head _)
theorem inside_array (s : State) (b : Block) (a : ArrayArg) (n : Nat) : (⟨true, a.place.address s, a.size * n⟩ : Area) ∈ areas2 s b a n :=
  List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

/-- A store into the struct, beside an array that lies apart. -/
theorem struct_store_beside {b : Block} {a : ArrayArg} {s : State} {V : Bytes} {k : Nat} {ys : List (BitVec (a.size * 8))} {x y : Contents b.parts}
    {p : BitVec 64} {off n : Nat} {d v : BitVec (n * 8)} (addr : p = b.base s + BitVec.ofNat 64 off) (data : d = v) (old : BlockHolds s b V x)
    (rest : OthersUnchanged s (areas2 s b a k) V) (arr : ArrayHolds s a V k ys) (sep : ApartAll [] (areas2 s b a k))
    (low1 : (b.base s).toNat + b.size ≤ 2^55) (low2 : (a.place.address s).toNat + a.size * k ≤ 2^55)
    (size : n ≤ 2 ^ 64) (fit : off + n ≤ b.size)
    (small : b.size ≤ 2^55) (inside : Inside b.size b.parts) (covered : b.loose = false → coveredBy b.parts off n = true)
    (up : Updated off n v b.parts x y) :
    BlockHolds s b (patch V p n (fun j => d.extractLsb' (8 * j) 8)) y ∧
      OthersUnchanged s (areas2 s b a k) (patch V p n (fun j => d.extractLsb' (8 * j) 8)) ∧
      ArrayHolds s a (patch V p n (fun j => d.extractLsb' (8 * j) 8)) k ys := by
  have both := struct_store addr data old rest (inside_struct s b a k) size fit small inside covered up
  refine ⟨both.1, both.2, ?_⟩
  subst addr
  exact arr.away (Versions.Effect.ofWord V (b.base s + BitVec.ofNat 64 off) n d)
    (sep.store (i := 1) (j := 2) (by show 1 < 3; decide) (by show 2 < 3; decide) (by decide) rfl
      (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩) low1 low2 (off := off) (n := n) fit)

/-- The address `base + index`, for elements of one byte. -/
theorem array_address {base start root r i : BitVec 64} (hb : base = root) (hs : start = root) (hi : r = i) :
    base + r = start + BitVec.ofNat 64 (1 * i.toNat) := by
  subst hb hi
  rw [hs, Nat.one_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The same for an index of 32 bits, which the store itself widens (UXTW). -/
theorem array_address_narrow {base start root r x i : BitVec 64} (hb : base = root) (hs : start = root) (hr : r = x)
    (hi : (x.setWidth 32).setWidth 64 = i) :
    base + AddSubExtend.regValue (AddSubExtend.kind 2#3) 0 r = start + BitVec.ofNat 64 (1 * i.toNat) := by
  subst hb hr hi
  rw [hs, wide_nat (by decide)]
  exact Table.uxtw_addr base r 0 (by decide)

/-- A store of one element, beside the struct. -/
theorem array_store {b : Block} {a : ArrayArg} {s : State} {V : Bytes} {k i : Nat} {ys : List (BitVec (a.size * 8))} {x : Contents b.parts}
    {p : BitVec 64} {d v : BitVec (a.size * 8)} (addr : p = a.place.address s + BitVec.ofNat 64 (a.size * i)) (data : d = v)
    (old : BlockHolds s b V x) (rest : OthersUnchanged s (areas2 s b a k) V) (arr : ArrayHolds s a V k ys) (sep : ApartAll [] (areas2 s b a k))
    (low1 : (b.base s).toNat + b.size ≤ 2^55) (low2 : (a.place.address s).toNat + a.size * k ≤ 2^55)
    (index : i < k) (size : a.size ≤ 2 ^ 64) (inside : Inside b.size b.parts) :
    BlockHolds s b (patch V p a.size (fun j => d.extractLsb' (8 * j) 8)) x ∧
      OthersUnchanged s (areas2 s b a k) (patch V p a.size (fun j => d.extractLsb' (8 * j) 8)) ∧
      ArrayHolds s a (patch V p a.size (fun j => d.extractLsb' (8 * j) 8)) k (ys.set i v) := by
  subst addr
  have eff := Versions.Effect.ofWord V (a.place.address s + BitVec.ofNat 64 (a.size * i)) a.size d
  have fit : a.size * i + a.size ≤ a.size * k := by
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left a.size (show i + 1 ≤ k from index)
  exact ⟨old.away eff (sep.store (i := 2) (j := 1) (by show 2 < 3; decide) (by show 1 < 3; decide) (by decide) rfl
      (fun _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩) low2 low1 (off := a.size * i) (n := a.size) fit) inside,
    rest.store (inside_array s b a k) rfl fit eff, arr.store low2 index eff (stored_view V _ a.size data size)⟩

/-- Three areas of which the first is empty: they lie apart if the other two do, whatever `meet` says. -/
theorem apart_all (meet : List (Nat × Nat × Meet)) {s : State} {b : Block} {a : ArrayArg} {n : Nat}
    (sep : Versions.Apart (b.base s) b.size (a.place.address s) (a.size * n)) : ApartAll meet (areas2 s b a n) := by
  intro i j hi hj lt
  have three : j < 3 := hj
  rcases (by omega : i = 0 ∨ (i = 1 ∧ j = 2)) with rfl | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl fun _ _ => Nat.zero_le _)
  · exact Or.inr (Or.inl sep)

/-- The model looks only at x0 to x7: the step for one register. -/
theorem arg_same {bits : Nat} {s t : State} (same : ∀ r (h : r < 8), s.regs.gpr[r] = t.regs.gpr[r]) (r : Nat) (h : r < 8) :
    arg bits s r = arg bits t r := by
  have word : (if h : r < 31 then s.regs.gpr[r] else 0) = (if h : r < 31 then t.regs.gpr[r] else 0) := by
    rw [dite_eq_left (by omega : r < 31), dite_eq_left (by omega : r < 31)]
    exact same r h
  simp only [arg, reg, word]

/-- The same number of steps and the same value in other words. -/
theorem reword {α : Type} {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {R : α → State → Prop} {n m : Nat} {u : State} {a b : α}
    (e : n = m) (f : a = b) (h : BranchValue.Ends plan E scope R n u a) : BranchValue.Ends plan E scope R m u b := e ▸ f ▸ h
theorem startSnap (s : State) : atSnap s ⟨s.regs.gpr, s.regs.SP_EL0, none, memory s⟩ s := ⟨.refl _, rfl, rfl, trivial, fun _ _ => rfl⟩
end CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen
end
