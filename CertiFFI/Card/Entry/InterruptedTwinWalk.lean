/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.InterruptedClaim

/-! A page-table walk through tables of our own, for every granule and address size. The conditions speak about the
descriptors that the walk of one address reads. This file does not build the memory that holds them. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Interrupted.TwinWalk
open IsaWitness.Std.Translate
set_option autoImplicit false

/-- A descriptor that points to the table at `next` and restricts nothing. -/
structure TableWord (c : Cfg) (d next : Nat) : Prop where
  valid : d.testBit 0 = true
  table : d.testBit 1 = true
  next : c.nextTable d = next
  ap : field d 62 61 = 0
  uxn : d.testBit 60 = false
  pxn : d.testBit 59 = false

/-- A page descriptor with the access flag set, outside every contiguous run. -/
structure PageWord (c : Cfg) (d : Nat) : Prop where
  valid : d.testBit 0 = true
  page : d.testBit 1 = true
  flag : d.testBit 10 = true
  alone : d.testBit 52 = false

/-- The tables for `va`: `T l` is the base of the table read at level `l`. -/
structure Path (c : Cfg) (m : PhysMem) (va : BitVec 64) (T : Nat → Nat) (leaf : BitVec 64) : Prop where
  small : ∀ l, c.startLevel ≤ l → l ≤ 3 → c.oaOutOfRange (c.descAddr l (T l) va) = false
  tables : ∀ l, l < 3 → c.startLevel ≤ l →
    TableWord c (readDesc m c.ee (c.descAddr l (T l) va)).toNat (T (l + 1))
  last : readDesc m c.ee (c.descAddr 3 (T 3) va) = leaf
  word : PageWord c leaf.toNat
  fits : c.oaOutOfRange (c.outputAddr 3 (c.leafBase 3 leaf.toNat) leaf.toNat va) = false

variable {c : Cfg} {m : PhysMem} {va : BitVec 64} {T : Nat → Nat} {leaf : BitVec 64}

theorem TableWord.add {d next : Nat} (h : TableWord c d next) (t : TablePerms) : t.add d = t := by
  cases t
  simp [TablePerms.add, h.ap, h.uxn, h.pxn]

theorem PageWord.contiguous {d : Nat} (h : PageWord c d) (l : Nat) : c.contiguous l d = false := by
  unfold Cfg.contiguous
  split
  · rfl
  · exact h.alone

theorem Path.walk (h : Path c m va T leaf) (t : TablePerms) : ∀ fuel l, l ≤ 3 → c.startLevel ≤ l → 4 ≤ fuel + l →
    c.walkFrom m va fuel l (T l) t =
      ((List.range' l (4 - l)).map (fun i => c.descAddr i (T i) va), .ok (3, c.descAddr 3 (T 3) va, leaf, t)) := by
  intro fuel
  induction fuel with
  | zero => intro l top _ enough; omega
  | succ fuel ih =>
    intro l top low enough
    by_cases e : l = 3
    · subst e
      simp [Cfg.walkFrom, h.small 3 low (by omega), h.last, h.word.valid, h.word.page, h.word.flag, h.word.contiguous, h.fits]
    · have w := h.tables l (by omega) low
      have rest := ih (l + 1) (by omega) (by omega) (by omega)
      have size : 4 - l = (4 - (l + 1)) + 1 := by omega
      simp [Cfg.walkFrom, h.small l low top, w.valid, w.table, e, w.next, w.add, rest, size, List.range'_succ]

/-- The whole walk, from the table base in the registers. -/
theorem Path.full (h : Path c m va T leaf) (base : T c.startLevel = c.tableBase0) :
    c.walkFrom m va 4 c.startLevel c.tableBase0 {} =
      ((List.range' c.startLevel (4 - c.startLevel)).map (fun i => c.descAddr i (T i) va),
        .ok (3, c.descAddr 3 (T 3) va, leaf, {})) := by
  have top : c.startLevel ≤ 3 := Nat.sub_le _ _
  rw [← base]
  exact h.walk {} 4 c.startLevel top (Nat.le_refl _) (by omega)

/-- The access is allowed: the walk is switched on, the address is in range, the memory is not Device memory and the
page grants the right. -/
structure Grants (c : Cfg) (acc : IsaWitness.Std.Translate.Access) (va leaf : BitVec 64) : Prop where
  on : c.epd = false
  range : c.vaOutOfRange acc va = false
  reach : c.e0pd = false
  normal : (c.attrs acc leaf.toNat).device = false
  fetch : acc.fetch = true → (c.el0Perms {} leaf.toNat).x = true
  read : acc.fetch = false → acc.read = true → (c.el0Perms {} leaf.toNat).r = true
  write : acc.fetch = false → acc.write = true → (c.el0Perms {} leaf.toNat).w = true
  still : leaf.toNat.testBit 51 = false

theorem PageWord.settled (h : PageWord c leaf.toNat) (a : Nat) (b : Bool) : leafUpdate a leaf b false = none := by
  have bit : leaf ||| 1024#64 = leaf := by
    have f : leaf.getLsbD 10 = true := h.flag
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_or, show (1024#64) = BitVec.twoPow 64 10 by decide, BitVec.getLsbD_twoPow]
    by_cases e : i = 10
    · subst e; simp [f]
    · have : ¬ 10 = i := fun x => e x.symm
      simp [this]
  cases b <;> simp [leafUpdate, bit]

/-- The translation has exactly one result, and it changes no descriptor. -/
theorem Path.translate {acc : IsaWitness.Std.Translate.Access} (h : Path c m va T leaf) (base : T c.startLevel = c.tableBase0)
    (g : Grants c acc va leaf) :
    IsaWitness.Std.Translate.translate c m acc va =
      { reads := (List.range' c.startLevel (4 - c.startLevel)).map (fun i => c.descAddr i (T i) va)
        leaf := some (3, c.descAddr 3 (T 3) va, leaf, {})
        alts := [{ outcome := .ok (c.outputAddr 3 (c.leafBase 3 leaf.toNat) leaf.toNat va) (c.attrs acc leaf.toNat)
                    (leaf.toNat.testBit 11) (leaf.toNat.testBit 50), update := none }]
        residuals := [] } := by
  have dirty : c.dbmWritable leaf.toNat = false := by simp [Cfg.dbmWritable, g.still]
  have same := h.word.settled (c.descAddr 3 (T 3) va) c.ha
  have r := g.read
  have w := g.write
  have x := g.fetch
  cases f : acc.fetch <;> cases rd : acc.read <;> cases wr : acc.write <;>
    simp_all [IsaWitness.Std.Translate.translate, h.full base, g.on, g.range, g.reach, g.normal, h.word.flag]

/-! ## Descriptor values -/

theorem field_eq (x hi lo : Nat) : field x hi lo = x / 2 ^ lo % 2 ^ (hi + 1 - lo) := by
  rw [field, Nat.shiftRight_eq_div_pow]

theorem bit_eq (x i : Nat) : x.testBit i = decide (x / 2 ^ i % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq

/-- The descriptor of a table at `next`. -/
def tableWord (next : Nat) : Nat := next + 3

theorem tableWord_ok (c : Cfg) {next : Nat} (al : next % 2 ^ granuleBits c.tgx = 0) (lt : next < 2 ^ 48) :
    TableWord c (tableWord next) next := by
  unfold tableWord
  constructor
  · rw [bit_eq]; cases h : c.tgx <;> simp only [h, granuleBits] at al <;> simp <;> omega
  · rw [bit_eq]; cases h : c.tgx <;> simp only [h, granuleBits] at al <;> simp <;> omega
  · unfold Cfg.nextTable
    simp only [field_eq, Nat.shiftLeft_eq]
    cases h : c.tgx <;> simp only [h, granuleBits, isG64, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false] at al ⊢
    · omega
    · omega
    · have z : (next + 3) / 2 ^ 12 % 2 ^ (15 + 1 - 12) = 0 := by omega
      rw [z]
      split <;> simp <;> omega
  · rw [field_eq]; omega
  · rw [bit_eq]; simp; omega
  · rw [bit_eq]; simp; omega

/-- A page descriptor from its parts: address, memory type, `AP[2:1]`, `GP` and `UXN`. The access flag is set. -/
def pageBits (pa kind ap gp uxn : Nat) : Nat :=
  pa + 3 + 4 * kind + 64 * ap + 1024 + 1125899906842624 * gp + 18014398509481984 * uxn

section Bits
variable {pa kind ap gp uxn : Nat}

theorem pageBits_lt (k : kind < 8) (a : ap < 4) (g : gp < 2) (u : uxn < 2) (lt : pa < 281474976710656) :
    pageBits pa kind ap gp uxn < 18446744073709551616 := by
  unfold pageBits; omega

theorem pageBits_low (k : kind < 8) (a : ap < 4) (al : pa % 4096 = 0) :
    pageBits pa kind ap gp uxn % 4096 = 3 + 4 * kind + 64 * ap + 1024 := by
  unfold pageBits; omega

theorem pageBits_high (k : kind < 8) (a : ap < 4) (_ : gp < 2) (al : pa % 4096 = 0) (lt : pa < 281474976710656) :
    pageBits pa kind ap gp uxn / 281474976710656 = 4 * gp + 64 * uxn := by
  unfold pageBits; omega

/-- A bit below 12 is a bit of the low part. -/
theorem bit_low (x i : Nat) (h : i < 12) : x.testBit i = (x % 4096).testBit i := by
  rw [show 4096 = 2 ^ 12 by decide, Nat.testBit_mod_two_pow]; simp [h]

/-- A bit from 48 on is a bit of the high part. -/
theorem bit_high (x i : Nat) : x.testBit (48 + i) = (x / 281474976710656).testBit i := by
  rw [show 281474976710656 = 2 ^ 48 by decide, Nat.testBit_div_two_pow, Nat.add_comm]

theorem field_low (x hi lo : Nat) (h : hi < 12) (o : lo ≤ hi) : field x hi lo = field (x % 4096) hi lo := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [field, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases e : i < hi + 1 - lo
  · rw [bit_low x (lo + i) (by omega)]
  · simp [e]

end Bits

/-- The descriptor of a page at `pa` with memory type `kind`: writable, executable, marked for branch targets. -/
def pageWord (pa kind : Nat) (w x gp : Bool) : Nat :=
  pageBits pa kind (bif w then 1 else 3) (bif gp then 1 else 0) (bif x then 0 else 1)

variable {pa kind : Nat} {w x gp : Bool}

theorem pageWord_low (k : kind < 8) (al : pa % 4096 = 0) :
    pageWord pa kind w x gp % 4096 = 3 + 4 * kind + 64 * (bif w then 1 else 3) + 1024 :=
  pageBits_low k (by cases w <;> decide) al

theorem pageWord_high (k : kind < 8) (al : pa % 4096 = 0) (lt : pa < 281474976710656) :
    pageWord pa kind w x gp / 281474976710656 = 4 * (bif gp then 1 else 0) + 64 * (bif x then 0 else 1) :=
  pageBits_high k (by cases w <;> decide) (by cases gp <;> decide) al lt

theorem pageWord_lt (k : kind < 8) (lt : pa < 281474976710656) : pageWord pa kind w x gp < 18446744073709551616 :=
  pageBits_lt k (by cases w <;> decide) (by cases gp <;> decide) (by cases x <;> decide) lt

/-- The low parts of all page descriptors: eight memory types, writable or not. -/
theorem lowParts : ∀ k < 8, ∀ w : Bool,
    let d := 3 + 4 * k + 64 * (bif w then 1 else 3) + 1024
    d.testBit 0 = true ∧ d.testBit 1 = true ∧ d.testBit 10 = true ∧ field d 4 2 = k ∧
      field d 7 6 = bif w then 1 else 3 := by decide

theorem highParts : ∀ gp x : Bool,
    let d := 4 * (bif gp then 1 else 0) + 64 * (bif x then 0 else 1)
    d.testBit 2 = gp ∧ d.testBit 3 = false ∧ d.testBit 4 = false ∧ d.testBit 6 = !x := by decide

theorem pageWord_ok (c : Cfg) (k : kind < 8) (al : pa % 4096 = 0) (lt : pa < 281474976710656) :
    PageWord c (pageWord pa kind w x gp) := by
  have lo := lowParts kind k w
  have hi := highParts gp x
  constructor
  · rw [bit_low _ _ (by omega), pageWord_low k al]; exact lo.1
  · rw [bit_low _ _ (by omega), pageWord_low k al]; exact lo.2.1
  · rw [bit_low _ _ (by omega), pageWord_low k al]; exact lo.2.2.1
  · rw [show 52 = 48 + 4 from rfl, bit_high, pageWord_high k al lt]; exact hi.2.2.1

theorem pageWord_kind (k : kind < 8) (al : pa % 4096 = 0) : field (pageWord pa kind w x gp) 4 2 = kind := by
  rw [field_low _ _ _ (by omega) (by omega), pageWord_low k al]; exact (lowParts kind k w).2.2.2.1

theorem pageWord_still (k : kind < 8) (al : pa % 4096 = 0) (lt : pa < 281474976710656) :
    (pageWord pa kind w x gp).testBit 51 = false := by
  rw [show 51 = 48 + 3 from rfl, bit_high, pageWord_high k al lt]; exact (highParts gp x).2.1

theorem pageWord_guard (k : kind < 8) (al : pa % 4096 = 0) (lt : pa < 281474976710656) :
    (pageWord pa kind w x gp).testBit 50 = gp := by
  rw [show 50 = 48 + 2 from rfl, bit_high, pageWord_high k al lt]; exact (highParts gp x).1

/-- The rights of the page. With `SCTLR.WXN` a writable page is never executable. -/
theorem pageWord_perms (c : Cfg) (k : kind < 8) (al : pa % 4096 = 0) (lt : pa < 281474976710656) :
    c.el0Perms {} (pageWord pa kind w x gp) = { r := true, w := w, x := if c.wxn && w && x then false else x } := by
  have still := pageWord_still (w := w) (x := x) (gp := gp) k al lt
  have ap : field (pageWord pa kind w x gp) 7 6 = bif w then 1 else 3 := by
    rw [field_low _ _ _ (by omega) (by omega), pageWord_low k al]; exact (lowParts kind k w).2.2.2.2
  have ux : (pageWord pa kind w x gp).testBit 54 = !x := by
    rw [show 54 = 48 + 6 from rfl, bit_high, pageWord_high k al lt]; exact (highParts gp x).2.2.2
  simp only [Cfg.el0Perms, Cfg.dbmWritable, still, ap, ux]
  cases w <;> cases x <;> simp

/-! ## Descriptors in memory -/

/-- Byte `i` of a descriptor, little-endian. -/
def wordByte (d i : Nat) : BitVec 8 := BitVec.ofNat 8 (d / 2 ^ (8 * i))

/-- Eight bytes written as a descriptor are read back as this descriptor. -/
theorem readDesc_of_bytes {m : PhysMem} {a d : Nat} (lt : d < 2 ^ 64) (h : ∀ i < 8, m (a + i) = wordByte d i) :
    readDesc m false a = BitVec.ofNat 64 d := by
  have b : ∀ i < 8, (m (a + i)).toNat = d / 2 ^ (8 * i) % 256 := by
    intro i hi; rw [h i hi, wordByte, BitVec.toNat_ofNat]
  apply BitVec.eq_of_toNat_eq
  unfold readDesc
  simp only [Bool.false_eq_true, ite_false, BitVec.toNat_ofNat]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro j
  have low : ∀ i, ((d / 2 ^ (8 * i) % 256) <<< (8 * i)).testBit j = (decide (8 * i ≤ j ∧ j < 8 * i + 8) && d.testBit j) := by
    intro i
    rw [Nat.testBit_shiftLeft, show 256 = 2 ^ 8 by decide, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases x : 8 * i ≤ j
    · rw [show j - 8 * i + 8 * i = j by omega]
      by_cases y : j < 8 * i + 8
      · simp [x, y, show j - 8 * i < 8 by omega]
      · simp [x, y, show ¬ j - 8 * i < 8 by omega]
    · simp [x]
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide]
  simp only [List.foldl_cons, List.foldl_nil, Nat.testBit_or, Nat.zero_testBit, Bool.false_or]
  rw [b 0 (by omega), b 1 (by omega), b 2 (by omega), b 3 (by omega), b 4 (by omega), b 5 (by omega), b 6 (by omega),
    b 7 (by omega)]
  simp only [low]
  by_cases big : j < 64
  · cases d.testBit j
    · simp
    · simp only [Bool.and_true]
      have : j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 ∨ j / 8 = 3 ∨ j / 8 = 4 ∨ j / 8 = 5 ∨ j / 8 = 6 ∨ j / 8 = 7 := by omega
      simp only [← Bool.decide_or, decide_eq_true_eq]
      omega
  · have z : d.testBit j = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [z]

/-- The descriptor byte to place at offset i in memory. -/
def byteIndex (ee : Bool) (i : Nat) := if ee then 7 - i else i

/-- The walk reads back the word in either table byte order. -/
theorem readDesc_ordered {m : PhysMem} {a d : Nat} {ee : Bool} (lt : d < 2 ^ 64)
    (h : ∀ i < 8, m (a + i) = wordByte d (byteIndex ee i)) :
    readDesc m ee a = BitVec.ofNat 64 d := by
  cases ee with
  | false => exact readDesc_of_bytes lt h
  | true =>
    let reverse : PhysMem := fun p => m (a + (7 - (p - a)))
    have order : readDesc m true a = readDesc reverse false a := by
      simp only [readDesc, show List.range 8 = [0,1,2,3,4,5,6,7] by decide,
        List.foldl_cons, List.foldl_nil, Bool.false_eq_true, ite_false, ite_true,
        reverse, Nat.add_sub_cancel_left, Nat.reduceSub, Nat.zero_or, Nat.or_assoc, Nat.or_comm]
    rw [order]
    apply readDesc_of_bytes lt
    intro i hi
    unfold reverse
    rw [Nat.add_sub_cancel_left, h (7 - i) (by omega)]
    simp only [byteIndex, ite_true, show 7 - (7 - i) = i by omega]

/-- The index of `va` in its table at level `l`. -/
def slot (c : Cfg) (l : Nat) (va : BitVec 64) : Nat :=
  let lsb := (3 - l) * stride c.tgx + granuleBits c.tgx
  field va.toNat (if l == c.startLevel then c.iaBits - 1 else lsb + stride c.tgx - 1) lsb

/-- In an aligned table the slots are 8 bytes each, one after the other. -/
theorem descAddr_eq {c : Cfg} {l base n : Nat} {va : BitVec 64} (al : base % 2 ^ n = 0) (fit : slot c l va * 8 < 2 ^ n) :
    c.descAddr l base va = base + 8 * slot c l va := by
  have e : c.descAddr l base va = base ||| (slot c l va <<< 3) := rfl
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero al
  rw [e, Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 by decide, ← Nat.two_pow_add_eq_or_of_lt fit]
  omega

/-- Below the start level a table fills exactly one granule. -/
theorem slot_lt {c : Cfg} {l : Nat} (va : BitVec 64) (low : l ≠ c.startLevel) :
    slot c l va * 8 < 2 ^ granuleBits c.tgx := by
  unfold slot
  simp only [beq_iff_eq, low, ite_false, field_eq]
  cases h : c.tgx <;> simp only [stride, granuleBits]
  · rw [show (3 - l) * (12 - 3) + 12 + (12 - 3) - 1 + 1 - ((3 - l) * (12 - 3) + 12) = 9 by omega]; omega
  · rw [show (3 - l) * (14 - 3) + 14 + (14 - 3) - 1 + 1 - ((3 - l) * (14 - 3) + 14) = 11 by omega]; omega
  · rw [show (3 - l) * (16 - 3) + 16 + (16 - 3) - 1 + 1 - ((3 - l) * (16 - 3) + 16) = 13 by omega]; omega

end CertiFFI.Card.Entry.Interrupted.TwinWalk
end
