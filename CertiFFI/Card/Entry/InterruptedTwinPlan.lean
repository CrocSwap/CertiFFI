/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.InterruptedTwinWalk
public import CertiFFI.Card.Entry.InterruptedTwinKeys
public import CertiFFI.Card.Entry.InterruptedTwinMemory

/-! Page tables for a set of pages. A walk for an address on one of the pages ends there. A walk for every other
address of the range ends with a fault. Both read only bytes of these tables. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Interrupted.TwinPlan
open IsaWitness.Std.Translate TwinWalk TwinKeys TwinMemory
set_option autoImplicit false

/-- The input sizes that the walk of the model can handle. -/
structure Geometry (c : Cfg) : Prop where
  big : granuleBits c.tgx < c.iaBits
  few : c.iaBits - 1 - granuleBits c.tgx < stride c.tgx * 4

variable {c : Cfg}

theorem Geometry.start (g : Geometry c) : c.startLevel ≤ 3 ∧
    granuleBits c.tgx + stride c.tgx * (3 - c.startLevel) < c.iaBits ∧
    c.iaBits ≤ granuleBits c.tgx + stride c.tgx * (4 - c.startLevel) := by
  have p := stride_pos (c := c)
  have b := g.big
  have d : (c.iaBits - 1 - granuleBits c.tgx) / stride c.tgx < 4 := Nat.div_lt_of_lt_mul g.few
  have m := Nat.lt_mul_div_succ (c.iaBits - 1 - granuleBits c.tgx) (show 0 < stride c.tgx by omega)
  have n := Nat.mul_div_le (c.iaBits - 1 - granuleBits c.tgx) (stride c.tgx)
  have e : c.startLevel = 3 - (c.iaBits - 1 - granuleBits c.tgx) / stride c.tgx := rfl
  rw [e]
  generalize (c.iaBits - 1 - granuleBits c.tgx) / stride c.tgx = q at d m n ⊢
  rw [show 3 - (3 - q) = q by omega, show 4 - (3 - q) = q + 1 by omega]
  omega

theorem start_aligned (c : Cfg) :
    c.tableBase0 % 2 ^ (c.iaBits - ((3 - c.startLevel) * stride c.tgx + granuleBits c.tgx) + 3) = 0 := by
  unfold Cfg.tableBase0
  simp only [Nat.shiftLeft_eq _ (max _ _), Nat.shiftLeft_eq _ (_ + 3)]
  split
  · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_max_left _ _)) (Nat.dvd_mul_left _ _))
  · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left _ _)

/-- The start table has one slot per value of the remaining high index.
It may occupy only part of a granule. -/
def rootBits (c : Cfg) : Nat :=
  c.iaBits - ((3 - c.startLevel) * stride c.tgx + granuleBits c.tgx) + 3

def UsedSlot (c : Cfg) (l σ : Nat) : Prop :=
  σ < 2 ^ stride c.tgx ∧ (l = c.startLevel → 8 * σ + 8 ≤ 2 ^ rootBits c)

theorem Geometry.used (g : Geometry c) (l : Nat) (va : BitVec 64) :
    UsedSlot c l (slotOf c l (pageNo c va)) := by
  refine ⟨slot_small, ?_⟩
  rintro rfl
  obtain ⟨hi, one, all⟩ := g.start
  rw [← index_start hi one all, field_eq, rootBits, Nat.pow_add 2 _ 3,
    show c.iaBits - 1 + 1 = c.iaBits by omega]
  have lt := Nat.mod_lt (va.toNat / 2 ^ ((3 - c.startLevel) * stride c.tgx + granuleBits c.tgx))
    (Nat.two_pow_pos (c.iaBits - ((3 - c.startLevel) * stride c.tgx + granuleBits c.tgx)))
  omega

/-- Where the tables and the pages are. -/
structure Plan (c : Cfg) where
  Page : Nat → Prop
  /-- The base of the table with this level and name, below the start level. -/
  table : Nat → Nat → Nat
  frame : Nat → Nat
  kind : Nat
  w : Nat → Bool
  x : Nat → Bool
  gp : Nat → Bool

variable (L : Plan c)

/-- The tables in use: the start table and, below it, one for each part of a page number. -/
def Plan.Tab (l κ : Nat) : Prop :=
  (l = c.startLevel ∧ κ = 0) ∨ (c.startLevel < l ∧ l ≤ 3 ∧ ∃ n, L.Page n ∧ key c l n = κ)

def Plan.base (l κ : Nat) : Nat := if l = c.startLevel then c.tableBase0 else L.table l κ

/-- The bytes of the tables. -/
def Plan.Table (a : Nat) : Prop :=
  ∃ l κ σ i, L.Tab l κ ∧ UsedSlot c l σ ∧ i < 8 ∧ a = L.base l κ + 8 * σ + i

def Plan.leaf (n : Nat) : Nat := pageWord (L.frame n) L.kind (L.w n) (L.x n) (L.gp n)

/-- The conditions on the places. -/
structure Plan.Good : Prop where
  small : ∀ n, L.Page n → n < 2 ^ (c.iaBits - granuleBits c.tgx)
  aligned : ∀ l κ, L.Tab l κ → l ≠ c.startLevel → L.table l κ % 2 ^ granuleBits c.tgx = 0
  low : ∀ l κ, L.Tab l κ → l ≠ c.startLevel → L.table l κ < 2 ^ 48
  /-- Slots at the same place are the same slot of the same table. -/
  apart : ∀ l κ σ l' κ' σ', L.Tab l κ → L.Tab l' κ' → σ < 2 ^ stride c.tgx → σ' < 2 ^ stride c.tgx →
    L.base l κ + 8 * σ = L.base l' κ' + 8 * σ' → l = l' ∧ κ = κ' ∧ σ = σ'
  reach : ∀ l κ σ, L.Tab l κ → UsedSlot c l σ → c.oaOutOfRange (L.base l κ + 8 * σ) = false
  frameAligned : ∀ n, L.Page n → L.frame n % 2 ^ granuleBits c.tgx = 0
  frameLow : ∀ n, L.Page n → L.frame n < 281474976710656
  kind : L.kind < 8

variable {L}

theorem Plan.Good.tab (h : L.Good) (g : Geometry c) {l n : Nat} (lo : c.startLevel ≤ l) (hi : l ≤ 3) (on : L.Page n) :
    L.Tab l (key c l n) := by
  by_cases e : l = c.startLevel
  · exact .inl ⟨e, by rw [e]; exact key_start (h.small n on) g.big g.few⟩
  · exact .inr ⟨by omega, hi, n, on, rfl⟩

theorem eight_dvd {b n : Nat} (h : b % 2 ^ n = 0) (big : 3 ≤ n) : b % 8 = 0 := by
  have : 8 ∣ 2 ^ n := by rw [show 8 = 2 ^ 3 by decide]; exact Nat.pow_dvd_pow 2 big
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans this (Nat.dvd_of_mod_eq_zero h))

theorem granule_ge : 12 ≤ granuleBits c.tgx := by cases h : c.tgx <;> simp [granuleBits]

theorem Plan.Good.base8 (h : L.Good) {l κ : Nat} (t : L.Tab l κ) : L.base l κ % 8 = 0 := by
  unfold Plan.base
  split
  · exact eight_dvd (start_aligned c) (by omega)
  · rename_i e
    exact eight_dvd (h.aligned l κ t e) (by have := granule_ge (c := c); omega)

/-- The entries of the tables: one for each page at each level. -/
def Plan.Good.layout (h : L.Good) (g : Geometry c) : Layout (Nat × Nat) where
  Here i := c.startLevel ≤ i.1 ∧ i.1 ≤ 3 ∧ L.Page i.2
  slot i := (L.base i.1 (key c i.1 i.2) + 8 * slotOf c i.1 i.2) / 8
  word i := if i.1 = 3 then L.leaf i.2 else tableWord (L.table (i.1 + 1) (key c (i.1 + 1) i.2))
  agree := by
    rintro ⟨l, n⟩ ⟨l', n'⟩ ⟨lo, hi, on⟩ ⟨lo', hi', on'⟩ same
    simp only at lo hi on lo' hi' on' same ⊢
    have t := h.tab g lo hi on
    have t' := h.tab g lo' hi' on'
    have a := h.base8 t
    have a' := h.base8 t'
    have eq : L.base l (key c l n) + 8 * slotOf c l n = L.base l' (key c l' n') + 8 * slotOf c l' n' := by omega
    obtain ⟨rfl, k, sl⟩ := h.apart _ _ _ _ _ _ t t' slot_small slot_small eq
    have nx : key c (l + 1) n = key c (l + 1) n' := by rw [key_next hi, key_next hi, k, sl]
    split
    · rename_i e
      subst e
      rw [key_top, key_top] at nx
      rw [nx]
    · rw [nx]

/-- The memory holds the entries. -/
def Plan.Good.Holds (h : L.Good) (g : Geometry c) (m : PhysMem) : Prop :=
  ∀ l κ σ i, L.Tab l κ → UsedSlot c l σ → i < 8 →
    m (L.base l κ + 8 * σ + i) = wordByte ((h.layout g).at ((L.base l κ + 8 * σ) / 8)) (byteIndex c.ee i)

variable {m : PhysMem} {va : BitVec 64}

theorem Plan.Good.word_lt (h : L.Good) (g : Geometry c) (q : Nat) : (h.layout g).at q < 2 ^ 64 := by
  by_cases e : ∃ i, (h.layout g).Here i ∧ (h.layout g).slot i = q
  · obtain ⟨⟨l, n⟩, here, rfl⟩ := e
    rw [Layout.at_here _ here]
    obtain ⟨lo, hi, on⟩ := here
    simp only at lo hi on
    simp only [Plan.Good.layout]
    split
    · exact pageWord_lt h.kind (h.frameLow n on)
    · have b := h.low (l + 1) _ (h.tab g (by omega) (by omega) on) (by omega)
      unfold tableWord; omega
  · rw [Layout.at_none _ (fun i a b => e ⟨i, a, b⟩)]; exact Nat.two_pow_pos _

theorem Plan.Good.read (h : L.Good) (g : Geometry c) (mem : h.Holds g m) {l κ σ : Nat} (t : L.Tab l κ)
    (s : UsedSlot c l σ) :
    readDesc m c.ee (L.base l κ + 8 * σ) = BitVec.ofNat 64 ((h.layout g).at ((L.base l κ + 8 * σ) / 8)) := by
  exact readDesc_ordered (h.word_lt g _) (fun i hi => mem l κ σ i t s hi)

/-- The address of the descriptor in the model is the slot of the plan. -/
theorem Plan.Good.addr (h : L.Good) (g : Geometry c) {l κ : Nat} (t : L.Tab l κ) (lo : c.startLevel ≤ l) (hi : l ≤ 3) :
    c.descAddr l (L.base l κ) va = L.base l κ + 8 * slotOf c l (pageNo c va) := by
  obtain ⟨_, some, all⟩ := g.start
  by_cases e : l = c.startLevel
  · have ix : slot c l va = slotOf c l (pageNo c va) := by
      unfold slot
      simp only [e, beq_self_eq_true, ite_true]
      exact index_start (by omega) some all
    have b : L.base l κ = c.tableBase0 := by unfold Plan.base; rw [ite_eq_left e]
    have fit : slot c l va * 8 < 2 ^ rootBits c := by
      rw [ix]
      have := (g.used l va).2 e
      omega
    rw [descAddr_eq (n := rootBits c) (by rw [b]; exact start_aligned c) fit, ix]
  · have ix : slot c l va = slotOf c l (pageNo c va) := by
      unfold slot
      simp only [beq_iff_eq, e, ite_false]
      refine index_low hi ?_
      have : stride c.tgx * (4 - l) ≤ stride c.tgx * (3 - c.startLevel) := Nat.mul_le_mul_left _ (by omega)
      omega
    have b : L.base l κ = L.table l κ := by unfold Plan.base; rw [ite_eq_right e]
    rw [descAddr_eq (by rw [b]; exact h.aligned l κ t e) (slot_lt va e), ix]

/-- A walk for an address outside the pages ends with a fault and reads only the tables. -/
theorem Plan.Good.miss (h : L.Good) (g : Geometry c) (mem : h.Holds g m) (off : ¬ L.Page (pageNo c va)) :
    ∀ fuel l p, c.startLevel ≤ l → l ≤ 3 → L.Tab l (key c l (pageNo c va)) →
      ∃ rs e, c.walkFrom m va fuel l (L.base l (key c l (pageNo c va))) p = (rs, .error e) ∧
        ∀ d ∈ rs, ∀ i < 8, L.Table (d + i) := by
  intro fuel
  induction fuel with
  | zero => intro l p _ _ _; exact ⟨[], _, rfl, by simp⟩
  | succ fuel ih =>
    intro l p lo hi t
    have ad := h.addr g (va := va) t lo hi
    have rd := h.read g mem t (g.used l va)
    have ok := h.reach _ _ _ t (g.used l va)
    have here : ∀ i < 8, L.Table (L.base l (key c l (pageNo c va)) + 8 * slotOf c l (pageNo c va) + i) :=
      fun i hi => ⟨l, _, _, i, t, g.used l va, hi, rfl⟩
    by_cases ex : ∃ i, (h.layout g).Here i ∧
        (h.layout g).slot i = (L.base l (key c l (pageNo c va)) + 8 * slotOf c l (pageNo c va)) / 8
    · obtain ⟨⟨l', n⟩, on, same⟩ := ex
      have wd := (h.layout g).at_here on
      rw [same] at wd
      obtain ⟨lo', hi', pg⟩ := on
      simp only at lo' hi' pg
      have t' := h.tab g lo' hi' pg
      have a := h.base8 t
      have a' := h.base8 t'
      simp only [Plan.Good.layout] at same
      have eq : L.base l' (key c l' n) + 8 * slotOf c l' n =
          L.base l (key c l (pageNo c va)) + 8 * slotOf c l (pageNo c va) := by omega
      obtain ⟨rfl, k, sl⟩ := h.apart _ _ _ _ _ _ t' t slot_small slot_small eq
      have nx : key c (l' + 1) n = key c (l' + 1) (pageNo c va) := by rw [key_next hi', key_next hi', k, sl]
      have three : l' ≠ 3 := by
        intro e; subst e
        rw [key_top, key_top] at nx
        exact off (nx ▸ pg)
      have t2 := h.tab g (l := l' + 1) (by omega) (by omega) pg
      have tw := tableWord_ok c (h.aligned _ _ t2 (by omega)) (h.low _ _ t2 (by omega))
      have w : (h.layout g).at ((L.base l' (key c l' (pageNo c va)) + 8 * slotOf c l' (pageNo c va)) / 8) =
          tableWord (L.table (l' + 1) (key c (l' + 1) n)) := by
        rw [wd]; simp only [Plan.Good.layout, three, ite_false]
      have big := h.word_lt g ((L.base l' (key c l' (pageNo c va)) + 8 * slotOf c l' (pageNo c va)) / 8)
      have bs : L.table (l' + 1) (key c (l' + 1) n) = L.base (l' + 1) (key c (l' + 1) (pageNo c va)) := by
        unfold Plan.base; rw [ite_eq_right (by omega), nx]
      have num : (readDesc m c.ee (L.base l' (key c l' (pageNo c va)) + 8 * slotOf c l' (pageNo c va))).toNat =
          tableWord (L.table (l' + 1) (key c (l' + 1) n)) := by
        rw [rd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt big, w]
      rw [nx] at t2
      obtain ⟨rs, e, run, all⟩ := ih (l' + 1) (if c.hpd then p else p.add (tableWord (L.table (l' + 1) (key c (l' + 1) n))))
        (by omega) (by omega) t2
      refine ⟨(L.base l' (key c l' (pageNo c va)) + 8 * slotOf c l' (pageNo c va)) :: rs, e, ?_, ?_⟩
      · rw [bs] at tw num run
        simp only [Cfg.walkFrom, ad, ok, num, tw.valid, tw.table, tw.next]
        simp [three, run]
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact here
        · exact all d hd
    · have w := (h.layout g).at_none (fun i a b => ex ⟨i, a, b⟩)
      refine ⟨[L.base l (key c l (pageNo c va)) + 8 * slotOf c l (pageNo c va)], (.translation, l), ?_, ?_⟩
      · simp only [Cfg.walkFrom, ad, ok, rd, w]
        simp
      · intro d hd
        rw [List.mem_singleton.mp hd]
        exact here

/-- The walk for an address on one of the pages follows the plan to the descriptor of this page. -/
theorem Plan.Good.path (h : L.Good) (g : Geometry c) (mem : h.Holds g m) (on : L.Page (pageNo c va))
    (fits : c.oaOutOfRange (c.outputAddr 3 (c.leafBase 3 (L.leaf (pageNo c va))) (L.leaf (pageNo c va)) va) = false) :
    Path c m va (fun l => L.base l (key c l (pageNo c va))) (BitVec.ofNat 64 (L.leaf (pageNo c va))) := by
  have leafLt : L.leaf (pageNo c va) < 2 ^ 64 := pageWord_lt h.kind (h.frameLow _ on)
  have num : (BitVec.ofNat 64 (L.leaf (pageNo c va))).toNat = L.leaf (pageNo c va) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt leafLt]
  have al : L.frame (pageNo c va) % 4096 = 0 := by
    have d : 2 ^ 12 ∣ 2 ^ granuleBits c.tgx := Nat.pow_dvd_pow 2 granule_ge
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans d (Nat.dvd_of_mod_eq_zero (h.frameAligned _ on)))
  have word : ∀ l, c.startLevel ≤ l → l ≤ 3 →
      readDesc m c.ee (c.descAddr l (L.base l (key c l (pageNo c va))) va) =
        BitVec.ofNat 64 (if l = 3 then L.leaf (pageNo c va) else
          tableWord (L.table (l + 1) (key c (l + 1) (pageNo c va)))) := by
    intro l lo hi
    have t := h.tab g lo hi on
    rw [h.addr g t lo hi, h.read g mem t (g.used l va)]
    congr 1
    exact (h.layout g).at_here (i := (l, pageNo c va)) ⟨lo, hi, on⟩
  constructor
  · intro l lo hi
    have t := h.tab g lo hi on
    rw [h.addr g t lo hi]
    exact h.reach _ _ _ t (g.used l va)
  · intro l lt lo
    have t2 := h.tab g (l := l + 1) (by omega) (by omega) on
    have b := h.low _ _ t2 (by omega)
    have tw := tableWord_ok c (h.aligned _ _ t2 (by omega)) b
    have bs : L.base (l + 1) (key c (l + 1) (pageNo c va)) = L.table (l + 1) (key c (l + 1) (pageNo c va)) := by
      unfold Plan.base; rw [ite_eq_right (by omega)]
    simp only [bs]
    rw [word l lo (by omega), ite_eq_right (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold tableWord; omega)]
    exact tw
  · have := word 3 g.start.1 (Nat.le_refl _)
    simpa using this
  · rw [num]; exact pageWord_ok c h.kind al (h.frameLow _ on)
  · rw [num]; exact fits

end CertiFFI.Card.Entry.Interrupted.TwinPlan
end
