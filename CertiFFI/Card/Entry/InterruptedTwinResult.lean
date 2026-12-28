/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.InterruptedTwinPlan

/-! What the translation of an address returns with the tables of a plan, for every kind of access. -/
open IsaWitness.Release.Export.Entry.Interrupted.TwinPlan (granule_ge)
open IsaWitness.Release.Export.Entry.Interrupted.TwinWalk (field_eq)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Interrupted.TwinPlan
open IsaWitness.Std.Translate TwinWalk TwinKeys TwinMemory
set_option autoImplicit false

/-- No result of the translation is a success. -/
def Faults (r : IsaWitness.Std.Translate.Result) : Prop := ∀ alt ∈ r.alts, ∀ pa attrs nG gp, alt.outcome ≠ .ok pa attrs nG gp

/-- What the page of this descriptor allows. -/
def Allowed (c : Cfg) (acc : IsaWitness.Std.Translate.Access) (w x : Bool) : Prop :=
  (acc.fetch = true → (if c.wxn && w && x then false else x) = true) ∧ (acc.fetch = false → acc.write = true → w = true)

/-- The settings of the lower half: walks are on, EL0 may use it, and the chosen
memory type is ordinary memory. -/
structure Open (c : Cfg) (kind : Nat) : Prop where
  on : c.epd = false
  user : c.e0pd = false
  short : c.iaBits ≤ 55
  normal : (BitVec.ofNat 8 (field c.mair.toNat (8 * kind + 7) (8 * kind))).toNat >>> 4 ≠ 0

variable {c : Cfg} {L : Plan c} {m : PhysMem} {va : BitVec 64} {acc : IsaWitness.Std.Translate.Access}

theorem denied {T : Nat → Nat} {leaf : BitVec 64} (h : Path c m va T leaf) (base : T c.startLevel = c.tableBase0)
    (normal : (c.attrs acc leaf.toNat).device = false)
    (no : (if acc.fetch then !(c.el0Perms {} leaf.toNat).x else
      (acc.read && !(c.el0Perms {} leaf.toNat).r) || (acc.write && !(c.el0Perms {} leaf.toNat).w)) = true) :
    Faults (translate c m acc va) := by
  intro alt ha pa attrs nG gp ok
  unfold translate at ha
  split at ha
  · simp only [List.mem_singleton] at ha
    subst ha; cases ok
  · rw [h.full base] at ha
    simp only [normal, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, no, ite_true] at ha
    simp only [List.mem_flatMap, List.mem_map] at ha
    obtain ⟨_, _, _, _, rfl⟩ := ha
    cases ok

/-- The output address is the frame of the page plus the offset in the page. -/
theorem Plan.Good.output (h : L.Good) {n : Nat} (on : L.Page n) :
    c.outputAddr 3 (c.leafBase 3 (L.leaf n)) (L.leaf n) va = L.frame n + va.toNat % 2 ^ granuleBits c.tgx := by
  have ge := granule_ge (c := c)
  have al := h.frameAligned n on
  have lt := h.frameLow n on
  have k := h.kind
  have al12 : L.frame n % 4096 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (show 2 ^ 12 ∣ _ from Nat.pow_dvd_pow 2 ge) (Nat.dvd_of_mod_eq_zero al))
  have alone := (pageWord_ok (w := L.w n) (x := L.x n) (gp := L.gp n) c k al12 lt).contiguous 3
  have base : c.leafBase 3 (L.leaf n) = L.frame n := by
    have a4 : (bif L.w n then 1 else 3) < 4 := by cases L.w n <;> decide
    unfold Cfg.leafBase Plan.leaf pageWord pageBits
    simp only [field_eq, Nat.shiftLeft_eq, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    generalize (bif L.w n then 1 else 3) = a at a4
    generalize (bif L.gp n then 1 else 0) = b
    generalize (bif L.x n then 0 else 1) = d
    generalize L.kind = kk at k
    generalize L.frame n = f at al lt al12 ⊢
    cases e : c.tgx <;> simp only [e, granuleBits, isG64, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false] at al ⊢
    · omega
    · omega
    · have z : (f + 3 + 4 * kk + 64 * a + 1024 + 1125899906842624 * b + 18014398509481984 * d) / 2 ^ 12 % 2 ^ (15 + 1 - 12) = 0 := by omega
      rw [z]
      split <;> simp <;> omega
  unfold Cfg.outputAddr
  rw [base]
  unfold Plan.leaf
  simp only [alone, Bool.false_eq_true, ite_false, Nat.sub_self, Nat.mul_zero, Nat.add_zero, Nat.shiftRight_eq_div_pow]
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero al
  rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _), Nat.shiftLeft_eq, Nat.mul_comm q,
    ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))]

theorem leaf_normal {kind : Nat} (o : Open c kind) (hk : L.kind = kind) (h : L.Good) {n : Nat} (on : L.Page n) :
    (c.attrs acc (L.leaf n)).device = false := by
  have al12 : L.frame n % 4096 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (show 2 ^ 12 ∣ _ from Nat.pow_dvd_pow 2 granule_ge)
      (Nat.dvd_of_mod_eq_zero (h.frameAligned n on)))
  have k : field (L.leaf n) 4 2 = kind := by unfold Plan.leaf; rw [pageWord_kind h.kind al12, hk]
  simp only [Cfg.attrs, Attrs.device, k]
  exact beq_eq_false_iff_ne.mpr o.normal

/-- In the lower half an address that some access can use has only zero bits between the input range and the top byte. -/
theorem range_low (o : Open c L.kind) (lo : va.getLsbD 55 = false) (r : c.vaOutOfRange acc va = false) :
    va.toNat % 2 ^ 56 < 2 ^ c.iaBits := by
  have s := o.short
  have up : upperHalf va = false := lo
  have key : ∀ top, 55 ≤ top → field va.toNat top c.iaBits = 0 → va.toNat % 2 ^ 56 < 2 ^ c.iaBits := by
    intro top ht z
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [Nat.testBit_mod_two_pow]
    by_cases b : i < 56
    · have := congrArg (fun x => x.testBit (i - c.iaBits)) z
      simp only [field, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.zero_testBit, Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at this
      rcases this with a | a
      · omega
      · rw [show c.iaBits + (i - c.iaBits) = i by omega] at a; simp [a]
    · simp [b]
  have bound : 55 ≤ c.addrTop acc := by
    unfold Cfg.addrTop
    split
    · decide
    · split <;> decide
  have top : ¬ c.addrTop acc < c.iaBits := by omega
  apply key (c.addrTop acc) bound
  simpa only [Cfg.vaOutOfRange, top, up, Bool.false_eq_true, ite_false, bne_eq_false_iff_eq] using r

/-- Every byte of every page is inside the output range. -/
def Plan.Fits (L : Plan c) : Prop :=
  ∀ n, L.Page n → ∀ j < 2 ^ granuleBits c.tgx, c.oaOutOfRange (L.frame n + j) = false

/-- The physical address of `va`. -/
def Plan.place (L : Plan c) (va : BitVec 64) : Nat := L.frame (pageNo c va) + va.toNat % 2 ^ granuleBits c.tgx

theorem leaf_num (h : L.Good) {n : Nat} (on : L.Page n) : (BitVec.ofNat 64 (L.leaf n)).toNat = L.leaf n := by
  have lt : L.leaf n < 2 ^ 64 := pageWord_lt h.kind (h.frameLow n on)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]

theorem frame12 (h : L.Good) {n : Nat} (on : L.Page n) : L.frame n % 4096 = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (show 2 ^ 12 ∣ _ from Nat.pow_dvd_pow 2 granule_ge)
    (Nat.dvd_of_mod_eq_zero (h.frameAligned n on)))

theorem Plan.Good.way (h : L.Good) (g : Geometry c) (mem : h.Holds g m) (f : L.Fits) (on : L.Page (pageNo c va)) :
    Path c m va (fun l => L.base l (key c l (pageNo c va))) (BitVec.ofNat 64 (L.leaf (pageNo c va))) :=
  h.path g mem on (by rw [h.output on]; exact f _ on _ (Nat.mod_lt _ (Nat.two_pow_pos _)))

theorem Plan.Good.bottom (_ : L.Good) (g : Geometry c) (va : BitVec 64) :
    key c c.startLevel (pageNo c va) = 0 ∧ L.base c.startLevel (key c c.startLevel (pageNo c va)) = c.tableBase0 :=
  ⟨key_start (pageNo_lt va g.big) g.big g.few, by unfold Plan.base; rw [ite_eq_left rfl]⟩

/-- An allowed access to a page succeeds, with one result, and changes no descriptor. -/
theorem Plan.Good.granted (h : L.Good) (g : Geometry c) (o : Open c L.kind) (mem : h.Holds g m) (f : L.Fits)
    (on : L.Page (pageNo c va)) (r : c.vaOutOfRange acc va = false)
    (al : Allowed c acc (L.w (pageNo c va)) (L.x (pageNo c va))) :
    ∃ attrs nG, (translate c m acc va).alts = [⟨.ok (L.place va) attrs nG (L.gp (pageNo c va)), none⟩] ∧
      attrs.device = false := by
  have k := h.kind
  have lt := h.frameLow _ on
  have a12 := frame12 h on
  have pm : c.el0Perms {} (L.leaf (pageNo c va)) = _ := pageWord_perms c k a12 lt
  have gr : Grants c acc va (BitVec.ofNat 64 (L.leaf (pageNo c va))) := by
    constructor
    · exact o.on
    · exact r
    · exact o.user
    · rw [leaf_num h on]; exact leaf_normal o rfl h on
    · intro e; rw [leaf_num h on, pm]; exact al.1 e
    · intro _ _; rw [leaf_num h on, pm]
    · intro e w; rw [leaf_num h on, pm]; exact al.2 e w
    · rw [leaf_num h on]; exact pageWord_still k a12 lt
  have t := (h.way g mem f on).translate (h.bottom g va).2 gr
  rw [leaf_num h on, h.output on] at t
  have gd : (L.leaf (pageNo c va)).testBit 50 = L.gp (pageNo c va) := pageWord_guard k a12 lt
  rw [gd] at t
  exact ⟨_, _, by rw [t]; rfl, leaf_normal o rfl h on⟩

/-- Every other access faults. -/
theorem Plan.Good.refused (h : L.Good) (g : Geometry c) (o : Open c L.kind) (mem : h.Holds g m) (f : L.Fits)
    (no : ¬ (L.Page (pageNo c va) ∧ c.vaOutOfRange acc va = false ∧
      Allowed c acc (L.w (pageNo c va)) (L.x (pageNo c va)))) : Faults (translate c m acc va) := by
  by_cases r : c.vaOutOfRange acc va = false
  · by_cases on : L.Page (pageNo c va)
    · have a12 := frame12 h on
      have pm : c.el0Perms {} (L.leaf (pageNo c va)) = _ := pageWord_perms c h.kind a12 (h.frameLow _ on)
      have na : ¬ Allowed c acc (L.w (pageNo c va)) (L.x (pageNo c va)) := fun a => no ⟨on, r, a⟩
      refine denied (h.way g mem f on) (h.bottom g va).2 (by rw [leaf_num h on]; exact leaf_normal o rfl h on) ?_
      rw [leaf_num h on, pm]
      unfold Allowed at na
      generalize L.w (pageNo c va) = w at na ⊢
      generalize L.x (pageNo c va) = x at na ⊢
      generalize c.wxn = z at na ⊢
      cases ft : acc.fetch <;> cases wr : acc.write <;> cases z <;> cases w <;> cases x <;> simp_all
    · intro alt ha pa attrs nG gp ok
      obtain ⟨rs, e, run, _⟩ := h.miss g mem on 4 c.startLevel {} (Nat.le_refl _) g.start.1
        (.inl ⟨rfl, (h.bottom g va).1⟩)
      rw [(h.bottom g va).2] at run
      obtain ⟨e1, e2⟩ := e
      simp only [translate, o.on, o.user, r, Bool.or_self, Bool.false_eq_true, ite_false, run,
        List.mem_singleton] at ha
      subst ha; cases ok
  · intro alt ha pa attrs nG gp ok
    have r : c.vaOutOfRange acc va = true := by simpa using r
    simp only [translate, r, Bool.or_true, Bool.true_or, ite_true, List.mem_singleton] at ha
    subst ha; cases ok

/-- A translation reads only the tables. -/
theorem Plan.Good.only_tables (h : L.Good) (g : Geometry c) (mem : h.Holds g m) (f : L.Fits) :
    ∀ d ∈ (translate c m acc va).reads, ∀ i < 8, L.Table (d + i) := by
  have walk : ∀ d ∈ (c.walkFrom m va 4 c.startLevel c.tableBase0 {}).1, ∀ i < 8, L.Table (d + i) := by
    by_cases on : L.Page (pageNo c va)
    · rw [(h.way g mem f on).full (h.bottom g va).2]
      intro d hd i hi
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hd
      have hl := List.mem_range'_1.mp hl
      have t := h.tab g (l := l) (by omega) (by have := g.start.1; omega) on
      rw [h.addr g t (by omega) (by have := g.start.1; omega)]
      exact ⟨l, _, _, i, t, g.used l va, hi, rfl⟩
    · obtain ⟨rs, e, run, all⟩ := h.miss g mem on 4 c.startLevel {} (Nat.le_refl _) g.start.1
        (.inl ⟨rfl, (h.bottom g va).1⟩)
      rw [(h.bottom g va).2] at run
      rw [run]; exact all
  intro d hd
  apply walk d
  unfold translate at hd
  split at hd
  · simp at hd
  · revert hd
    rcases c.walkFrom m va 4 c.startLevel c.tableBase0 {} with ⟨rs, e | ⟨l, a, b, t⟩⟩
    · exact id
    · exact id

end CertiFFI.Card.Entry.Interrupted.TwinPlan
end
