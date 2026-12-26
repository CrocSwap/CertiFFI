/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.InterruptedTwinResult
public import CertiFFI.Card.Entry.InterruptedTwinBuilt
public import CertiFFI.Card.Entry.InterruptedTwinReadable
public import CertiFFI.Card.Entry.InterruptedTwinShape

/-! The memory of the twin: the tables of a plan and the declared bytes of the real start. It provides everything that
`Built` asks for. The conditions on the real start are `Real`, those on the places `Roomy`. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Interrupted.TwinPlan
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate TwinWalk TwinKeys TwinMemory
open CertiFFI.Card.Interrupt
set_option autoImplicit false

variable {c : Cfg} {F : VA → Prop} {k : LinuxK} {s : State} {L : Plan c}

/-- The places are ordinary memory and do not overlap. -/
structure Plan.Roomy (L : Plan c) : Prop where
  fits : L.Fits
  one : ∀ n n', L.Page n → L.Page n' → L.frame n = L.frame n' → n = n'
  page : ∀ n, L.Page n → ∀ j < 2 ^ granuleBits c.tgx, L.frame n + j < 2 ^ 48 ∧ isMMIO (L.frame n + j) = false
  tables : ∀ a, L.Table a → a < 2 ^ 48 ∧ isMMIO a = false
  clear : ∀ a, L.Table a → ∀ n, L.Page n → ∀ j < 2 ^ granuleBits c.tgx, pageBase a ≠ pageBase (L.frame n + j)

/-- The conditions on the real start and on the pages chosen for it. -/
structure Real (F : VA → Prop) (k : LinuxK) (s : State) (L : Plan c) : Prop where
  cfg : ∀ v : VA, v.getLsbD 55 = false → cfgAt s v = some c
  upper : UpperBlocked s
  covers : ∀ v, F v → v.getLsbD 55 = false → L.Page (pageNo c v) ∧ v.toNat % 2 ^ 56 < 2 ^ c.iaBits
  /-- Every declared byte is in memory, or Linux keeps it. -/
  known : ∀ v, F v → v.getLsbD 55 = false → (Interrupt.content k s v).isSome
  /-- The top byte of an address does not matter for the content. -/
  tagless : ∀ v u, F v → F u → TagAlias v u → Interrupt.content k s v = Interrupt.content k s u
  mayRead : ∀ v, F v → space.Allows k v .read
  mayWrite : ∀ v, F v → v.getLsbD 55 = false → L.w (pageNo c v) = true → space.Allows k v .write
  mayFetch : ∀ v, F v → v.getLsbD 55 = false → L.x (pageNo c v) = true → space.Allows k v .exec
  mark : ∀ v : VA, v.getLsbD 55 = false → c.vaOutOfRange UserView.fetchAccess v = false → L.Page (pageNo c v) →
    L.x (pageNo c v) = true → UserView.fetchGuarded s v = L.gp (pageNo c v)

/-- The address `v` is on one of the pages. -/
def On (L : Plan c) (v : VA) : Prop :=
  v.getLsbD 55 = false ∧ L.Page (pageNo c v) ∧ v.toNat % 2 ^ 56 < 2 ^ c.iaBits

open Classical in
/-- The declared byte at a physical address. -/
def data (F : VA → Prop) (k : LinuxK) (s : State) (L : Plan c) (a : Nat) : BitVec 8 :=
  if h : ∃ v, F v ∧ On L v ∧ L.place v = a then (Interrupt.content k s h.choose).getD 0 else 0

open Classical in
/-- Store table words in the byte order selected by the walk. Data bytes
stay at their original offsets, independently of that choice. -/
def Plan.Good.image (h : L.Good) (g : Geometry c) (bytes : Nat → BitVec 8) (a : Nat) : BitVec 8 :=
  if L.Table a then wordByte ((h.layout g).at (a / 8)) (byteIndex c.ee (a % 8)) else bytes a

def twinMem (F : VA → Prop) (k : LinuxK) (s : State) (h : L.Good) (g : Geometry c) : Std.ExtHashMap Nat (BitVec 8) :=
  full (h.image g (data F k s L)) (2 ^ 48)

def twin (F : VA → Prop) (k : LinuxK) (s : State) (h : L.Good) (g : Geometry c) : State := remade s (twinMem F k s h g)

theorem twin_get (h : L.Good) (g : Geometry c) (a : Nat) : (twin F k s h g).mem.get? a =
    if a < 2 ^ 48 then some (h.image g (data F k s L) a) else none := full_get _ _ _

theorem twin_holds (h : L.Good) (g : Geometry c) (r : L.Roomy) : h.Holds g (memOf (twin F k s h g)) := by
  intro l κ σ i t lt hi
  have tb : L.Table (L.base l κ + 8 * σ + i) := ⟨l, κ, σ, i, t, lt, hi, rfl⟩
  have b := h.base8 t
  have get := twin_get (F := F) (k := k) (s := s) h g (L.base l κ + 8 * σ + i)
  rw [ite_eq_left (r.tables _ tb).1] at get
  unfold memOf
  rw [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, get, Option.getD_some]
  rw [Plan.Good.image, ite_eq_left tb,
    show (L.base l κ + 8 * σ + i) / 8 = (L.base l κ + 8 * σ) / 8 by omega,
    show (L.base l κ + 8 * σ + i) % 8 = i by omega]

theorem cut (g : Geometry c) (v : VA) : v.toNat % 2 ^ c.iaBits =
    2 ^ granuleBits c.tgx * pageNo c v + v.toNat % 2 ^ granuleBits c.tgx := by
  have d := Nat.div_add_mod (v.toNat % 2 ^ c.iaBits) (2 ^ granuleBits c.tgx)
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_of_lt g.big))] at d
  exact d.symm

/-- Two addresses on the pages have the same place exactly if they differ only in the top byte. -/
theorem place_alias (h : L.Good) (g : Geometry c) (o : Open c L.kind) (r : L.Roomy) {v u : VA} (a : On L v) (b : On L u) :
    L.place v = L.place u ↔ TagAlias v u := by
  have small : ∀ x : VA, On L x → x.toNat % 2 ^ 56 = x.toNat % 2 ^ c.iaBits := by
    intro x hx
    rw [← Nat.mod_mod_of_dvd x.toNat (Nat.pow_dvd_pow 2 (show c.iaBits ≤ 56 by have := o.short; omega)),
      Nat.mod_eq_of_lt hx.2.2]
  unfold TagAlias
  rw [small v a, small u b]
  constructor
  · intro e
    unfold Plan.place at e
    have av := h.frameAligned _ a.2.1
    have au := h.frameAligned _ b.2.1
    have lv := Nat.mod_lt v.toNat (Nat.two_pow_pos (granuleBits c.tgx))
    have lu := Nat.mod_lt u.toNat (Nat.two_pow_pos (granuleBits c.tgx))
    have off : v.toNat % 2 ^ granuleBits c.tgx = u.toNat % 2 ^ granuleBits c.tgx := by
      have := congrArg (· % 2 ^ granuleBits c.tgx) e
      simpa [Nat.add_mod, av, au, Nat.mod_eq_of_lt lv, Nat.mod_eq_of_lt lu] using this
    have n := r.one _ _ a.2.1 b.2.1 (by omega)
    rw [cut g v, cut g u, n, off]
  · intro e
    have n : pageNo c v = pageNo c u := by unfold pageNo; rw [e]
    have off := congrArg (· % 2 ^ granuleBits c.tgx) e
    simp only [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_of_lt g.big))] at off
    unfold Plan.place; rw [n, off]

theorem base_in {f G j i : Nat} (al : f % 4096 = 0) (big : ∃ q, G = 4096 * q) (hj : j < G) (hi : i < 4096) :
    ∃ j' < G, pageBase (f + j) + i = f + j' := by
  obtain ⟨q, rfl⟩ := big
  refine ⟨j / 4096 * 4096 + i, ?_, ?_⟩
  · have : j / 4096 < q := Nat.div_lt_of_lt_mul hj
    omega
  · unfold pageBase; omega

/-- The memory of the twin provides what the certificate needs. -/
theorem built (h : L.Good) (g : Geometry c) (o : Open c L.kind) (r : L.Roomy) (real : Real F k s L) :
    Built F k s (twin F k s h g) (On L) L.place
      (fun v => L.w (pageNo c v) && !v.getLsbD 55)
      (fun v => (if c.wxn && L.w (pageNo c v) && L.x (pageNo c v) then false else L.x (pageNo c v)) && !v.getLsbD 55)
      L.Table := by
  have mem := twin_holds (F := F) (k := k) (s := s) h g r
  have cfgs (v : VA) : cfgAt (twin F k s h g) v = cfgAt s v := remade_cfg s _ v
  have low {v : VA} {d : Cfg} (lo : v.getLsbD 55 = false) (e : cfgAt (twin F k s h g) v = some d) : d = c := by
    rw [cfgs, real.cfg v lo] at e; exact (Option.some.inj e).symm
  have hit {v : VA} {a : IsaWitness.Std.Translate.Access} (lo : v.getLsbD 55 = false) (on : On L v)
      (rg : c.vaOutOfRange a v = false) (al : Allowed c a (L.w (pageNo c v)) (L.x (pageNo c v))) :=
    h.granted (va := v) g o mem r.fits on.2.1 rg al
  have good {v : VA} {a : IsaWitness.Std.Translate.Access}
      (ex : ∃ alt ∈ (translate c (memOf (twin F k s h g)) a v).alts, ∃ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp) :
      L.Page (pageNo c v) ∧ c.vaOutOfRange a v = false ∧ Allowed c a (L.w (pageNo c v)) (L.x (pageNo c v)) := by
    refine Classical.byContradiction fun no => ?_
    obtain ⟨alt, ha, pa, attrs, nG, gp, ok⟩ := ex
    exact h.refused g o mem r.fits no alt ha pa attrs nG gp ok
  have ram {a : Nat} (lt : a < 2 ^ 48) (nm : isMMIO a = false) : BackedRam (twin F k s h g) a :=
    ⟨by rw [twin_get, ite_eq_left lt]; rfl, nm⟩
  have off (v : VA) : v.toNat % 2 ^ granuleBits c.tgx < 2 ^ granuleBits c.tgx := Nat.mod_lt _ (Nat.two_pow_pos _)
  have quarter : ∃ q, 2 ^ granuleBits c.tgx = 4096 * q := Nat.pow_dvd_pow 2 (granule_ge (c := c))
  have sep : ∀ v, On L v → ∀ a, L.Table a → pageBase a ≠ pageBase (L.place v) :=
    fun v on a ta => r.clear a ta _ on.2.1 _ (off v)
  constructor
  · rfl
  · exact fun v hv lo => ⟨lo, real.covers v hv lo⟩
  · intro v d a lo e alt ha pa attrs nG gp ok
    obtain rfl := low lo e
    obtain ⟨on, rg, al⟩ := good ⟨alt, ha, pa, attrs, nG, gp, ok⟩
    have on' : On L v := ⟨lo, on, range_low o lo rg⟩
    obtain ⟨at', n, res, dev⟩ := hit lo on' rg al
    rw [res, List.mem_singleton] at ha
    subst ha
    cases ok
    refine ⟨on', rfl, dev, rfl, res, ?_, ?_⟩
    · intro f; simp only [lo, Bool.not_false, Bool.and_true]; exact al.1 f
    · intro f w; simp only [lo, Bool.not_false, Bool.and_true]; exact al.2 f w
  · intro v d a lo e ex b bf bw
    obtain rfl := low lo e
    obtain ⟨on, rg, _⟩ := good ex
    have on' : On L v := ⟨lo, on, range_low o lo rg⟩
    obtain ⟨at', n, res, dev⟩ := hit (a := b) lo on' (TwinRead.dataRange lo rg bf)
      ⟨fun x => absurd (bf.symm.trans x) (by decide), fun _ x => absurd (bw.symm.trans x) (by decide)⟩
    exact ⟨at', n, _, res, dev⟩
  · intro v d a lo e on rg fx wr
    obtain rfl := low lo e
    simp only [lo, Bool.not_false, Bool.and_true] at fx wr
    obtain ⟨at', n, res, dev⟩ := hit lo on rg ⟨fx, wr⟩
    exact ⟨at', n, _, res, dev⟩
  · intro v d a e x hx i hi
    cases up : v.getLsbD 55 with
    | false => obtain rfl := low up e; exact h.only_tables g mem r.fits x hx i hi
    | true =>
      rw [cfgs] at e
      have b := real.upper v d e up
      simp only [translate, b, Bool.or_true, ite_true, List.not_mem_nil] at hx
  · exact fun v on ta => sep v on _ ta rfl
  · exact fun v u a b => place_alias h g o r a b
  · intro v on
    obtain ⟨x, y⟩ := r.page _ on.2.1 _ (off v)
    exact ram x y
  · intro v on
    refine ⟨?_, ?_⟩
    · have x := (r.page _ on.2.1 _ (off v)).1
      unfold pageBase Plan.place
      omega
    · intro i hi
      obtain ⟨j, hj, e⟩ := base_in (frame12 h on.2.1) quarter (off v) hi
      unfold Plan.place
      rw [e]
      obtain ⟨x, y⟩ := r.page _ on.2.1 _ hj
      exact ram x y
  · exact sep
  · exact fun a ta => ram (r.tables a ta).1 (r.tables a ta).2
  · intro v b got
    unfold UserView.el0FetchGuarded? at got
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at got
    obtain ⟨d, e, got⟩ := got
    have lo : v.getLsbD 55 = false := by
      cases up : v.getLsbD 55 with
      | false => rfl
      | true =>
        rw [cfgs] at e
        have b := real.upper v d e up
        obtain ⟨_, _, _, _, got⟩ := TwinShape.guarded_inv got
        simp [translate, b] at got
    obtain rfl := low lo e
    obtain ⟨pa, attrs, nG, u, alts⟩ := TwinShape.guarded_inv got
    obtain ⟨on, rg, al⟩ := good (a := UserView.fetchAccess) ⟨_, by rw [alts]; exact List.mem_singleton_self _, _, _, _, _, rfl⟩
    obtain ⟨at', n, res, _⟩ := hit lo ⟨lo, on, range_low o lo rg⟩ rg al
    rw [alts] at res
    have x : L.x (pageNo d v) = true := by
      have := al.1 rfl
      split at this
      · cases this
      · exact this
    rw [real.mark v lo rg on x]
    simp only [List.cons.injEq, Alt.mk.injEq, Outcome.ok.injEq] at res
    exact res.1.1.2.2.2.symm
  · intro v hv lo
    have on : On L v := ⟨lo, real.covers v hv lo⟩
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (real.known v hv lo)
    refine ⟨b, ?_, hb⟩
    have nt : ¬ L.Table (L.place v) := fun ta => sep v on _ ta rfl
    have x := (r.page _ on.2.1 _ (off v)).1
    rw [twin_get, ite_eq_left (show L.place v < 2 ^ 48 from x), Plan.Good.image, ite_eq_right nt]
    have ex : ∃ u, F u ∧ On L u ∧ L.place u = L.place v := ⟨v, hv, on, rfl⟩
    unfold data
    rw [dite_eq_left ex]
    obtain ⟨fu, ou, pu⟩ := ex.choose_spec
    rw [real.tagless _ v fu hv ((place_alias h g o r ou on).mp pu), hb]
    rfl
  · exact real.mayRead
  · intro v hv w
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at w
    exact real.mayWrite v hv w.2 w.1
  · intro v hv x
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at x
    refine real.mayFetch v hv x.2 ?_
    have := x.1
    split at this
    · cases this
    · exact this

end CertiFFI.Card.Entry.Interrupted.TwinPlan
end
