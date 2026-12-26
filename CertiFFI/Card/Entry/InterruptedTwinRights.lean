/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.InterruptedTwinStart
public import CertiFFI.Card.Entry.InterruptedTwinReadable

/-! Which Linux permissions a given layout needs. The layout can be a Built
with an empty declaration, so its original Linux conditions can all be vacuous.
The address test uses the real registers. Data and fetch can have different
tag modes. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Interrupted
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Translate
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open OSWitness.Deploy
set_option autoImplicit false

/-- Bit 55 selects the lower half, and the remaining high bits pass the
range check for this access. This test does not read a page table. -/
def InRange (s : State) (v : VA) (fetch : Bool) : Prop :=
  v.getLsbD 55 = false ∧ ∃ c, cfgAt s v = some c ∧
    c.vaOutOfRange ⟨fetch, !fetch, false, true⟩ v = false

/-- On covered bytes, Linux only has to authorize accesses in range.
The write bit and execute bit are those chosen for the twin's pages. -/
structure Rights (F : VA → Prop) (k : LinuxK) (s : State) (w x : VA → Bool) : Prop where
  read : ∀ v, F v → InRange s v false → space.Allows k v .read
  write : ∀ v, F v → InRange s v false → w v = true → space.Allows k v .write
  exec : ∀ v, F v → InRange s v true → x v = true → space.Allows k v .exec

namespace Built

variable {G F Page : VA → Prop} {k l : LinuxK} {s t : State} {place : VA → Nat}
  {w x : VA → Bool} {Table : Nat → Prop} {v : VA} {p : Nat}

private theorem view (h : Built G l s t Page place w x Table) (block : UpperBlocked s)
    (a : Translate.Access) :
    (∃ c u, cfgAt t v = some c ∧ okResult (translate c (memOf t) a v) = some (p, u)) ↔
      InRange s v a.fetch ∧ Page v ∧ p = place v ∧
        (a.fetch = true → x v = true) ∧ (a.fetch = false → a.write = true → w v = true) := by
  constructor
  · rintro ⟨c, u, cfg, ok⟩
    unfold okResult at ok
    split at ok
    · rename_i pa attrs ng gp update alts
      cases ok
      have mem : Alt.mk (.ok p attrs ng gp) u ∈ (translate c (memOf t) a v).alts := by simp [alts]
      have low : v.getLsbD 55 = false := by
        apply Bool.eq_false_iff.mpr
        exact fun hi => upper_fault (h.upper block) hi cfg a _ mem _ _ _ _ rfl
      obtain ⟨on, eq, _, _, _, rights⟩ := h.only v c a low cfg _ mem _ _ _ _ rfl
      have range := TwinRead.successRange mem rfl
      exact ⟨⟨low, c, (h.cfg v).symm.trans cfg, range⟩, on, eq, rights⟩
    · cases ok
  · rintro ⟨⟨low, c, cfg, range⟩, on, rfl, exec, write⟩
    have got := (h.cfg v).trans cfg
    obtain ⟨_, _, _, hit, _⟩ := h.hit v c a low got on range exec write
    exact ⟨c, none, got, by simp [okResult, hit]⟩

theorem read_iff (h : Built G l s t Page place w x Table) (block : UpperBlocked s) :
    el0ReadPA? t v = some p ↔ InRange s v false ∧ Page v ∧ p = place v := by
  have iff := h.view (v := v) (p := p) block ⟨false, true, false, true⟩
  simp only [Bool.false_eq_true, false_implies, implies_true, and_true] at iff
  rw [← iff]
  simp only [el0ReadPA?, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨c, cfg, ⟨_, u⟩, ok, eq⟩
    cases eq
    exact ⟨c, u, cfg, ok⟩
  · rintro ⟨c, u, cfg, ok⟩
    exact ⟨c, cfg, _, ok, rfl⟩

theorem write_iff (h : Built G l s t Page place w x Table) (block : UpperBlocked s) :
    Leak.el0WritePA? t v = some p ↔ InRange s v false ∧ Page v ∧ p = place v ∧ w v = true := by
  have iff := h.view (v := v) (p := p) block ⟨false, false, true, true⟩
  simp only [Bool.false_eq_true, false_implies, true_implies, true_and] at iff
  rw [← iff]
  simp only [Leak.el0WritePA?, el0Write?, Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨_, u⟩, ⟨c, cfg, ok⟩, rfl⟩
    exact ⟨c, u, cfg, ok⟩
  · rintro ⟨c, u, cfg, ok⟩
    exact ⟨_, ⟨c, cfg, ok⟩, rfl⟩

theorem fetch_iff (h : Built G l s t Page place w x Table) (block : UpperBlocked s) :
    el0FetchPA? t v = some p ↔ InRange s v true ∧ Page v ∧ p = place v ∧ x v = true := by
  have iff := h.view (v := v) (p := p) block ⟨true, false, false, true⟩
  simp only [Bool.true_eq_false, false_implies, true_implies, and_true] at iff
  rw [← iff]
  simp only [el0FetchPA?, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨c, cfg, ⟨_, u⟩, ok, eq⟩
    cases eq
    exact ⟨c, u, cfg, ok⟩
  · rintro ⟨c, u, cfg, ok⟩
    exact ⟨c, cfg, _, ok, rfl⟩

/-- All seven OS access clauses reduce to three Linux permission tests.
Coverage here and below only concerns data addresses in range. -/
theorem access_iff (h : Built G l s t Page place w x Table) (block : UpperBlocked s)
    (cover : ∀ v, F v → InRange s v false → Page v) :
    EntryY.AccessOK F k t ↔ Rights F k s w x := by
  constructor
  · intro access
    constructor
    · intro v hv r
      exact (access.read v _ hv ((h.read_iff block).mpr ⟨r, cover v hv r, rfl⟩)).1
    · intro v hv r wv
      exact access.write v _ hv ((h.write_iff block).mpr ⟨r, cover v hv r, rfl, wv⟩)
    · intro v hv r xv
      obtain ⟨low, c, cfg, ok⟩ := id r
      have dr : InRange s v false := ⟨low, c, cfg, TwinRead.dataRange low ok rfl⟩
      exact access.fetch v _ hv ((h.fetch_iff block).mpr ⟨r, cover v hv dr, rfl, xv⟩)
  · intro rights
    apply h.accessOf (h.upper block)
    · intro v p hv rd
      exact rights.read v hv ((h.read_iff block).mp rd).1
    · intro v p hv fx
      obtain ⟨r, _, _, xv⟩ := (h.fetch_iff block).mp fx
      exact rights.exec v hv r xv
    · intro v p hv wr
      obtain ⟨r, _, _, wv⟩ := (h.write_iff block).mp wr
      exact rights.write v hv r wv

/-- The byte equation is required precisely at in-range data addresses. -/
theorem contents_iff (h : Built G l s t Page place w x Table) (block : UpperBlocked s)
    (cover : ∀ v, F v → InRange s v false → Page v) :
    (∀ v, F v → Interrupt.content k s v = Interrupt.content k t v) ↔
    (∀ v, F v → InRange s v false → Interrupt.content k s v = t.mem.get? (place v)) := by
  have visible (v : VA) (hv : F v) (r : InRange s v false) :
      Interrupt.content k t v = t.mem.get? (place v) := by
    have on := cover v hv r
    have ram := h.ram v on
    have rd := (h.read_iff block).mpr ⟨r, on, rfl⟩
    exact visibleOfRead h.tables.sep r.1 rd ram.2 ram.1
  constructor
  · exact fun eq v hv r => (eq v hv).trans (visible v hv r)
  · intro bytes v hv
    by_cases r : InRange s v false
    · exact (bytes v hv r).trans (visible v hv r).symm
    · exact h.contentOutside block r k

/-- The layout need only be built for the empty declaration. The new
declaration requires coverage, permissions and a copy of each in-range
logical byte. No stored-byte or permission condition on rejected tags. -/
theorem twin_iff {P : VA → Prop} {r : Launch} (h : Built G l s t Page place w x Table)
    (level : s.regs.PSTATE.EL = 0#2) (real : entryConfig r P (MachineProfile s) k s)
    (cover : ∀ v, TagClosed P v → InRange s v false → Page v) :
    Twin r P k t s ↔ Rights (TagClosed P) k s w x ∧
      ∀ v, TagClosed P v → InRange s v false → Interrupt.content k s v = t.mem.get? (place v) := by
  rw [h.twinConditions level real]
  unfold entryConfig EntryY.Config at real
  rw [ite_eq_left level] at real
  have block := real.1.2.replay.2.2.1
  exact and_congr (h.access_iff block cover) (h.contents_iff block cover)

end Built
end CertiFFI.Card.Entry.Interrupted
end
