/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.InterruptedTwinBuilt

/-! From the walks in a built memory to the access conditions at the twin.
Even a byte reached by a fetch has a normal read mapping. Table separation
and the absence of writable aliases are proved on all translated addresses. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Interrupted
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Translate
open CertiFFI.Card.Interrupt
set_option autoImplicit false

namespace Built

variable {F Page : VA → Prop} {k : LinuxK} {s t : State} {place : VA → Nat}
  {w x : VA → Bool} {Table : Nat → Prop} {v : VA} {p : Nat}

private def Reaches (t : State) (v : VA) (a : Translate.Access) (p : Nat) : Prop :=
  ∃ c u, cfgAt t v = some c ∧ okResult (translate c (memOf t) a v) = some (p, u)

private theorem byRead (h : el0ReadPA? t v = some p) :
    Reaches t v ⟨false, true, false, true⟩ p := by
  simp only [el0ReadPA?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨c, cfg, ⟨_, u⟩, ok, eq⟩ := h
  cases eq
  exact ⟨c, u, cfg, ok⟩

private theorem byFetch (h : el0FetchPA? t v = some p) :
    Reaches t v ⟨true, false, false, true⟩ p := by
  simp only [el0FetchPA?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨c, cfg, ⟨_, u⟩, ok, eq⟩ := h
  cases eq
  exact ⟨c, u, cfg, ok⟩

private theorem byWrite (h : Leak.el0WritePA? t v = some p) :
    Reaches t v ⟨false, false, true, true⟩ p := by
  simp only [Leak.el0WritePA?, el0Write?, Option.map_eq_some_iff, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at h
  obtain ⟨⟨_, u⟩, ⟨c, cfg, ok⟩, rfl⟩ := h
  exact ⟨c, u, cfg, ok⟩

private theorem ofRead {c : Cfg} {attrs : Attrs} {ng gp : Bool} (cfg : cfgAt t v = some c)
    (hit : (translate c (memOf t) ⟨false, true, false, true⟩ v).alts =
      [⟨.ok p attrs ng gp, none⟩]) (normal : attrs.device = false) :
    el0ReadPA? t v = some p ∧ ∃ m, userMap t v = some m ∧ m.pa = p ∧ m.attrs.device = false := by
  have ar : okAttrs (translate c (memOf t) ⟨false, true, false, true⟩ v) = some (p, attrs) := by
    unfold okAttrs UserTranslation.okAttrs
    rw [hit]
  constructor
  · simp [el0ReadPA?, cfg, okResult, hit]
  · simp [userMap, readTranslation, UserTranslation.readTranslation, cfg, ar, Option.filter, normal]

private theorem observe (h : Built F k s t Page place w x Table) {a : Translate.Access}
    (low : v.getLsbD 55 = false) (tr : Reaches t v a p) :
    Page v ∧ p = place v ∧ (a.fetch = true → x v = true) ∧
      (a.fetch = false → a.write = true → w v = true) ∧
      el0ReadPA? t v = some p ∧ ∃ m, userMap t v = some m ∧ m.pa = p ∧ m.attrs.device = false := by
  obtain ⟨c, u, cfg, ok⟩ := tr
  unfold okResult at ok
  split at ok
  · rename_i pa attrs ng gp update alts
    cases ok
    have mem : Alt.mk (.ok p attrs ng gp) u ∈ (translate c (memOf t) a v).alts := by simp [alts]
    obtain ⟨page, eq, _, _, _, fx, wr⟩ := h.only v c a low cfg _ mem _ _ _ _ rfl
    obtain ⟨attr, n, g, hit, normal⟩ :=
      h.readable v c a low cfg ⟨_, mem, _, _, _, _, rfl⟩ ⟨false, true, false, true⟩ rfl rfl
    exact ⟨page, eq, fx, wr, ofRead cfg (eq.symm ▸ hit) normal⟩
  · cases ok

private theorem mapped (h : Built F k s t Page place w x Table) (low : v.getLsbD 55 = false)
    (tr : EntryY.translated t v p) :
    Page v ∧ p = place v ∧ el0ReadPA? t v = some p ∧
      ∃ m, userMap t v = some m ∧ m.pa = p ∧ m.attrs.device = false := by
  have hit : ∃ a, Reaches t v a p := by
    rcases tr with rd | wr | fx
    · exact ⟨_, byRead rd⟩
    · exact ⟨_, byWrite wr⟩
    · exact ⟨_, byFetch fx⟩
  obtain ⟨a, reach⟩ := hit
  obtain ⟨page, eq, _, _, r⟩ := h.observe low reach
  exact ⟨page, eq, r⟩

theorem tables (h : Built F k s t Page place w x Table) : Tables t := by
  intro v p low tr y c cfg a d rd i hi
  obtain ⟨page, rfl, _⟩ := h.mapped low tr
  exact fun eq => h.apart v page (eq.symm ▸ h.reads y c a cfg d rd i hi)

/-- The layout supplies all access clauses once Linux authorizes the
successful views. Its own declaration and kernel can be arbitrary. -/
theorem accessOf {G : VA → Prop} {l : LinuxK}
    (h : Built G l s t Page place w x Table) (block : UpperBlocked t)
    (read : ∀ v p, F v → el0ReadPA? t v = some p → space.Allows k v .read)
    (fetch : ∀ v p, F v → el0FetchPA? t v = some p → space.Allows k v .exec)
    (write : ∀ v p, F v → Leak.el0WritePA? t v = some p → space.Allows k v .write) :
    EntryY.AccessOK F k t := by
  have sep := h.tables.sep
  constructor
  · intro v p hv rd
    have low := block.low (.inl rd)
    obtain ⟨page, rfl, _⟩ := h.mapped low (.inl rd)
    refine ⟨read v _ hv rd, ?_⟩
    rw [rawRead sep low, rd]
    simp only [Option.bind_some, (h.ram v page).2, Bool.false_eq_true, ↓reduceIte]
  · exact fetch
  · exact write
  · intro v p _ tr
    have low := block.low tr
    obtain ⟨page, rfl, rd, mp⟩ := h.mapped low tr
    have ram := h.ram v page
    exact ⟨ram, visibleOfRead sep low rd ram.2 ram.1, mp⟩
  · intro v u p _ wr low tr
    obtain ⟨pv, e, _⟩ := h.mapped (block.low (.inr (.inl wr))) (.inr (.inl wr))
    obtain ⟨pu, f, _⟩ := h.mapped low tr
    exact (h.alias v u pv pu).mp (e.symm.trans f)
  · intro v u p q _ tag tv tu
    obtain ⟨pv, e, _⟩ := h.mapped (block.low tv) tv
    obtain ⟨pu, f, _⟩ := h.mapped (block.low tu) tu
    exact e.trans (((h.alias v u pv pu).mpr tag).trans f.symm)
  · exact h.tables

/-- A built memory satisfies the full OS access profile, even without closure of F. -/
theorem access (h : Built F k s t Page place w x Table) (block : UpperBlocked t) :
    EntryY.AccessOK F k t := by
  apply h.accessOf block
  · exact fun v _ hv _ => h.mayRead v hv
  · intro v p hv fx
    exact h.mayFetch v hv ((h.observe (block.low (.inr (.inr fx))) (byFetch fx)).2.2.1 rfl)
  · intro v p hv wr
    exact h.mayWrite v hv ((h.observe (block.low (.inr (.inl wr))) (byWrite wr)).2.2.2.1 rfl rfl)

end Built

theorem builtAccess : BuiltAccess :=
  fun _ _ _ _ _ _ _ _ _ _ block built => built.access block

end CertiFFI.Card.Entry.Interrupted
end
