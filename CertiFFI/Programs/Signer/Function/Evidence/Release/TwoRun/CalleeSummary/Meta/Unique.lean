/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta.AllocMeta
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta
open IsaWitness.Std.UserView.Abi
set_option autoImplicit false

variable {v w : View} {lo m t : VA} {n : Nat} {P : List PageS} {live : List (VA × Nat)}

private theorem chain_unique {a b : List VA} {u : VA}
    (h : Chain v u a) (k : Chain v u b) : a = b := by
  induction a generalizing b u with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys =>
      change u = 0#64 at h
      rw [Chain] at k
      exact (k.2.1 (k.1.symm.trans h)).elim
  | cons x xs ih =>
    rw [Chain] at h
    cases b with
    | nil =>
      rw [Chain] at k
      exact (h.2.1 (h.1.symm.trans k)).elim
    | cons y ys =>
      rw [Chain] at k
      obtain ⟨rfl, _, nx, hx, cx⟩ := h
      obtain ⟨rfl, _, ny, hy, cy⟩ := k
      cases Option.some.inj (hx.symm.trans hy)
      rw [ih cx cy]

private theorem page_unique {g g' : PageG} {f l a f' l' a' : List VA}
    (h : PageMeta v g f l a) (k : PageMeta v g' f' l' a') (e : g.base = g'.base) :
    g = g' ∧ f = f' ∧ l = l' := by
  obtain ⟨⟨_, bs, ⟨i, hi, si⟩, cp⟩, _, _, _, _, ⟨u, hu, cu⟩, ⟨r, hr, cr⟩, _⟩ := h
  obtain ⟨⟨_, bs', ⟨j, hj, sj⟩, cp'⟩, _, _, _, _, ⟨u', hu', cu'⟩, ⟨r', hr', cr'⟩, _⟩ := k
  rw [e] at bs hi si cp hu hr
  cases Option.some.inj (hi.symm.trans hj)
  cases Option.some.inj (hu.symm.trans hu')
  cases Option.some.inj (hr.symm.trans hr')
  refine ⟨?_, chain_unique cu cu', chain_unique cr cr'⟩
  have eb := Option.some.inj (bs.symm.trans bs')
  have ec := Option.some.inj (cp.symm.trans cp')
  have es := si.trans sj.symm
  cases g
  cases g'
  simp_all only

/-- Complete non-null page descriptions of one view agree on the private footprint, even
if they enumerate pages or allocated blocks in different orders. -/
theorem AllocMeta.priv_subset {Q : List PageS} {other : List (VA × Nat)}
    (hp : AllocMeta v lo n m t P live) (hq : AllocMeta v lo n m t Q other)
    (nz : ∀ p ∈ P, p.g.base ≠ 0#64) {a : VA}
    (ha : privMeta v lo n m t P a) : privMeta v lo n m t Q a := by
  obtain ⟨_, _, arena, pages, blocks, _⟩ := hp
  have same (p : PageS) (h : p ∈ P) :
      ∃ q ∈ Q, p.g = q.g ∧ p.free = q.free ∧ p.loc = q.loc := by
    have page := pages p h
    have hb : p.g.block 0 ∈ p.g.blocks :=
      List.mem_map.mpr ⟨0, List.mem_range.mpr page.2.2.1, rfl⟩
    have hi : p.g.InBlockAt (p.g.block 0) (p.g.block 0) :=
      ⟨0, Nat.lt_of_lt_of_le (by decide) page.2.1, by simp⟩
    obtain ⟨q, hq', e⟩ := hq.2.1 _ _ (arena p h _ (.inr ⟨_, hb, hi⟩))
      (blocks p h _ hb _ hi) (nz p h)
    exact ⟨q, hq', page_unique (pages p h) (hq.2.2.2.1 q hq') e.symm⟩
  rcases ha with hm | ⟨p, h, hs⟩ | ⟨p, h, b, hb, hi⟩ | ht
  · exact .inl hm
  · obtain ⟨q, hq', e, _⟩ := same p h
    exact .inr (.inl ⟨q, hq', e ▸ hs⟩)
  · obtain ⟨q, hq', e, ef, el⟩ := same p h
    rw [ef, el] at hb
    exact .inr (.inr (.inl ⟨q, hq', b, hb, e ▸ hi⟩))
  · exact .inr (.inr (.inr ht))

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta
end
