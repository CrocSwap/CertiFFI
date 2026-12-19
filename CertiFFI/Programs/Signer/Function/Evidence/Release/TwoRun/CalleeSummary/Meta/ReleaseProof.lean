/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta.Release
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta.Stable

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta
open IsaWitness.Std.UserView.Abi Transport
set_option autoImplicit false

variable {v w : View} {lo m t a hd : VA} {n : Nat} {q : PageS} {qs : List PageS}
  {live : List (VA × Nat)}

private theorem releasedPage
    (hp : PageMeta v q.g q.free q.loc q.alloc) (ha : a ∈ q.alloc) (nz : a ≠ 0#64)
    (keep : ∀ x, retained v lo n m t q qs x → w.mem x = v.mem x)
    (old : rd64 v (addr q.g.base 24) = some hd) (link : rd64 w a = some hd)
    (head : rd64 w (addr q.g.base 24) = some a)
    (used : readLE w (addr q.g.base 16) 4 = some (q.alloc.length - 1)) :
    PageMeta w q.g q.free (a :: q.loc) (q.alloc.erase a) := by
  obtain ⟨⟨e, bs, off, cap⟩, sz, pos, start, last, ⟨u, hu, cu⟩, ⟨r, hr, cr⟩, perm, -⟩ := hp
  have field (i k : Nat) (hk : i + k ≤ 64)
      (hr : i + k ≤ 16 ∨ 20 ≤ i ∧ i + k ≤ 24 ∨ 32 ≤ i) :=
    read_eq (v := v) (w := w) (addr q.g.base i) k (fun j hj =>
      keep _ (.inr (.inl ⟨i+j, by omega, by omega, advance _ _ _⟩)))
  have links (b : VA) (hb : b ∈ q.free ∨ b ∈ q.loc) :=
    word_eq (v := v) (w := w) b (fun i hi => keep _ (.inr (.inr ⟨b, hb, i, hi, rfl⟩)))
  have eq := Option.some.inj (hr.symm.trans old)
  subst r
  refine ⟨⟨e, (field 40 8 (by decide) (by decide)).trans bs, ?_,
    (field 20 2 (by decide) (by decide)).trans cap⟩, sz, pos, start, last,
    ⟨u, ?_, chain_keep cu (fun b hb => links b (.inl hb))⟩,
    ⟨a, head, ?_⟩, ?_, ?_⟩
  · rw [field 48 4 (by decide) (by decide)]
    exact off
  · unfold rd64 at hu ⊢
    rwa [field 8 8 (by decide) (by decide)]
  · rw [Chain]
    exact ⟨rfl, nz, hd, link, chain_keep cr (fun b hb => links b (.inr hb))⟩
  · apply List.Perm.trans _ perm
    rw [List.append_assoc, List.append_assoc]
    apply List.Perm.append_left
    rw [List.cons_append]
    exact List.perm_middle.symm.trans ((List.perm_cons_erase ha).symm.append_left _)
  · rwa [List.length_erase_of_mem ha]

/-- The three writes of local free preserve the allocator relation. No assumption about
register roots, reachability from the caller, or the contents of other live blocks. -/
theorem AllocMeta.release
    (h : AllocMeta v lo n m t (q :: qs) live) (ha : a ∈ q.alloc) (nz : a ≠ 0#64)
    (keep : ∀ x, retained v lo n m t q qs x → w.mem x = v.mem x)
    (old : rd64 v (addr q.g.base 24) = some hd) (link : rd64 w a = some hd)
    (head : rd64 w (addr q.g.base 24) = some a)
    (used : readLE w (addr q.g.base 16) 4 = some (q.alloc.length - 1)) :
    AllocMeta w lo n m t (q.release a :: qs) (live.filter (fun b => b.1 != a)) ∧
    ∀ x, privMeta w lo n m t (q.release a :: qs) x →
      privMeta v lo n m t (q :: qs) x ∨ q.g.InBlockAt a x := by
  obtain ⟨nd, complete, arena, pages, blocks, structs, ⟨heap, pg, tls, slot, ok⟩, hl, hn⟩ := h
  have fixed (x : VA) (hx : privMeta v lo n m t qs x) := keep x (.inl hx)
  have maps (x : VA) (hx : InArena lo n x) :=
    map_eq (m := m) (x := x) (v := v) (w := w) (fun a hw => fixed a (.inl ⟨x, hx, hw⟩))
  have et := word_eq (v := v) (w := w) (addr t 40) (fun i hi => fixed _ (.inr (.inr (.inr
    (.inl ⟨8+i, by omega, by rw [advance, ← Nat.add_assoc]⟩)))))
  have es := word_eq (v := v) (w := w) (addr heap 320) (fun i hi => fixed _ (.inr (.inr (.inr
    (.inr ⟨heap, tls, i, hi, advance _ _ _⟩)))))
  have geom (r : PageS) (hr : r ∈ q.release a :: qs) : ∃ z ∈ q :: qs, r.g = z.g := by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨q, by simp, rfl⟩
    · exact ⟨r, by simp [hr], rfl⟩
  have rev (r : PageS) (hr : r ∈ q :: qs) : ∃ z ∈ q.release a :: qs, z.g = r.g := by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · exact ⟨r, by simp [hr], rfl⟩
  constructor
  · refine ⟨nd, ?_, ?_, ?_, ?_, ?_, ⟨heap, pg, et.trans tls, es.trans slot, ?_⟩, ?_,
      hn.sublist (List.filter_sublist.map _)⟩
    · intro x p hx hp hne
      rw [(maps x hx).1] at hp
      obtain ⟨r, hr, e⟩ := complete x p hx hp hne
      obtain ⟨z, hz, rfl'⟩ := rev r hr
      exact ⟨z, hz, by rw [rfl', e]⟩
    · intro r hr
      obtain ⟨z, hz, e⟩ := geom r hr
      rw [e]
      exact arena z hz
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact releasedPage (pages q (by simp)) ha nz keep old link head used
      · exact page_keep hr fixed (pages r (by simp [hr]))
    · intro r hr b hb x hx
      obtain ⟨z, hz, e⟩ := geom r hr
      rw [e] at hb hx ⊢
      rw [(maps x (arena z hz x (.inr ⟨b, hb, hx⟩))).1]
      exact blocks z hz b hb x hx
    · intro r hr
      obtain ⟨z, hz, e⟩ := geom r hr
      rw [e]
      refine ⟨(structs z hz).1, ?_⟩
      intro x hx u hu
      obtain ⟨y, hy, g⟩ := geom u hu
      rw [g]
      exact (structs z hz).2 x hx y hy
    · rcases ok with ok | ⟨r, hr, e, sz⟩
      · exact .inl ok
      obtain ⟨z, hz, g⟩ := rev r hr
      exact .inr ⟨z, hz, by rw [g, e], by rw [g]; exact sz⟩
    · intro b hb
      obtain ⟨mem, ne⟩ := List.mem_filter.mp hb
      obtain ⟨r, hr, ba, sz⟩ := hl b mem
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨_, List.mem_cons_self, (List.mem_erase_of_ne (by simpa using ne)).mpr ba, sz⟩
      · exact ⟨r, by simp [hr], ba, sz⟩
  · intro x hx
    unfold privMeta at hx ⊢
    rw [et] at hx
    rcases hx with ⟨y, hy, hw⟩ | ⟨r, hr, hs⟩ | ⟨r, hr, b, hb, hi⟩ | ht
    · exact .inl (.inl ⟨y, hy, (maps y hy).2 x |>.mp hw⟩)
    · obtain ⟨z, hz, e⟩ := geom r hr
      rw [e] at hs
      exact .inl (.inr (.inl ⟨z, hz, hs⟩))
    · rcases List.mem_cons.mp hr with rfl | hr
      · change b ∈ q.free ∨ b ∈ a :: q.loc at hb
        rcases hb with h | h
        · exact .inl (.inr (.inr (.inl ⟨q, by simp, b, .inl h, hi⟩)))
        rcases List.mem_cons.mp h with rfl | h
        · exact .inr hi
        exact .inl (.inr (.inr (.inl ⟨q, by simp, b, .inr h, hi⟩)))
      · exact .inl (.inr (.inr (.inl ⟨r, by simp [hr], b, hb, hi⟩)))
    · exact .inl (.inr (.inr (.inr ht)))

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta
