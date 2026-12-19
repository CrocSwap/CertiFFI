/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta.Pop
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta.Stable
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta
open IsaWitness.Std.UserView.Abi
set_option autoImplicit false

variable {v w : View} {lo m t : VA} {n : Nat} {P : List PageS} {live : List (VA × Nat)}

open Transport
variable {q : PageS} {qs : List PageS} {a nx : VA} {tail : List VA}

private theorem rechain {free alloc : List VA} {head : VA}
    (hp : PageMeta v q.g q.free q.loc q.alloc)
    (keep : ∀ x, q.keepFor free x → w.mem x = v.mem x)
    (headAt : rd64 w (addr q.g.base 8) = some head)
    (chain : Chain v head free)
    (perm : List.Perm (free ++ q.loc ++ alloc) (q.free ++ q.loc ++ q.alloc))
    (used : readLE w (addr q.g.base 16) 4 = some alloc.length) :
    PageMeta w q.g free q.loc alloc := by
  obtain ⟨⟨e, bs, off, cap⟩, sz, pos, start, last, _, ⟨r, hr, cr⟩, parts, _⟩ := hp
  have field (i k : Nat) (low : 20 ≤ i) (hi : i + k ≤ 64) :=
    read_eq (v := v) (w := w) (addr q.g.base i) k (fun j hj =>
      keep _ (.inl ⟨i+j, by omega, .inr (by omega), advance _ _ _⟩))
  have link (b : VA) (hb : b ∈ free ∨ b ∈ q.loc) :=
    word_eq (v := v) (w := w) b (fun i hi => keep _ (.inr ⟨b, hb, i, hi, rfl⟩))
  refine ⟨⟨e, (field 40 8 (by decide) (by decide)).trans bs, ?_,
      (field 20 2 (by decide) (by decide)).trans cap⟩, sz, pos, start, last,
    ⟨head, headAt, chain_keep chain (fun b hb => link b (.inl hb))⟩,
    ⟨r, ?_, chain_keep cr (fun b hb => link b (.inr hb))⟩, perm.trans parts, used⟩
  · rw [field 48 4 (by decide) (by decide)]
    exact off
  · unfold rd64 at hr ⊢
    rwa [field 24 8 (by decide) (by decide)]

private theorem untouched (hp : PageMeta v q.g q.free q.loc q.alloc)
    (keep : ∀ x, q.g.InStruct x ∨ q.keepFor q.free x → w.mem x = v.mem x) :
    PageMeta w q.g q.free q.loc q.alloc := by
  obtain ⟨hd, rh, ch⟩ := hp.2.2.2.2.2.1
  have field (i k : Nat) (hi : i + k ≤ 64) :=
    read_eq (v := v) (w := w) (addr q.g.base i) k (fun j hj =>
      keep _ (.inl ⟨i+j, by omega, advance _ _ _⟩))
  refine rechain hp (fun x hx => keep x (.inr hx)) ?_ ch (.refl _) ?_
  · unfold rd64 at rh ⊢
    rwa [field 8 8 (by decide)]
  · rw [field 16 4 (by decide)]
    exact hp.2.2.2.2.2.2.2.2

private theorem popped (hp : PageMeta v q.g q.free q.loc q.alloc)
    (active : q.free = a :: tail) (next : rd64 v a = some nx)
    (keep : ∀ x, q.keepFor q.free.tail x → w.mem x = v.mem x)
    (head : rd64 w (addr q.g.base 8) = some nx)
    (used : readLE w (addr q.g.base 16) 4 = some (q.alloc.length + 1)) :
    PageMeta w q.g q.free.tail q.loc (a :: q.alloc) := by
  obtain ⟨hd, _, ch⟩ := hp.2.2.2.2.2.1
  rw [active, Chain] at ch
  obtain ⟨_, _, y, hy, cy⟩ := ch
  cases Option.some.inj (next.symm.trans hy)
  refine rechain hp keep head ?_ ?_ used
  · rw [active]
    exact cy
  · rw [active, List.tail_cons, List.cons_append, List.cons_append]
    exact List.perm_middle

/-- The warm allocator changes a single active head and used count, dropping one free
link. Its TLS counter write does not enter the read set. The resulting private footprint
is contained in the old one. -/
theorem AllocMeta.pop {sz : Nat}
    (h : AllocMeta v lo n m t (q :: qs) live)
    (active : q.free = a :: tail) (next : rd64 v a = some nx)
    (keep : ∀ x, keepPop v lo n m t q qs x → w.mem x = v.mem x)
    (head : rd64 w (addr q.g.base 8) = some nx)
    (used : readLE w (addr q.g.base 16) 4 = some (q.alloc.length + 1))
    (fits : sz ≤ q.g.bsize) (fresh : a ∉ live.map Prod.fst) :
    AllocMeta w lo n m t (q.pop a :: qs) ((a, sz) :: live) ∧
    ∀ x, privMeta w lo n m t (q.pop a :: qs) x → privMeta v lo n m t (q :: qs) x := by
  obtain ⟨nd, complete, arena, pages, blocks, structs, ⟨heap, pg, tls, slot, ok⟩, hl, hn⟩ := h
  have maps (x : VA) (hx : InArena lo n x) :=
    map_eq (m := m) (x := x) (v := v) (w := w) (fun y hw => keep y (.inl ⟨x, hx, hw⟩))
  have et := word_eq (v := v) (w := w) (addr t 40) (fun i hi =>
    keep _ (.inr (.inl ⟨i, hi, rfl⟩)))
  have es := word_eq (v := v) (w := w) (addr heap 320) (fun i hi =>
    keep _ (.inr (.inr (.inl ⟨heap, tls, i, hi, rfl⟩))))
  have geom (r : PageS) (hr : r ∈ q.pop a :: qs) : ∃ z ∈ q :: qs, r.g = z.g := by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨q, by simp, rfl⟩
    · exact ⟨r, by simp [hr], rfl⟩
  have rev (r : PageS) (hr : r ∈ q :: qs) : ∃ z ∈ q.pop a :: qs, z.g = r.g := by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · exact ⟨r, by simp [hr], rfl⟩
  constructor
  · refine ⟨nd, ?_, ?_, ?_, ?_, ?_, ⟨heap, pg, et.trans tls, es.trans slot, ?_⟩, ?_,
      List.nodup_cons.mpr ⟨fresh, hn⟩⟩
    · intro x p hx hp hne
      rw [(maps x hx).1] at hp
      obtain ⟨r, hr, e⟩ := complete x p hx hp hne
      obtain ⟨z, hz, ez⟩ := rev r hr
      exact ⟨z, hz, by rw [ez, e]⟩
    · intro r hr
      obtain ⟨z, hz, e⟩ := geom r hr
      rw [e]
      exact arena z hz
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact popped (pages q (by simp)) active next
          (fun x hx => keep x (.inr (.inr (.inr (.inl hx))))) head used
      · exact untouched (pages r (by simp [hr]))
          (fun x hx => keep x (.inr (.inr (.inr (.inr ⟨r, hr, hx⟩)))))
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
    · rcases ok with ok | ⟨r, hr, e, size⟩
      · exact .inl ok
      obtain ⟨z, hz, g⟩ := rev r hr
      exact .inr ⟨z, hz, by rw [g, e], by rw [g]; exact size⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨_, List.mem_cons_self, List.mem_cons_self, fits⟩
      obtain ⟨r, hr, ba, size⟩ := hl b hb
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨_, List.mem_cons_self, List.mem_cons_of_mem _ ba, size⟩
      · exact ⟨r, by simp [hr], ba, size⟩
  · intro x hx
    unfold privMeta at hx ⊢
    rw [et] at hx
    rcases hx with ⟨y, hy, hw⟩ | ⟨r, hr, hs⟩ | ⟨r, hr, b, hb, hi⟩ | ht
    · exact .inl ⟨y, hy, (maps y hy).2 x |>.mp hw⟩
    · obtain ⟨z, hz, e⟩ := geom r hr
      rw [e] at hs
      exact .inr (.inl ⟨z, hz, hs⟩)
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact .inr (.inr (.inl ⟨q, by simp, b, hb.imp_left List.mem_of_mem_tail, hi⟩))
      · exact .inr (.inr (.inl ⟨r, by simp [hr], b, hb, hi⟩))
    · exact .inr (.inr (.inr ht))

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta
end
