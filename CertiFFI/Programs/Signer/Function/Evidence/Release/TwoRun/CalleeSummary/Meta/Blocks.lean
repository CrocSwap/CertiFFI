/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta.AllocMeta
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta
open IsaWitness.Std.UserView.Abi
set_option autoImplicit false

variable {v w : View} {lo m t : VA} {n : Nat} {P : List PageS} {live : List (VA × Nat)}

variable {q r : PageS} {a b x : VA}

private theorem index_unique {g : PageG} (bound : g.start.toNat + g.cap * g.bsize ≤ 2^55)
    {i j : Nat} (hi : i < g.cap) (hj : j < g.cap)
    (ha : g.InBlockAt (g.block i) x) (hb : g.InBlockAt (g.block j) x) : i = j := by
  have pos {k : Nat} (hk : k < g.cap) (h : g.InBlockAt (g.block k) x) :
      g.start.toNat + k * g.bsize ≤ x.toNat ∧
      x.toNat < g.start.toNat + (k+1)*g.bsize := by
    obtain ⟨u, hu, e⟩ := h
    have hcap := Nat.mul_le_mul_right g.bsize hk
    rw [Nat.succ_mul] at hcap
    rw [e, PageG.block, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.succ_mul]
    omega
  have p := pos hi ha
  have t := pos hj hb
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (Nat.not_lt_of_ge (Nat.le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right g.bsize h) _) t.1) p.2).elim
  · exact h
  · exact (Nat.not_lt_of_ge (Nat.le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right g.bsize h) _) p.1) t.2).elim

theorem PageMeta.partition_nodup (h : PageMeta v q.g q.free q.loc q.alloc) :
    (q.free ++ q.loc ++ q.alloc).Nodup := by
  obtain ⟨_, sz, _, _, bound, _, _, perm, _⟩ := h
  apply perm.symm.nodup
  apply List.pairwise_map.mpr
  refine List.nodup_range.imp_of_mem ?_
  intro i j hi hj ne eq
  have inB : q.g.InBlockAt (q.g.block i) (q.g.block i) :=
    ⟨0, by omega, by simp⟩
  exact ne (index_unique bound (List.mem_range.mp hi) (List.mem_range.mp hj) inB
    (by rw [← eq]; exact inB))

private theorem same_page {Q : List PageS} (nd : (Q.map (·.g.base)).Nodup)
    (hq : q ∈ Q) (hr : r ∈ Q) (eq : q.g.base = r.g.base) : q = r := by
  induction Q with
  | nil => simp at hq
  | cons p ps ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hq with rfl | hq₁ <;> rcases List.mem_cons.mp hr with rfl | hr₁
    · rfl
    · exact (hn (List.mem_map.mpr ⟨r, hr₁, eq.symm⟩)).elim
    · exact (hn (List.mem_map.mpr ⟨q, hq₁, eq⟩)).elim
    · exact ih ht hq₁ hr₁

/-- The page map separates distinct pages. Within a page, geometry separates blocks. -/
theorem AllocMeta.same_block (h : AllocMeta v lo n m t P live)
    (hq : q ∈ P) (hr : r ∈ P) (ha : a ∈ q.g.blocks) (hb : b ∈ r.g.blocks)
    (hx : q.g.InBlockAt a x) (hy : r.g.InBlockAt b x) : q = r ∧ a = b := by
  obtain ⟨nd, _, _, pages, blocks, _⟩ := h
  have eq := Option.some.inj ((blocks q hq a ha x hx).symm.trans (blocks r hr b hb x hy))
  cases same_page nd hq hr eq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
  have bound := (pages q hq).2.2.2.2.1
  exact ⟨rfl, congrArg q.g.block
    (index_unique bound (List.mem_range.mp hi) (List.mem_range.mp hj) hx hy)⟩

/-- At an allocated block the only possible private reads are indirect or TLS words.
The caller proves those disjoint separately from the page partition. -/
theorem AllocMeta.alloc_not_private (h : AllocMeta v lo n m t P live)
    (hq : q ∈ P) (ha : a ∈ q.alloc) (hx : q.g.InBlockAt a x)
    (map : ∀ y, InArena lo n y → ¬ MapWord v m y x)
    (tls : ¬ ∃ j, j < 16 ∧ x = addr t (32+j))
    (slot : ¬ ∃ heap, rd64 v (addr t 40) = some heap ∧ ∃ j, j < 8 ∧ x = addr heap (320+j)) :
    ¬ privMeta v lo n m t P x := by
  have pages := h.2.2.2.1
  have parts (z : PageS) (hz : z ∈ P) := (pages z hz).2.2.2.2.2.2.2.1
  have block := (parts q hq).mem_iff.mp (List.mem_append_right _ ha)
  rintro (⟨y, hy, hm⟩ | ⟨r, hr, hs⟩ | ⟨r, hr, b, hb, hi⟩ | ht | hd)
  · exact map y hy hm
  · exact (h.2.2.2.2.2.1 r hr).2 x hs q hq |>.2 a block hx
  · have mem := List.mem_append.mpr hb
    have other := (parts r hr).mem_iff.mp (List.mem_append_left _ mem)
    obtain ⟨rfl, rfl⟩ := h.same_block hq hr block other hx hi
    exact (List.nodup_append.mp (pages q hq).partition_nodup).2.2 _ mem _ ha rfl
  · exact tls ht
  · exact slot hd

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta
end
