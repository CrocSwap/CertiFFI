/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta.AllocMeta
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta
open IsaWitness.Std.UserView.Abi
set_option autoImplicit false

variable {v w : View} {lo m t : VA} {n : Nat} {P : List PageS} {live : List (VA × Nat)}

private theorem read_eq (a : VA) (k : Nat)
    (h : ∀ i, i < k → w.mem (addr a i) = v.mem (addr a i)) :
    readLE w a k = readLE v a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have hz : w.mem a = v.mem a := by simpa [addr] using h 0 (by omega)
    rw [readLE, readLE, hz, ih (addr a 1)]
    intro i hi
    simpa [addr, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)] using
      h (1+i) (by omega)

private theorem word_eq (a : VA)
    (h : ∀ i, i < 8 → w.mem (addr a i) = v.mem (addr a i)) :
    rd64 w a = rd64 v a := by rw [rd64, rd64, read_eq a 8 h]

private theorem map_eq {x : VA}
    (h : ∀ a, MapWord v m x a → w.mem a = v.mem a) :
    pageOf w m x = pageOf v m x ∧ ∀ a, MapWord w m x a ↔ MapWord v m x a := by
  have e := word_eq m (fun i hi => h _ (.inl ⟨i, hi, rfl⟩))
  constructor
  case right =>
    intro a
    unfold MapWord
    rw [e]
    have aux (l : VA) (hl : rd64 v m = some l) :=
      word_eq (l + ((x >>> 26) &&& 0x3ffffffff8#64))
        (fun i hi => h _ (.inr (.inl ⟨l, hl, i, hi, rfl⟩)))
    apply or_congr Iff.rfl
    apply or_congr Iff.rfl
    refine exists_congr fun l => exists_congr fun r => ?_
    by_cases hl : rd64 v m = some l
    · rw [aux l hl]
    · simp [hl]
  unfold pageOf
  rw [e]
  cases h1 : rd64 v m with
  | none => simp
  | some l =>
    have f := word_eq (l + ((x >>> 26) &&& 0x3ffffffff8#64))
      (fun i hi => h _ (.inr (.inl ⟨l, h1, i, hi, rfl⟩)))
    simp [f]
    cases h2 : rd64 v (l + ((x >>> 26) &&& 0x3ffffffff8#64)) with
    | none => simp
    | some r =>
      have g := word_eq (r + ((x >>> 16) &&& 0x1fff#64) * 8#64)
        (fun i hi => h _ (.inr (.inr ⟨l, r, h1, h2, i, hi, rfl⟩)))
      simp [g]

private theorem chain_keep {bs : List VA} {hd : VA} (hc : Chain v hd bs)
    (hw : ∀ b ∈ bs, rd64 w b = rd64 v b) : Chain w hd bs := by
  induction bs generalizing hd with
  | nil => exact hc
  | cons b bs ih =>
    rw [Chain] at hc ⊢
    obtain ⟨e, ne, nx, r, c⟩ := hc
    exact ⟨e, ne, nx, (hw b (by simp)).trans r, ih c (fun a ha => hw a (by simp [ha]))⟩

private theorem advance (a : VA) (i j : Nat) :
    addr (addr a i) j = addr a (i + j) := by
  simp only [addr, BitVec.ofNat_add, BitVec.add_assoc]

private theorem page_keep {q : PageS} (hq : q ∈ P)
    (h : ∀ a, privMeta v lo n m t P a → w.mem a = v.mem a)
    (hp : PageMeta v q.g q.free q.loc q.alloc) : PageMeta w q.g q.free q.loc q.alloc := by
  obtain ⟨⟨e, bs, off, cap⟩, sz, pos, start, last, ⟨u, hu, cu⟩, ⟨r, hr, cr⟩, perm, used⟩ := hp
  have field (i k : Nat) (hk : i + k ≤ 64) :=
    read_eq (addr q.g.base i) k (fun j hj =>
      h _ (.inr (.inl ⟨q, hq, i+j, by omega, advance _ _ _⟩)))
  have link (b : VA) (hb : b ∈ q.free ∨ b ∈ q.loc) :=
    word_eq b (fun i hi => h _ (.inr (.inr (.inl ⟨q, hq, b, hb, i, by omega, rfl⟩))))
  refine ⟨⟨e, (field 40 8 (by decide)).trans bs, ?_, (field 20 2 (by decide)).trans cap⟩,
    sz, pos, start, last, ⟨u, ?_, chain_keep cu (fun b hb => link b (.inl hb))⟩,
    ⟨r, ?_, chain_keep cr (fun b hb => link b (.inr hb))⟩, perm,
    (field 16 4 (by decide)).trans used⟩
  · rw [field 48 4 (by decide)]
    exact off
  · unfold rd64 at hu ⊢
    rwa [field 8 8 (by decide)]
  · unfold rd64 at hr ⊢
    rwa [field 24 8 (by decide)]

/-- All allocator reads, including the indirect map and both chains, are framed by the
entry footprint. The same page witnesses work afterwards and the footprint itself is unchanged. -/
theorem AllocMeta.stable (ha : AllocMeta v lo n m t P live)
    (h : ∀ a, privMeta v lo n m t P a → w.mem a = v.mem a) :
    AllocMeta w lo n m t P live ∧ privMeta w lo n m t P = privMeta v lo n m t P := by
  obtain ⟨nd, complete, arena, pages, blocks, structs, ⟨heap, pg, tls, slot, ok⟩, hl, hn⟩ := ha
  have maps (x : VA) (hx : InArena lo n x) :=
    map_eq (m := m) (x := x) (fun a hw => h a (.inl ⟨x, hx, hw⟩))
  have et := word_eq (addr t 40) (fun i hi => h _ (.inr (.inr (.inr (.inl
    ⟨8+i, by omega, by rw [advance, ← Nat.add_assoc]⟩)))))
  have es := word_eq (addr heap 320) (fun i hi => h _ (.inr (.inr (.inr (.inr
    ⟨heap, tls, i, hi, advance _ _ _⟩)))))
  constructor
  · refine ⟨nd, ?_, arena, fun q hq => page_keep hq h (pages q hq), ?_, structs,
      ⟨heap, pg, et.trans tls, es.trans slot, ok⟩, hl, hn⟩
    · intro x p hx
      rw [(maps x hx).1]
      exact complete x p hx
    · intro q hq b hb a ha
      rw [(maps a (arena q hq a (.inr ⟨b, hb, ha⟩))).1]
      exact blocks q hq b hb a ha
  · funext a
    apply propext
    unfold privMeta
    rw [et]
    refine or_congr (exists_congr fun x => ?_) Iff.rfl
    by_cases hx : InArena lo n x
    · rw [(maps x hx).2]
    · simp [hx]

namespace Transport

theorem read_eq (a : VA) (k : Nat)
    (h : ∀ i, i < k → w.mem (addr a i) = v.mem (addr a i)) :
    readLE w a k = readLE v a k :=
  Meta.read_eq a k h

theorem word_eq (a : VA)
    (h : ∀ i, i < 8 → w.mem (addr a i) = v.mem (addr a i)) :
    rd64 w a = rd64 v a :=
  Meta.word_eq a h

theorem map_eq {x : VA}
    (h : ∀ a, MapWord v m x a → w.mem a = v.mem a) :
    pageOf w m x = pageOf v m x ∧ ∀ a, MapWord w m x a ↔ MapWord v m x a :=
  Meta.map_eq h

theorem chain_keep {bs : List VA} {hd : VA} (hc : Chain v hd bs)
    (hw : ∀ b ∈ bs, rd64 w b = rd64 v b) : Chain w hd bs :=
  Meta.chain_keep hc hw

theorem advance (a : VA) (i j : Nat) :
    addr (addr a i) j = addr a (i + j) :=
  Meta.advance a i j

theorem page_keep {q : PageS} (hq : q ∈ P)
    (h : ∀ a, privMeta v lo n m t P a → w.mem a = v.mem a)
    (hp : PageMeta v q.g q.free q.loc q.alloc) : PageMeta w q.g q.free q.loc q.alloc :=
  Meta.page_keep hq h hp

end Transport

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Meta
end
