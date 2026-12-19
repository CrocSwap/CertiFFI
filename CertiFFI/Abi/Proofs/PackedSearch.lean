/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Abi.Defs.PackedSearch

@[expose] public section
namespace CertiFFI.Abi.PackedSearch
set_option autoImplicit false

private theorem clear_at {target n k i : Nat} (h : clear target n k = true) (hi : i < k) :
    (n >>> (8*i)) % 2^32 ≠ target := by
  induction k generalizing i n with
  | zero => omega
  | succ k ih =>
    rw [clear, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      rw [show 8 * i.succ = 8 + 8*i by omega, Nat.shiftRight_add]
      exact ih h.2 (by omega)

private theorem page_at {target carry p n : Nat} {ns : List Nat}
    (h : page target carry ns = true) (hp : ns[p]? = some n) :
    clear target (pair n (ns.getD (p+1) carry)) 32 = true := by
  induction ns generalizing p with
  | nil => simp at hp
  | cons x xs ih =>
    rw [page, Bool.and_eq_true] at h
    cases p with
    | zero =>
      simp at hp
      subst x
      cases xs <;> exact h.1
    | succ p => exact ih h.2 (p := p) hp

private theorem search_at {target carry c : Nat} {cs : List (List Nat)} {ns : List Nat}
    (h : search target carry cs = true) (hc : cs[c]? = some ns) :
    page target ((cs.getD (c+1) [carry]).headD 0) ns = true := by
  induction cs generalizing c with
  | nil => simp at hc
  | cons x xs ih =>
    rw [search, Bool.and_eq_true] at h
    cases c with
    | zero =>
      simp at hc
      subst x
      cases xs <;> exact h.1
    | succ c => exact ih h.2 (c := c) hc

/-- Little-endian 64 bits starting at byte i of piece p in page c.
A short final page is padded with zeros. -/
def window (cs : List (List Nat)) (c p i : Nat) : Nat :=
  let ns := cs.getD c []
  let carry := (cs.getD (c+1) []).headD 0
  (pair (ns.getD p 0) (ns.getD (p+1) carry) >>> (8*i)) % 2^64

theorem check_sound {target start len c p i n : Nat} {cs : List (List Nat)} {ns : List Nat}
    (checkOK : check target cs start len = true) (small : target < 2^32)
    (lo : start ≤ c) (hi : c < start + len) (hc : cs[c]? = some ns)
    (hp : ns[p]? = some n) (lane : i < 32) :
    window cs c p i ≠ target := by
  have x : ((cs.drop start).take len)[c-start]? = some ns := by
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_of_le lo, hc]
  have q := search_at checkOK x
  have y : (((cs.drop start).take len).getD (c-start+1)
      [(cs.getD (start+len) []).headD 0]).headD 0 = (cs.getD (c+1) []).headD 0 := by
    simp only [List.getD_eq_getElem?_getD]
    by_cases h : c-start+1 < len
    · rw [List.getElem?_take_of_lt h, List.getElem?_drop,
          show start + (c-start+1) = c+1 by omega]
      cases next : cs[c+1]? with
      | some => rfl
      | none =>
        have endPos := List.getElem?_eq_none_iff.mp next
        rw [List.getElem?_eq_none (show cs.length ≤ start + len by omega)]
        rfl
    · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
          show start+len = c+1 by omega]
      rfl
  rw [y] at q
  have miss := clear_at (page_at q hp) lane
  unfold window
  simp only [List.getD_eq_getElem?_getD, hc, hp, Option.getD_some]
  intro eq
  have m := congrArg (fun a => a % 2^32) eq
  rw [Nat.mod_mod_of_dvd _ (show 2^32 ∣ 2^64 by decide), Nat.mod_eq_of_lt small] at m
  exact miss m

/-- Every page and piece up to the file length is present, with no
short interior page. -/
def shape : Nat → List (List Nat) → Bool
  | size, [] => size == 0
  | size, ns :: rest =>
      0 < size && ns.length == min 128 ((size+31)/32) && shape (size-4096) rest

theorem shape_at {size j : Nat} {cs : List (List Nat)}
    (ok : shape size cs = true) (hj : j < size) :
    ∃ ns n, cs[j / 4096]? = some ns ∧ ns[j % 4096 / 32]? = some n := by
  induction cs generalizing size j with
  | nil => simp [shape] at ok; omega
  | cons x xs ih =>
    simp only [shape, Bool.and_eq_true, beq_iff_eq] at ok
    by_cases h : j < 4096
    · rw [Nat.div_eq_of_lt h]
      have hp : j % 4096 / 32 < x.length := by rw [ok.1.2]; omega
      exact ⟨x, _, rfl, List.getElem?_eq_getElem hp⟩
    · obtain ⟨ns,n,hc,hp⟩ := ih ok.2 (j := j-4096) (by omega)
      rw [show j/4096 = (j-4096)/4096 + 1 by omega, List.getElem?_cons_succ,
        show j%4096 = (j-4096)%4096 by omega]
      exact ⟨ns,n,hc,hp⟩
end CertiFFI.Abi.PackedSearch
