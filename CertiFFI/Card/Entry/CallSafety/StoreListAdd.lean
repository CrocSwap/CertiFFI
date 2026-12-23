/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.StoreAdd
public import CertiFFI.Card.Entry.CallSafety.StoreListWords

/-! Forward word addition with overlapping arrays. A source in the destination
reads the current list. Only words outside the destination are snapshots. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.StoreLoop
open CertiFFI.Card.Walk (Bytes)
open CertiFFI.Card.Entry.CallSafety.Versions
set_option autoImplicit false

abbrev Source32 (n : Nat) := BitVec 32 ⊕ Fin n

def load32 {n : Nat} (xs : List (BitVec 32)) : Source32 n → BitVec 32
  | .inl x => x
  | .inr j => xs[j.val]?.getD 0

def update32 {n : Nat} (xs : List (BitVec 32)) (arg : Source32 n × Nat) :=
  xs.set arg.2 (xs[arg.2]?.getD 0 + load32 xs arg.1)

def forward32 (xs : List (BitVec 32)) (ys : List (Source32 xs.length)) :=
  ys.zipIdx.foldl update32 xs

def selector (V : Bytes) (dst p : BitVec 64) (n : Nat) : Source32 n :=
  if h : dst.toNat ≤ p.toNat ∧ (p.toNat - dst.toNat) / 4 < n then
    .inr ⟨_, h.2⟩
  else .inl ((read32 V p).getD 0)

def selectors (V : Bytes) (dst src : BitVec 64) (n : Nat) : List (Source32 n) :=
  List.ofFn fun i : Fin n => selector V dst (wordAt src i.val) n

@[simp] theorem selectors_length (V : Bytes) (dst src : BitVec 64) (n : Nat) :
    (selectors V dst src n).length = n := List.length_ofFn

variable {V U : Bytes} {dst src : BitVec 64} {n i : Nat} {xs : List (BitVec 32)}

private theorem live (h : Add32 V U dst src n i) (hi : i < n)
    (right : Present V src (4 * n)) (low : src.toNat + 4 * n ≤ 2^55)
    (da : dst.toNat % 4 = 0) (sa : src.toNat % 4 = 0)
    (len : xs.length = n) (cur : Words U dst 4 xs) :
    wordView U (wordAt src i) 4 (load32 xs (selector V dst (wordAt src i) n)) := by
  have hd := h.low
  have addr : (wordAt src i).toNat = src.toNat + 4 * i := by
    rw [wordAt, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 * i < 2^64), Nat.mod_eq_of_lt (by omega)]
  unfold selector
  split
  next inside =>
    let j := ((wordAt src i).toNat - dst.toNat) / 4
    have hj : j < n := inside.2
    have eq : wordAt src i = wordAt dst j := by
      apply BitVec.eq_of_toNat_eq
      rw [addr, wordAt, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 4 * j < 2^64), Nat.mod_eq_of_lt (by omega)]
      dsimp only [j]
      omega
    change wordView U (wordAt src i) 4 (xs[j]?.getD 0)
    rw [eq]
    exact cur j (by omega)
  next outside =>
    have sep : Apart dst (4 * i) (wordAt src i) 4 := by
      intro l hl
      rw [BitVec.toNat_sub, BitVec.toNat_add, addr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : l < 2^64),
        Nat.mod_eq_of_lt (by omega : src.toNat + 4 * i + l < 2^64)]
      omega
    have initial := (right.slice (4 * i) 4 (by omega)).word
    change wordView U (wordAt src i) 4 ((read32 V (wordAt src i)).getD 0)
    unfold wordAt
    rw [read32_of_view initial, Option.getD_some]
    exact View.carry initial (h.effect.keep sep)

private theorem simulate (start : Add32 V V dst src xs.length 0)
    (left : Words V dst 4 xs) (low : src.toNat + 4 * xs.length ≤ 2^55)
    (da : dst.toNat % 4 = 0) (sa : src.toNat % 4 = 0) (hi : i ≤ xs.length) :
    ∃ T, Add32 V T dst src xs.length i ∧
      let cur := ((selectors V dst src xs.length).zipIdx.take i).foldl update32 xs
      cur.length = xs.length ∧ Words T dst 4 cur := by
  induction i with
  | zero => exact ⟨V, start, rfl, left⟩
  | succ i ih =>
    obtain ⟨T, run, len, view⟩ := ih (by omega)
    let ys := selectors V dst src xs.length
    let cur := (ys.zipIdx.take i).foldl update32 xs
    have hit : i < cur.length := by
      rw [show cur.length = xs.length from len]
      exact hi
    have a := view i hit
    have b := live run hi start.right low da sa len view
    have step := run.step hi a b
    refine ⟨_, step, ?_⟩
    have valid : i < ys.zipIdx.length := by simpa [ys] using (show i < xs.length from hi)
    have entry : ys.zipIdx[i] = (selector V dst (wordAt src i) xs.length, i) := by
      rw [List.getElem_zipIdx]
      simp only [ys, selectors, List.getElem_ofFn, Nat.zero_add]
    rw [List.take_succ_eq_append_getElem valid, List.foldl_append, entry]
    simp only [List.foldl_cons, List.foldl_nil, update32, List.length_set]
    refine ⟨len, view.set ?_ hit ?_ ?_⟩
    · rw [len]
      exact run.low
    · exact wordView.ofPatch _ _ _ _ (by decide)
    · exact Effect.ofWord _ _ _ _

/-- Compare the author's fold with the final snapshot via the unique result of
`addWords`. Selectors are derived from the initial spans, never supplied by the caller. -/
theorem Add32.output {zs : List (BitVec 32)} (done : Add32 V U dst src xs.length xs.length)
    (left : Words V dst 4 xs) (right : Present V src (4 * xs.length))
    (low : src.toNat + 4 * xs.length ≤ 2^55) (da : dst.toNat % 4 = 0) (sa : src.toNat % 4 = 0)
    (eq : forward32 xs (selectors V dst src xs.length) = zs) :
    WordOutput V U dst 4 xs.length zs := by
  have present : Present V dst (4 * xs.length) := by
    intro j hj
    have lane := left (j / 4) (by omega) (j % 4) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at lane
    rw [lane]
    rfl
  obtain ⟨T, run, len, view⟩ := simulate (Add32.start done.low present right)
    left low da sa (Nat.le_refl _)
  have same : T = U := Option.some.inj (run.result.symm.trans done.result)
  subst T
  have all := List.take_of_length_le (l := (selectors V dst src xs.length).zipIdx)
    (show (selectors V dst src xs.length).zipIdx.length ≤ xs.length by simp)
  rw [all] at len view
  exact WordOutput.ofWords len view done.effect eq

end CertiFFI.Card.Entry.CallSafety.StoreLoop
end
