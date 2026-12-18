/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Interface.InstructionBytes

public import CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf
public import CertiFFI.Card.Rules.Release.Export.CodeFetchView

/-!
# `Release.Export.SvebNextR`: the next word's residency-free fetch facts (D2376 3c-3, sve-b)

Two machine lemmas the card's `NextWordFactsR` (`S3RebuildR`) needs at a line word, neither of
which asks a code byte to be resident:

* `fetchWord_eq_of_reads`: if each of the 4 bytes at `pc + i` that is EL0-fetchable is
  EL0-readable with value `bᵢ`, then any word a successful EL0 fetch at `pc` returns is
  `codeWord b0 b1 b2 b3`. It is an implication on a successful fetch; it asserts no
  fetchability. (Each fetched byte is fetchable, so it is readable with `bᵢ`, and a readable,
  fetchable byte is the fetched byte: `CodeFetchView.fetchByte_of_read`.)
* `hcfgR_of_codeLeaf`: at `PC = lineVA base k`, `CodeLeafOK base u` (SvebCodeLeaf, 3c-2; at an
  entry from `codeLeafOK_of_code`, kept along a run by `codeLeafOK_of_taken`) gives the fetch
  walk's empty residual and, when the walk succeeds, its 4 bytes non-MMIO and backed after the
  walk's leaf update (a leaf update only inserts bytes).

Witnesses: `D2049.SvebKit31`.
-/

@[expose] public section
open CertiFFI.Card.Rules.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.SvebNextR
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export.CodeFetchView CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf

/-- A byte the EL0 fetch returns is EL0-fetchable. -/
private theorem fetchPA_of_fetchByte {s : State} {x : BitVec 64} {b : BitVec 8}
    (h : el0FetchByte? s x = some b) : (el0FetchPA? s x).isSome := by
  unfold el0FetchByte? at h
  unfold el0FetchPA?
  rcases hc : cfgAt s x with _ | c
  · simp [hc] at h
  rcases h1 : okResult (translate c (memOf s) fetchAccess x) with _ | ⟨p, u⟩
  · simp [hc, h1] at h
  simp only [fetchAccess] at h1
  simp [h1]

private theorem byte_eq {s : State} {x : BitVec 64} {b c : BitVec 8}
    (hr : (el0FetchPA? s x).isSome → el0ReadByte? s x = some c)
    (h : el0FetchByte? s x = some b) : b = c := by
  have f := fetchPA_of_fetchByte h
  have := fetchByte_of_read (hr f) f
  rw [h] at this
  exact Option.some.inj this

/-- **Any word a successful EL0 fetch at `pc` returns is the word of the bytes read there**, given
that each fetchable byte at `pc + i` reads `bᵢ`. -/
theorem fetchWord_eq_of_reads {u : State} {pc : BitVec 64} {b0 b1 b2 b3 : BitVec 8}
    (h0 : (el0FetchPA? u pc).isSome → el0ReadByte? u pc = some b0)
    (h1 : (el0FetchPA? u (pc + 1)).isSome → el0ReadByte? u (pc + 1) = some b1)
    (h2 : (el0FetchPA? u (pc + 2)).isSome → el0ReadByte? u (pc + 2) = some b2)
    (h3 : (el0FetchPA? u (pc + 3)).isSome → el0ReadByte? u (pc + 3) = some b3) :
    ∀ x, fetchWord? u pc = some x → x = codeWord b0 b1 b2 b3 := by
  intro x hx
  unfold fetchWord? at hx
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hx
  obtain ⟨c0, e0, c1, e1, c2, e2, c3, e3, rfl⟩ := hx
  obtain rfl := byte_eq h0 e0
  obtain rfl := byte_eq h1 e1
  obtain rfl := byte_eq h2 e2
  obtain rfl := byte_eq h3 e3
  rfl

/-- A leaf update only inserts bytes. -/
private theorem applyUpdate_isSome' (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8))
    (u : Option LeafUpdate) (a : Nat) (h : (m.get? a).isSome) :
    ((applyUpdate ee m u).get? a).isSome := by
  cases u with
  | none => exact h
  | some upd =>
    unfold applyUpdate
    have hfold : ∀ (is : List Nat) (m0 : Std.ExtHashMap Nat (BitVec 8)),
        (m0.get? a).isSome →
          ((is.foldl (fun m i =>
            let sh := 8 * if ee = true then 7 - i else i
            m.insert (upd.addr + i) (BitVec.ofNat 8 (upd.new.toNat >>> sh))) m0).get? a).isSome :=
              by
      intro is
      induction is with
      | nil => intro m0 hm0; exact hm0
      | cons i is ih =>
        intro m0 hm0
        refine ih _ ?_
        rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
        split
        · rfl
        · rwa [← Std.ExtHashMap.get?_eq_getElem?]
    exact hfold _ _ h

/-- **The fetch walk's facts at a line word from `CodeLeafOK`**: no residual, and a successful
walk reaches 4 non-MMIO bytes, backed after the walk's leaf update. -/
theorem hcfgR_of_codeLeaf {base : BitVec 64} {u : State} {k : Nat} (hL : CodeLeafOK base u)
    (hk : k < 35) (hp : u.regs._PC = lineVA base k) {c : Cfg}
    (hc : cfgAt u u.regs._PC = some c) :
    (translate c (memOf u) fetchAccess u.regs._PC).residuals = [] ∧
    ∀ pa up, okResult (translate c (memOf u) fetchAccess u.regs._PC) = some (pa, up) →
      ∀ i < 4, isMMIO (pa + i) = false ∧ ((applyUpdate c.ee u.mem up).get? (pa + i)).isSome := by
  rw [hp] at hc ⊢
  obtain ⟨r, b⟩ := hL k hk c hc
  refine ⟨r, fun pa up h i hi => ?_⟩
  obtain ⟨m, s⟩ := b pa up h i hi
  exact ⟨m, applyUpdate_isSome' _ _ _ _ s⟩

end CertiFFI.Card.Rules.Release.Export.SvebNextR
