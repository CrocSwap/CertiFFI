/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SvebNextR
public import IsaWitness.Release.Interface.InstructionBytes

public import CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf
public import IsaWitness.Release.Export.CodeFetchView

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
open IsaWitness.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.SvebNextR
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Release.Export.CodeFetchView CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf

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
