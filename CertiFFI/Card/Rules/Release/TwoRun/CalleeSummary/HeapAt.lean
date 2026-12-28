/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.HeapAtDefs
public import CertiFFI.Card.Rules.Release.Export.KitMem
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArrayStoreFrame
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArrayBeginUpdate
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.SArrayMemoryFrame
/-!
# `Release.TwoRun.CalleeSummary.HeapAt`: ported heap relations at an IsaWitness state

`machOf s m` reads the general registers from `s` and the bytes from the byte map `m`. A heap
relation `R` holds at `s` on the low EL0 addresses `F` (`HoldsAt`) when some byte map mirrors
`s`'s EL0 view on `F` and `R` holds at `machOf s m`.

`mirrors_store`: a kit store (`KitMem.PlannedWritePost`, under `ReadDescDisjoint` and
`WriteNoAlias`) of `n` nonwrapping bytes at `va` moves a mirror on `F` to `writeLE m va n data`.
With the ported `StoreEffect`/`CountStore`/`raw_store` lemmas this carries a heap relation across
a store cycle.
-/
open IsaWitness.Release.Export.KitMem (InFootX PlannedWritePost)
open IsaWitness.Release.Export.KitMem (InFoot WriteNoAlias)
@[expose] public section
open IsaWitness.Std IsaWitness.Std.Translate CertiFFI.Card.Rules.Release.Export.KitMem

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
set_option autoImplicit false

/-- **A kit store moves the mirror** to `writeLE m va n data`, for a write below `2 ^ 56`
(D2473: the store's frame is modulo the TBI tag; `LowVAs` makes the mirror set untagged). -/
theorem mirrors_store {s t : State} {m : ByteMap} {F : BitVec 64 → Prop} {va : BitVec 64}
    {n : Nat} {data : BitVec (n * 8)} (hm : Mirrors s m F) (hlow : LowVAs F)
    (hW : PlannedWritePost s va n data t)
    (hdis : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s) (hna : WriteNoAlias s va n)
    (hn : va.toNat + n ≤ 2 ^ 64) (hn56 : va.toNat + n ≤ 2 ^ 56) :
    Mirrors t (writeLE m va n data) F := by
  have hpost := hW.2 hdis hna
  intro x hx
  by_cases hf : InFootX va n x
  · obtain ⟨j, hj, rfl⟩ := hf
    rw [hpost.2 j hj, writeLE_in m va n data hj hn]
  · have hf' : ¬ InFoot va n x := fun h =>
      hf ((inFoot_iff_inFootX (Nat.lt_trans (hlow x hx) (by decide)) hn56).1 h)
    have hout : x.toNat < va.toNat ∨ va.toNat + n ≤ x.toNat := by
      rcases Nat.lt_or_ge x.toNat va.toNat with h | h
      · exact Or.inl h
      · rcases Nat.lt_or_ge x.toNat (va.toNat + n) with h2 | h2
        · refine absurd ⟨x.toNat - va.toNat, by omega, ?_⟩ hf
          apply BitVec.eq_of_toNat_eq
          rw [toNat_add_ofNat (by omega)]
          omega
        · exact Or.inr h2
    rw [hpost.1 x (hlow x hx).low hf', hm x hx, writeLE_out m va n data hout]

/-- A step that keeps every low EL0 byte keeps the mirror. -/
theorem mirrors_keep {s t : State} {m : ByteMap} {F : BitVec 64 → Prop}
    (hm : Mirrors s m F) (hlow : LowVAs F)
    (hk : ∀ x : BitVec 64, x.getLsbD 55 = false → el0ReadByte? t x = el0ReadByte? s x) :
    Mirrors t m F :=
  mirrors_of_view hm fun x hx => hk x (hlow x hx).low

/-- `machOf` after a store is the ported `StoreEffect` (same registers, `writeLE` bytes). -/
theorem storeEffect_machOf (s t : State) (m : ByteMap) (va : BitVec 64) (n : Nat)
    (data : BitVec (n * 8)) (hn : va.toNat + n ≤ 2 ^ 64) (hg : t.regs.gpr = s.regs.gpr) :
    Rep.StoreEffect n va data (machOf s m) (machOf t (writeLE m va n data)) ∧
      (machOf t (writeLE m va n data)).gpr = (machOf s m).gpr :=
  ⟨⟨hn, rfl⟩, hg⟩

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
