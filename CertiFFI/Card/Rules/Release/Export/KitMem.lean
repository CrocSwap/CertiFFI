/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitMemDefs
public import CertiFFI.Card.Rules.Release.Export.SvebLdpRead

/-!
# `Release.Export.KitMem`: the card's memory view with own writes (D1999; kit L3.7)

Beyond the flag-only memory view (`PlannedReadPost`, `SvebCycleTaken.cycle_taken`): a store's
post (`PlannedWritePost`, the write twin of `PlannedReadPost`, produced by the store kit) and the
card's invariant `OwnWritesView` (CardFrame rev 2's `CardOwnWrites = W ∪ StackScratch`, Doug
21:05Z): from the card's entry, every low EL0-readable byte outside the own-write set is
unchanged. Loads, ALU and branches keep it (`ownWrites_flag`); stores whose footprint is inside the
set keep it (`ownWrites_store`), under no aliasing and no descriptor self-hit (`WriteNoAlias`,
reviewer-3 A1-A3); a later load reads the stored bytes (`store_readback`).

**Tag convention (D2473).** `InFoot` is the footprint MODULO THE TBI TAG (`TagEq`: equal after
clearing bits 63:56; bit 55 kept): a tagged twin of a written byte is in the footprint. So
`WriteNoAlias` A1 is satisfiable under `TBI0 = 1` (Linux EL0's default; the exact form,
`WriteNoAliasX`, is not), and the frames below do not claim tagged twins unchanged. At
`TBI0 = 0` a nonzero tag is non-canonical and unreadable, so the convention drops only
unreadable addresses. `InFootX` is the exact footprint (for writability and exact-VA facts);
on `Untagged` addresses the two agree (`inFoot_iff_inFootX`). Inclusion-defined address sets are
tag-closed with `TagClosed`, exclusion-defined ones tag-interior with `TagInterior`.
-/

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.KitMem
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

theorem tagInterior_le {F : BitVec 64 → Prop} {x : BitVec 64} (h : TagInterior F x) : F x :=
  h x rfl

theorem le_tagClosed {F : BitVec 64 → Prop} {x : BitVec 64} (h : F x) : TagClosed F x :=
  ⟨x, h, rfl⟩

theorem Untagged.of_lt {x : BitVec 64} (h : x.toNat < 2 ^ 55) : Untagged x := h

/-- An untagged address is low. -/
theorem Untagged.low {x : BitVec 64} (h : Untagged x) : x.getLsbD 55 = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow h

theorem inFoot_of_inFootX {va : BitVec 64} {n : Nat} {x : BitVec 64} (h : InFootX va n x) :
    InFoot va n x := by
  obtain ⟨j, hj, rfl⟩ := h
  exact ⟨j, hj, rfl⟩

/-- A footprint byte's exact VA is in the footprint. -/
theorem inFoot_at {va : BitVec 64} {n j : Nat} (hj : j < n) :
    InFoot va n (va + BitVec.ofNat 64 j) :=
  ⟨j, hj, rfl⟩

theorem inFoot_iff_tagClosed (va : BitVec 64) (n : Nat) (x : BitVec 64) :
    InFoot va n x ↔ TagClosed (InFootX va n) x := by
  constructor
  · rintro ⟨j, hj, h⟩
    exact ⟨_, ⟨j, hj, rfl⟩, h⟩
  · rintro ⟨y, ⟨j, hj, rfl⟩, h⟩
    exact ⟨j, hj, h⟩

/-- Addresses below `2 ^ 56` are their own untagged form. -/
theorem untag_of_lt {x : BitVec 64} (h : x.toNat < 2 ^ 56) : untag x = x := by
  apply BitVec.eq_of_toNat_eq
  unfold untag
  rw [BitVec.toNat_and]
  have : (0x00ffffffffffffff#64).toNat = 2 ^ 56 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt h

theorem tagEq_iff_of_lt {x y : BitVec 64} (hx : x.toNat < 2 ^ 56) (hy : y.toNat < 2 ^ 56) :
    TagEq x y ↔ x = y := by
  unfold TagEq
  rw [untag_of_lt hx, untag_of_lt hy]

/-- On an untagged address and a footprint below `2 ^ 56`, the footprint modulo the tag is the
exact footprint. -/
theorem inFoot_iff_inFootX {va : BitVec 64} {n : Nat} {x : BitVec 64} (hx : x.toNat < 2 ^ 56)
    (hn : va.toNat + n ≤ 2 ^ 56) : InFoot va n x ↔ InFootX va n x := by
  constructor
  · rintro ⟨j, hj, h⟩
    have hv : (va + BitVec.ofNat 64 j).toNat < 2 ^ 56 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have : j % 2 ^ 64 = j := Nat.mod_eq_of_lt (by omega)
      rw [this, Nat.mod_eq_of_lt (by omega)]
      omega
    exact ⟨j, hj, (tagEq_iff_of_lt hx hv).1 h⟩
  · exact inFoot_of_inFootX

theorem writeNoAlias_of_X {s : State} {va : BitVec 64} {n : Nat} (h : WriteNoAliasX s va n) :
    WriteNoAlias s va n :=
  ⟨fun x hx j hj pa h1 h2 => inFoot_of_inFootX (h.1 x hx j hj pa h1 h2), h.2.1, h.2.2⟩

theorem ownWrites_refl (s0 : State) (Own : BitVec 64 → Prop) : OwnWritesView s0 s0 Own :=
  fun _ _ _ => rfl

/-- A step that keeps every low EL0-readable byte (a load's `PlannedReadPost`, ALU, branch) keeps
the view. -/
theorem ownWrites_flag {s0 s t : State} {Own : BitVec 64 → Prop} (h : OwnWritesView s0 s Own)
    (hk : ∀ x : BitVec 64, x.getLsbD 55 = false → el0ReadByte? t x = el0ReadByte? s x) :
    OwnWritesView s0 t Own :=
  fun x hx ho => (hk x hx).trans (h x hx ho)

/-- A planned write whose footprint is inside `Own` keeps the view. -/
theorem ownWrites_store {s0 s t : State} {Own : BitVec 64 → Prop} {va : BitVec 64} {n : Nat}
    {data : BitVec (n * 8)} (h : OwnWritesView s0 s Own) (hW : PlannedWritePost s va n data t)
    (hdis : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s) (hna : WriteNoAlias s va n)
    (hsub : ∀ x, InFoot va n x → Own x) : OwnWritesView s0 t Own :=
  fun x hx ho => ((hW.2 hdis hna).1 x hx (fun hf => ho (hsub x hf))).trans (h x hx ho)

/-- A load after stores reads the stored byte: the value lemma's input for reading back the
card's own writes. -/
theorem store_readback {s t : State} {va : BitVec 64} {n : Nat} {data : BitVec (n * 8)}
    (hW : PlannedWritePost s va n data t) (hdis : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s)
    (hna : WriteNoAlias s va n) {j : Nat} (hj : j < n) :
    el0ReadByte? t (va + BitVec.ofNat 64 j) = some (data.extractLsb' (8 * j) 8) :=
  (hW.2 hdis hna).2 j hj

end CertiFFI.Card.Rules.Release.Export.KitMem
end
