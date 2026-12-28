/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitMem
/-!
# IsaWitness.Release.Export.D2049.KitMemTbiW

D2049 joint witnesses for the D2473 tag-aware `KitMem` lemmas: each theorem's hypotheses hold
together at a concrete point (address 0 or a small untagged address, a one-byte footprint, the
default state with an empty write).
-/
open IsaWitness.Release.Export.KitMem (InFootX WriteNoAliasX)
open IsaWitness.Release.Export.KitMem (TagEq Untagged)
@[expose] public section
namespace CertiFFI.Card.Rules.Release.Export.D2049.KitMemTbiW
open CertiFFI.Card.Rules.Release.Export.KitMem
set_option autoImplicit false

theorem w_tagInterior_le : ∃ (F : BitVec 64 → Prop) (x : BitVec 64), TagInterior F x :=
  ⟨TagEq 0x1000#64, 0x1000#64, fun _ h => h⟩

theorem w_le_tagClosed : ∃ (F : BitVec 64 → Prop) (x : BitVec 64), F x :=
  ⟨fun y => y = 0x1000#64, 0x1000#64, rfl⟩

theorem w_untagged_of_lt : ∃ x : BitVec 64, x.toNat < 2 ^ 55 :=
  ⟨0x1000#64, by decide⟩

theorem w_untagged_low : ∃ x : BitVec 64, Untagged x :=
  ⟨0x1000#64, show (0x1000#64).toNat < 2 ^ 55 by decide⟩

theorem w_inFoot_of_inFootX : ∃ (va : BitVec 64) (n : Nat) (x : BitVec 64), InFootX va n x :=
  ⟨0x1000#64, 1, 0x1000#64, 0, by decide, by decide⟩

theorem w_inFoot_at : ∃ (_ : BitVec 64) (n j : Nat), j < n :=
  ⟨0x1000#64, 1, 0, by decide⟩

theorem w_untag_of_lt : ∃ x : BitVec 64, x.toNat < 2 ^ 56 :=
  ⟨0x1000#64, by decide⟩

theorem w_tagEq_iff_of_lt : ∃ x y : BitVec 64, x.toNat < 2 ^ 56 ∧ y.toNat < 2 ^ 56 :=
  ⟨0x1000#64, 0x2000#64, by decide, by decide⟩

theorem w_inFoot_iff_inFootX : ∃ (va : BitVec 64) (n : Nat) (x : BitVec 64),
    x.toNat < 2 ^ 56 ∧ va.toNat + n ≤ 2 ^ 56 :=
  ⟨0x1000#64, 1, 0x1000#64, by decide, by decide⟩

theorem w_writeNoAlias_of_X :
    ∃ (s : IsaWitness.Std.State) (va : BitVec 64) (n : Nat), WriteNoAliasX s va n :=
  ⟨default, 0x1000#64, 0, fun _ _ _ hj => absurd hj (Nat.not_lt_zero _),
    fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩

end CertiFFI.Card.Rules.Release.Export.D2049.KitMemTbiW
