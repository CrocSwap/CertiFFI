/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.AccessSpan

/-! Recover a recorded store's scope from its functional write permission
and the data mapping on the same original state. -/
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public section
namespace CertiFFI.Card.Entry
open CertiFFI.Card.Interrupt CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export.KitMem
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false

structure StoreCoverage (E : Env) (P : VA → Prop) (s : State) : Prop where
  inside : ∀ q, E.writes q → P q
  low : ∀ q, P q → Untagged q
  normal : ∀ q, P q → IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) q

namespace StoreCoverage
variable {E : Env} {P : VA → Prop} {s : State} {p : VA} {n d : Nat}

/-- Eliminate a possible tagged alias using both low address bounds. -/
theorem byte (c : StoreCoverage E P s) (h : WriteOK E s p n) (i : Nat) (hi : i < n) :
    P (p + BitVec.ofNat 64 i) := by
  obtain ⟨q,w,alias⟩ := h.inW _ ⟨i,hi,rfl⟩
  have covered := c.inside q w
  have small := c.low q covered
  have bound := h.access.low
  have low : (p + BitVec.ofNat 64 i).toNat < 2^55 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  unfold Untagged at small
  have eq := (tagEq_iff_of_lt (x := p + BitVec.ofNat 64 i) (y := q)
    (by omega) (by omega)).mp alias
  rwa [eq]

theorem span (c : StoreCoverage E P s) (h : WriteOK E s p n) (al : p.toNat % d = 0) :
    SpanAt P p n d :=
  ⟨h.access.low, al, c.byte h⟩

theorem write (c : StoreCoverage E P s) (h : WriteOK E s p n) :
    WriteNormalOK E s p n :=
  ⟨h, fun i hi => c.normal _ (c.byte h i hi)⟩

end StoreCoverage
end CertiFFI.Card.Entry
end
