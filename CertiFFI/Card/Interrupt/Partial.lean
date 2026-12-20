/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Half

/-! When a crossing store faults on the second half, the first half
must agree with the reference *after* the second store. A high lane
cannot overwrite a low lane through an alternate translation. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Std.Leak (el0WritePA?)
set_option autoImplicit false

variable {P : VA → Prop} {k : LinuxK} {s t : State} {v : VA}
  {m m' n n' last : Memory} {x y z : Nat → BitVec 8}

theorem SpanAt.small {size al i : Nat} (h : SpanAt P v size al) (hi : i < size) :
    (v + BitVec.ofNat 64 i).toNat < 2^55 := by
  have := h.low
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Written.afterHigh (access : Access P k s) (sp : SpanAt P v 16 8)
    (low : Written s m m' v 8 x) (high : Written s m' last (upper8 v) 8 y)
    {i : Nat} (hi : i < 8) :
    ∃ q, el0WritePA? s (v + BitVec.ofNat 64 i) = some q ∧ last.get? q = some (x i) := by
  obtain ⟨q,wr,b⟩ := low.inside i hi
  refine ⟨q,wr,?_⟩
  by_cases e : m'.get? q = last.get? q
  · exact e.symm.trans b
  obtain ⟨j,hj,wr'⟩ := high.changed q ⟨_,sp.lowByte (i := i) (by omega),.inr (.inl wr)⟩ e
  have bad := access.uniqueWrite (sp.first.covers i hi) (sp.first.small hi)
    (sp.second.small hj) wr wr'
  rw [upper8_eq,BitVec.add_assoc,← BitVec.ofNat_add] at bad
  have bound := sp.low
  have nat := congrArg BitVec.toNat bad
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at nat
  omega

theorem Written.partialStore (access : Access P k s) (sp : SpanAt P v 16 8)
    (low : Written s m m' v 8 x) (high : Written s m' last (upper8 v) 8 y)
    (actual : Written t n n' v 8 z) (eq : ∀ i < 8, z i = x i) :
    Mirrors P t s n n' last := by
  intro q byte diff
  obtain ⟨i,hi,wr⟩ := actual.changed q byte diff
  obtain ⟨p,w,b⟩ := actual.inside i hi
  obtain rfl := Option.some.inj (wr.symm.trans w)
  obtain ⟨u,wu,bu⟩ := low.afterHigh access sp high hi
  exact ⟨_,sp.first.covers i hi,sp.first.small hi,wr,u,x i,wu,
    b.trans (congrArg some (eq i hi)),bu⟩

end CertiFFI.Card.Interrupt
end
