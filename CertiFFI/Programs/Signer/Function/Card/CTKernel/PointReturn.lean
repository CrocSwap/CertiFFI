/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.RecordedReturnN
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.StoppedField
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.CmovBudget

/-! Read arbitrary point coordinates and recover move permissions from caller windows. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Function.CTKernel
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
set_option autoImplicit false

variable {E : Env} {P : VA → Prop} {s : State} {p q : VA} {n : Nat}

theorem Mapped.gejValue (h : Mapped P s) (span : SpanAt P p 96 8) :
    ∃ a, EC.GejMemAt s p a := by
  obtain ⟨x,hx⟩ := h.value (p := p) (span.subspan 0 (by decide) (by simp) (by decide) (by decide))
  obtain ⟨y,hy⟩ := h.value (span.subspan 32 (by decide) rfl (by decide) (by decide))
  obtain ⟨z,hz⟩ := h.value (span.subspan 64 (by decide) rfl (by decide) (by decide))
  exact ⟨⟨x,y,z⟩,hx,hy,hz⟩

theorem Mapped.moveBuffers (h : Mapped P s) (dst : SpanAt P p n 8) (src : SpanAt P q n 8)
    (sep : p = q ∨ Apart p n q n)
    (write : ∀ off m, off + m ≤ n → WriteNormalOK E s (p + BitVec.ofNat 64 off) m) :
    EC.MoveBuffers E s p q n := by
  refine ⟨dst.low,src.low,sep.elim Or.inr (fun a => Or.inl (a.disjoint dst src)),?_,?_⟩
  · intro i fit al
    have sub : SpanAt P (p + BitVec.ofNat 64 i) 32 8 :=
      dst.subspan i fit rfl (by decide) (by omega)
    refine ⟨h.read sub,fieldWrite8 sub ?_⟩
    intro off m hm
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact write (i + off) m (by omega)
  · intro i fit al
    exact h.read (src.subspan i fit rfl (by decide) (by omega))

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
