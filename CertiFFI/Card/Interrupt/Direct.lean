/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Site

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms
set_option autoImplicit false

variable {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}


/-- A call-free program. Branches may update different registers. -/
structure Direct (p : Prog) : Prop where
  tail : RegisterTail p
  writes : p.Writes replayWrites
  fits : ∀ {Rel : State → State → Prop}
    {Stop : State → State → State → exception → State → Prop}
    {okCall : {α : Type} → State → Call α → Prop} {I : State → Prop}, Fits Rel Stop @okCall I p

namespace Direct
variable {p q : Prog}

theorem done : Direct .done :=
  ⟨⟨.done,.done,.done⟩,.done,.done⟩

theorem set {g : State → Regs → Regs} {fp : Footprint}
    (ok : ∀ l ∈ fp, l ∈ replayWrites) (h : Direct p) : Direct (.setRegs g fp p) :=
  ⟨h.tail.set,.setRegs ok h.writes,
    .setRegs (J := fun _ => True) (fun _ _ => trivial) h.fits⟩

theorem bump {i : Nat} (h : Direct p) : Direct (.bump i p) :=
  ⟨⟨.bump h.tail.1,.bump h.tail.2.1,.bump h.tail.2.2⟩,.bump h.writes,
    .bump (J := fun _ => True) (fun _ _ _ _ _ => trivial) h.fits⟩

theorem test {c : State → Bool} (l : Direct p) (r : Direct q) : Direct (.test c p q) :=
  ⟨⟨.test l.tail.1 r.tail.1,.test l.tail.2.1 r.tail.2.1,.test l.tail.2.2 r.tail.2.2⟩,
    .test l.writes r.writes,.test l.fits r.fits⟩

theorem ready {r : Regs} {mem : Memory} (h : Direct p) :
    Ready Rel Stop R @okCall mem r p :=
  ⟨h.writes,fun _ _ _ => h.fits,fun _ s t _ _ err => (noThrow h.tail s t err).elim⟩

end Direct

open IsaWitness.Forms.Impl.BtiStep (ExecSpec cases)
open IsaWitness.Forms.Impl.GuardedBtiStep (formCase afterDecode)

theorem Ready.guarded {real : Type} [Sail.SailReal real]
    (kit : Kit Rel Stop R replayWrites @okCall)
    {mem : Memory} {r : Regs} {see : Int} {ks : List Nat} {F : Type}
    {E : ExecSpec F} {x : F} {reject : F → Bool} (bt : r.PSTATE.BTYPE = 0#2)
    (valid : reject x = false) (h : Ready Rel Stop R @okCall mem (Register.SEE.set see r) (E.prog x))
    {c : Case F} (hc : c ∈ IsaWitness.Forms.Impl.GuardedBtiStep.cases E reject see ks) :
    Ready Rel Stop R @okCall mem r (c.prog real x) := by
  refine Ready.single kit bt (see := see) (ks := ks) ?_ h
  simp only [IsaWitness.Forms.Impl.GuardedBtiStep.cases,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨false,by simp only [formCase,valid,Bool.false_eq_true,↓reduceIte]; rfl⟩
  · exact ⟨true,by simp only [formCase,valid,Bool.false_eq_true,↓reduceIte]; rfl⟩

end CertiFFI.Card.Interrupt.Replay
end
