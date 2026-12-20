/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.ReplayAt

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms
set_option autoImplicit false

variable {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}



variable {r ar : Regs} {mem am : Memory}
open IsaWitness.Forms.Impl.Forms.Conditional

theorem ReadyAt.test {c : State → Bool} {p q : Prog}
    (kit : Kit Rel Stop R replayWrites @okCall)
    (l : ReadyAt Rel Stop R am ar mem r p)
    (h : ReadyAt Rel Stop R am ar mem r q) :
    ReadyAt Rel Stop R am ar mem r (.test c p q) := by
  constructor
  · intro rd fr safe s a t g inp rel run
    cases rd with | test hc rd1 rd2 =>
    cases fr with | test fr1 fr2 =>
    have eq := hc s a (kit.agree s a rel)
    unfold Ends
    rw [IsaWitness.Std.Prog.run_test,← eq]
    rw [IsaWitness.Std.Prog.run_test] at run
    split at run
    · rename_i pos
      rw [ite_eq_left pos]
      exact l.fits rd1 fr1 safe.1 s a t g inp rel run
    · rename_i neg
      rw [ite_eq_right neg]
      exact h.fits rd2 fr2 safe.2 s a t g inp rel run
  · intro safe s t g m run
    rw [IsaWitness.Std.Prog.run_test] at run
    split at run
    · exact l.late safe.1 s t g m run
    · exact h.late safe.2 s t g m run

/-- The conditional instruction only samples when an SPE sample is in flight.
The guard is seen on both runs and is false after the GPR update. -/
theorem ReadyAt.idleSample {g : Regs → Regs} {fp : Footprint} {taken : Bool}
    (kit : Kit Rel Stop R replayWrites @okCall)
    (wr : ∀ l ∈ fp, l ∈ replayWrites)
    (idle : Register.SPESampleInFlight.get (g r) = false) :
    ReadyAt Rel Stop R am ar mem r (.setRegs (fun _ => g) fp (sampleProg taken)) := by
  constructor
  · intro rd fr _ s a t regs _ rel run
    cases rd with | setRegs hg rest =>
    cases rest with | test same _ _ =>
    cases fr with | setRegs frame _ =>
    have ag := kit.agree s a rel
    have rel1 := kit.setRegs (fun _ => g) _ s a frame wr (hg s a s.regs a.regs ag ag) rel
    have zero : Register.SPESampleInFlight.get (g s.regs) = false := by rwa [regs]
    have zeroA : Register.SPESampleInFlight.get (g a.regs) = false :=
      (same _ _ (kit.agree _ _ rel1)).symm.trans zero
    simp only [IsaWitness.Std.Prog.run_setRegs,sampleProg,IsaWitness.Std.Prog.run_test,
      zero,Bool.false_eq_true,↓reduceIte,IsaWitness.Std.Prog.run_done] at run
    cases run
    exact .inl ⟨_,by simp only [IsaWitness.Std.Prog.run_setRegs,sampleProg,
      IsaWitness.Std.Prog.run_test,zeroA,Bool.false_eq_true,↓reduceIte,IsaWitness.Std.Prog.run_done],
      rel1⟩
  · intro _ s t regs _ run
    have zero : Register.SPESampleInFlight.get (g s.regs) = false := by rwa [regs]
    simp only [IsaWitness.Std.Prog.run_setRegs,sampleProg,IsaWitness.Std.Prog.run_test,
      zero,Bool.false_eq_true,↓reduceIte,IsaWitness.Std.Prog.run_done] at run
    cases run

end CertiFFI.Card.Interrupt.Replay
end
