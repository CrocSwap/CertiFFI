/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.ReplayAt

open IsaWitness.Release.Export.Interrupt.Replay (bindEq skipMem)
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms
set_option autoImplicit false

variable {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}



variable {r ar : Regs} {mem am : Memory}

namespace ReadyAt

variable {p q : Prog} (kit : Kit Rel Stop R replayWrites @okCall)
include kit

theorem set {g : Regs → Regs} {fp : Footprint}
    (wr : ∀ l ∈ fp, l ∈ replayWrites)
    (rest : ReadyAt Rel Stop R am (g ar) mem (g r) p) :
    ReadyAt Rel Stop R am ar mem r (.setRegs (fun _ => g) fp p) := by
  constructor
  · intro rd fr safe s a t regs inp rel h
    cases rd with | setRegs hg rd =>
    cases fr with | setRegs frame fr =>
    have ag := kit.agree s a rel
    have rel1 := kit.setRegs (fun _ => g) _ s a frame wr (hg s a s.regs a.regs ag ag) rel
    exact rest.fits rd fr safe {s with regs := g s.regs} {a with regs := g a.regs} t
      (congrArg g regs) ⟨inp.left,inp.right,congrArg g inp.regs⟩ rel1 h
  · intro safe s t regs m err
    exact rest.late safe {s with regs := g s.regs} t (congrArg g regs) m err

theorem peek {α : Type} {f : Regs → α} {k : α → Prog}
    (rest : ∀ v, ReadyAt Rel Stop R am ar mem r (k v)) :
    ReadyAt Rel Stop R am ar mem r (.peek f k) := by
  constructor
  · intro rd fr safe s a t regs inp rel h
    cases rd with | peek hf rd =>
    cases fr with | peek fr =>
    unfold Ends
    rw [IsaWitness.Std.Prog.run_peek,← hf _ _ (kit.agree s a rel)]
    exact (rest _).fits (rd _) (fr _) (safe _) s a t regs inp rel h
  · intro safe s t regs m err
    exact (rest (f s.regs)).late (safe _) s t regs m err

theorem skip {ks : Regs → List Nat} (rest : ReadyAt Rel Stop R am ar mem r p) :
    ReadyAt Rel Stop R am ar mem r (.skip ks p) := by
  constructor
  · intro rd fr safe s a t regs inp rel h
    cases rd with | skip hks rd =>
    cases fr with | skip fr =>
    obtain ⟨u,b,eq,h⟩ := bindOk (x := skipSites (ks s.regs)) (f := fun _ => p.run) h
    obtain ⟨a1,eqa,rel1⟩ := skips kit _ s a b rel eq
    have step : (Prog.skip ks p).run a = p.run a1 := by
      change (skipSites (ks a.regs) >>= fun _ => p.run) a = _
      rw [← hks _ _ (kit.agree s a rel)]
      exact bindEq eqa
    unfold Ends
    rw [step,← skipMemory _ eqa]
    exact rest.fits rd fr safe b a1 t ((skipRegs _ eq).trans regs) (inp.skip eq eqa) rel1 h
  · intro safe s t regs m err
    rw [IsaWitness.Std.Prog.run_skip] at err
    have same : ∀ (l : List Nat) (u : State), (skipState l u).regs = u.regs := by
      intro l
      induction l with
      | nil => intro u; rfl
      | cons i l ih => intro u; exact ih (bumpState i u)
    exact rest.late safe _ t ((same _ _).trans regs) ((skipMem _ _).trans m) err

theorem off {c : Regs → Bool} (disabled : c r = false)
    (rest : ReadyAt Rel Stop R am ar mem r q) :
    ReadyAt Rel Stop R am ar mem r (.test (fun s => c s.regs) p q) := by
  constructor
  · intro rd fr safe s a t regs inp rel h
    cases rd with | test hc _ rd =>
    cases fr with | test _ fr =>
    have zero : c s.regs = false := by rwa [regs]
    have zeroA := (hc _ _ (kit.agree s a rel)).symm.trans zero
    unfold Ends
    simp only [IsaWitness.Std.Prog.run_test,zeroA,Bool.false_eq_true,↓reduceIte]
    simp only [IsaWitness.Std.Prog.run_test,zero,Bool.false_eq_true,↓reduceIte] at h
    exact rest.fits rd fr safe.2 s a t regs inp rel h
  · intro safe s t regs m err
    simp only [IsaWitness.Std.Prog.run_test,regs,disabled,Bool.false_eq_true,↓reduceIte] at err
    exact rest.late safe.2 s t regs m err

end ReadyAt
end CertiFFI.Card.Interrupt.Replay
end
