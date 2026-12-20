/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Step
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupt

/-! Convert one architecture step into the supplier consumed by path
simulation. The handoff state is the exception endpoint, before any
kernel action. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std (State)
open CertiFFI.Card.Interrupt (Start Commit Outcome Form)
set_option autoImplicit false

variable {P : VA → Prop} {Config : LinuxK → State → Prop}
  {k l : LinuxK} {p : RunStep} {s t : State}

theorem Near.start (h : Near P k p.pre [p] l s) : Start P k p l s := by
  refine ⟨h.regs,fun v hv => ?_⟩
  rcases h.bytes v hv with eq | ⟨q,rest,eq,b⟩
  · exact .inl eq
  · cases eq
    exact .inr b

theorem nearOfStart (h : Start P k p l s) : Near P k p.pre [p] l s := by
  refine ⟨h.regs,fun v hv => ?_⟩
  exact (h.bytes v hv).imp_right fun eq => ⟨p,[],rfl,eq⟩

theorem sameOfCommit (h : Commit P k p l s t) : Same P k p.post l t :=
  ⟨h.regs,h.bytes⟩

theorem supplyOfForm (f : Form P Config k p) : Supply P Config k p where
  cycle := by
    intro ref l st cfg clean near cyc el out
    have start := near.start
    have step := (f ref l st.pre cfg clean start el).2 st.post cyc
    unfold Outcome at step
    rw [ite_eq_left out] at step
    refine ⟨sameOfCommit step.1,?_,step.2⟩
    intro v change
    exact start.changed step.1.impact ⟨change.1,by rw [ite_eq_left out]; exact change.2⟩
  entry := by
    intro ref l st t cfg clean near entry
    have start := near.start
    have step := (f ref l st.pre cfg clean start entry.2.1).2 t entry.1
    unfold Outcome at step
    rw [ite_eq_right entry.2.2] at step
    have impact := step.elim (fun c => c.impact) (fun b => b.impact)
    refine ⟨step.imp sameOfCommit (fun b => nearOfStart (b.start start)),?_⟩
    intro v change
    exact start.changed impact ⟨change.1,by rw [ite_eq_right entry.2.2]; exact change.2⟩
  fetch := by
    intro ref l st cfg clean near el
    exact (f ref l st.pre cfg clean near.start el).1

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
