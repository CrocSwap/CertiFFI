/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Replay
public import IsaWitness.Base.Interface.FormValid

/-! The decoder runs the same case program on the reference and on the
actual state. The reference decode completed. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false

variable {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R W : List Loc} {okCall : {α : Type} → State → Call α → Prop}

/-- The actual decode completes in a related state, or takes an exception
at a call made from related states. -/
def Decoded (real : Type) [SailReal real] (Rel : State → State → Prop)
    (Stop : State → State → State → exception → State → Prop)
    (w : BitVec 32) (r' a : State) : Prop :=
  (∃ a', (__DecodeA64 (real := real) a.regs._PC.toNat w : SailM Unit) a = .ok () a' ∧
      Rel r' a') ∨
    ∃ rm am e a', Rel rm am ∧ am.mem = a.mem ∧
      (__DecodeA64 (real := real) a.regs._PC.toNat w : SailM Unit) a = .error (.User e) a' ∧
      Stop rm r' am e a'

theorem decode {real : Type} [SailReal real] (kit : Kit Rel Stop R W okCall) {f : Form} (d : FormData f)
    (lawless : d.lawful = false) (step : d.Step) {c : Case d.Fields} (hc : c ∈ d.cases)
    (x : d.Fields) {I : State → Prop}
    (fits : Fits Rel Stop okCall I (c.prog real x)) (reads : HostReads R (c.prog real x))
    (frames : (c.prog real x).FramesOK) (writes : (c.prog real x).Writes W)
    {r a r' : State} (inv : I r) (rel : Rel r a)
    (readyR : UserReady f r) (ctxR : c.ctx.Holds r.regs)
    (readyA : UserReady f a) (ctxA : c.ctx.Holds a.regs)
    (ref : (__DecodeA64 (real := real) r.regs._PC.toNat (d.encode x) : SailM Unit) r =
      .ok () r') : Decoded real Rel Stop (d.encode x) r' a := by
  simp only [FormData.Step, lawless, Bool.false_eq_true, ↓reduceIte] at step
  rw [step c hc real x _ r readyR ctxR] at ref
  unfold Decoded
  rw [step c hc real x _ a readyA ctxA]
  exact run kit fits reads frames writes r a r' inv rel ref

end CertiFFI.Card.Interrupt.Replay
end
