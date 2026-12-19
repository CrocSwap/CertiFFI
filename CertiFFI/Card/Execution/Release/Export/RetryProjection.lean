/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.RetryTail

/-! # User L2 (A40) Undefined no-target retry preserves the state up to the handler. -/

open IsaWitness.Release.Export.FormInventory
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
namespace CertiFFI.Card.Execution.Release.Export.Retry
set_option autoImplicit false

variable [hU : IsaWitness.ModelIface.Step.S3Undef.Facts]
  [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]

private theorem retryEod {u : State} (ready : CycleExecReady u) (frame : ExecFrame u.regs)
    (it : Register.ShouldAdvanceIT.get u.regs = false) :
    __ArmCertEndOfDecode () u = .ok () u ∨
    ∃ b, __ArmCertEndOfDecode () u = .error (.User (.Error_ExceptionTaken ())) b := by
  have usr := ready.1.user
  cases hb : featureAt u.regs .FEAT_BTI
  · exact .inl (hEod.eod_off u hb)
  rw [hEod.eod_on_btc u hb usr.aarch64 usr.aa64el0,
    hEod.btc_run u hb usr.aarch64 usr.aa64el0]
  split
  · rw [hEod.bteAt_run]
    obtain ⟨_, _, _, b, _, _, _, _, _, _, run, _⟩ :=
      hU.bti_take u ready frame.1.1 frame.1.2.1 frame.2 it
    exact .inr ⟨b, run⟩
  · exact .inl rfl

public theorem retryTailProjection {real : Type} [SailReal real] {w : BitVec 32}
    {x r b : State} (hr : ExecInvW [.bInt .SEE] x r) (tail : RetryTailV2 real w r)
    (failed : (__DecodeA64 (real := real) r.regs._PC.toNat w : SailM Unit) r =
      .error (.User (.Error_Undefined ())) b) :
    b = r ∧ projRegs b = projRegs r ∧ b.regs._PC = r.regs._PC := by
  have hw := hr.1.1
  rcases tail with un | ⟨_, hint⟩
  · rw [un] at failed
    rcases retryEod hw.1 hw.2.1 hw.2.2.2.1 with ok | ⟨u, bad⟩
    · simp only [bind, EStateM.bind, ok] at failed
      change EStateM.Result.error (Sail.Error.User (exception.Error_Undefined ())) r = _
        at failed
      cases failed
      exact ⟨rfl, rfl, rfl⟩
    · simp only [bind, EStateM.bind, bad] at failed
      cases failed
  · rw [hint] at failed
    let v := BtiStep.bumpsState [4018] {r with regs := Register.SEE.set 104 r.regs}
    have hi : CycleExecReady v :=
      hU.see_same_ready (s := {r with regs := Register.SEE.set 104 r.regs})
        rfl rfl rfl rfl (hU.see_ready 104 hw.1)
    rcases retryEod hi hw.2.1 hw.2.2.2.1 with ok | ⟨u, bad⟩
    · dsimp only [v] at ok
      simp only [EStateM.bind, ok] at failed
      change EStateM.Result.error (Sail.Error.User (exception.Error_ExceptionTaken ())) v = _
        at failed
      cases failed
    · dsimp only [v] at bad
      simp only [EStateM.bind, bad] at failed
      cases failed

end CertiFFI.Card.Execution.Release.Export.Retry
