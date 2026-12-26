/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.InterruptedTwinGrants

/-! From a claim about interrupted calls to a real start in which declared pages may be absent. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Entry.CallSafety.RetryPlan
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Linux OSWitness.Deploy IsaWitness.Std
set_option autoImplicit false
variable {E : Env} {s : State} {declared : BitVec 64 → Prop} {c : Translate.Cfg} {ps : List Nat} {launch : Launch}
  {kernel : LinuxK} {fits : State → Nat → Prop} {Done : State → State → Prop} {scope : State → BitVec 64 → Prop}

/-- `claim` is the claim about interrupted calls at each state `t` with the registers of the real start and its declared
contents, all of them present. The real start itself may lack declared pages. -/
theorem AbsentStart.interrupted (h : AbsentStart E declared kernel c ps s) (good : E.Safe)
    (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret)
    (code : Interrupted.CodeIn E declared) (data : ∀ t, t.regs = s.regs → Interrupted.DataIn (scope t) declared)
    (claim : ∀ t, At E s.regs._PC t → Interrupted.Twin launch declared kernel t s → Ready declared kernel s t →
      InterruptibleFrom E t (scope t) (fits t) (Done t)) :
    ∃ t, Ready declared kernel s t ∧ Interrupted.Twin launch declared kernel t s ∧
      Interrupted.CoveredFrom launch declared kernel E t s (fits t) (Done t) := by
  obtain ⟨t, start, same, ready⟩ := h.twin (launch := launch) good code
  exact ⟨t, ready, same, claim t start same ready low (by rw [ready.regs]; exact link) launch declared kernel s
    code (data t ready.regs) h.entry.core same⟩

end CertiFFI.Card.Entry.CallSafety.Claim
end
