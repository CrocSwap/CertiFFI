/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.InterruptedTwinExists

/-! The claim for a real start in which declared pages may be absent. The certificate must hold at every state with
the registers and the declared contents of the real start, all pages present. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Entry.CallSafety.RetryPlan
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Entry.Interrupted.TwinPlan
open CertiFFI.Card.Entry.Interrupted.TwinKeys
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy IsaWitness.Std IsaWitness.Std.Translate
set_option autoImplicit false
variable {E : Env} {s : State} {scope declared : BitVec 64 → Prop} {pc : BitVec 64} {wd : BitVec 32} {c : Cfg}
  {ps : List Nat} {kind : Nat} {w x gp : Nat → Bool} {launch : Launch} {kernel : LinuxK}

/-- The conditions on the real start. They speak about its registers, its settings and the contents of the declared
memory. None of them asks for a declared page to be present. -/
structure RealStart (E : Env) (declared : BitVec 64 → Prop) (kernel : LinuxK) (pc : BitVec 64) (wd : BitVec 32) (c : Cfg)
    (ps : List Nat) (kind : Nat) (w x gp : Nat → Bool) (s : State) : Prop where
  entry : Interrupted.Entry declared kernel s
  poised : Interrupted.Poised s
  here : s.regs._PC = pc
  first : E.code pc wd
  geometry : Geometry c
  settings : Open c kind
  eight : kind < 8
  table : StartTable c
  small : ∀ n ∈ ps, n < 2 ^ (c.iaBits - granuleBits c.tgx)
  room : 2 ^ 32 + (8 * ps.length + 1) * 2 ^ granuleBits c.tgx ≤ 2 ^ min 48 c.oaBits
  real : ∀ A, Real (TagClosed declared) kernel s (places c ps A kind w x gp)
  code : ∀ p w', E.code p w' → Interrupted.WordThere (TagClosed declared) kernel s
    (fun v => (if c.wxn && w (pageNo c v) && x (pageNo c v) then false else x (pageNo c v)) && !v.getLsbD 55) p w'

theorem RealStart.twin (h : RealStart E declared kernel pc wd c ps kind w x gp s) :
    ∃ t, At E pc t ∧ Interrupted.Twin launch declared kernel t s ∧
      Interrupted.Present (TagClosed declared) kernel s t (writable c w) (executable c w x) :=
  twin_exists h.entry h.poised h.here h.first h.geometry h.settings h.eight h.table h.small h.room h.real h.code

/-- A certificate for each twin with the chosen pages present covers the real start, even with pages absent. -/
theorem RealStart.covered {fs : List Code} {steps : Nat} {fits : Nat → Prop} {Done : State → State → Prop}
    (h : RealStart E declared kernel pc wd c ps kind w x gp s)
    (cert : ∀ t, At E pc t → Interrupted.Twin launch declared kernel t s →
      Interrupted.Present (TagClosed declared) kernel s t (writable c w) (executable c w x) →
      Returns (planOf fs) (Interrupted.cleared E) t scope steps (Done t))
    (le : fits steps) (ok : retryable fs = true) (good : E.Safe) (low : E.ret.toNat < 2^55)
    (link : s.regs.gpr[30] = E.ret) (code : Interrupted.CodeIn E declared) (data : Interrupted.DataIn scope declared) :
    ∃ t, Interrupted.Twin launch declared kernel t s ∧
      Interrupted.CoveredFrom launch declared kernel E t s fits (Done t) := by
  obtain ⟨t, start, same, present⟩ := h.twin (launch := launch)
  have lr : t.regs.gpr[30] = E.ret := by
    have e : (userRegs t).gpr 30 = (userRegs s).gpr 30 := by rw [same.regs]
    exact e.trans link
  exact ⟨t, same, (cert t start same present).interruptibleFrom le ok good start low lr launch declared kernel s code data
    h.entry.core same⟩

end CertiFFI.Card.Entry.CallSafety.Claim
end
