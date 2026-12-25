/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.TpidrSite
public import CertiFFI.Card.Interrupt.Entry.Dispatch

/-! Retired v2 allocator TPIDR reads (`MrsWord` is empty after D2975). -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Regime
open IsaWitness.Forms.System.Missing11
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
set_option autoImplicit false

variable {real : Type} [Sail.SailReal real]
  {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}

theorem mrsSite (_kit : Kit Rel Stop R replayWrites @okCall) (_sub : openReads decoderReads ⊆ R)
    {w : BitVec 32} (word : MrsWord w) {m a : State}
    (_ref : CertiFFI.Card.Walk.Unfaulted m.regs) (_act : CertiFFI.Card.Walk.Unfaulted a.regs)
    (_pr : TpidrProfile m.regs) (_pa : TpidrProfile a.regs)
    (_sites : SimdAccess.el2Sites m.regs = SimdAccess.el2Sites a.regs)
    (_tls : Register.TPIDR_EL0.get m.regs = Register.TPIDR_EL0.get a.regs) :
    SysSiteAt real Rel Stop R @okCall m a w :=
  nomatch word

end CertiFFI.Card.Interrupt.Entry
end
