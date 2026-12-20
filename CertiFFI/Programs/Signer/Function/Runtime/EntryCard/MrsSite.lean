/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.TpidrSite
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Dispatch

/-! The two thread-pointer reads of the allocator paths. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Regime
open IsaWitness.Forms.System.Missing11
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {real : Type} [Sail.SailReal real]
  {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}

theorem mrsSite (kit : Kit Rel Stop R replayWrites @okCall) (sub : decoderReads ⊆ R)
    {w : BitVec 32} (word : MrsWord w) {m a : State}
    (bt : m.regs.PSTATE.BTYPE = 0#2)
    (pr : TpidrProfile m.regs) (pa : TpidrProfile a.regs)
    (sites : SimdAccess.el2Sites m.regs = SimdAccess.el2Sites a.regs)
    (tls : Register.TPIDR_EL0.get m.regs = Register.TPIDR_EL0.get a.regs) :
    SysSiteAt real Rel Stop R @okCall m a w := by
  have st : Static (tpidrLimits decoderReads) Mrs.data := Limits.ofTest (by decide +kernel)
  cases word with
  | alloc =>
    have e : Mrs.encode (tpidrFields ((Alloc.warmWord 3).extractLsb' 0 5)) = Alloc.warmWord 3 := by
      decide +kernel
    rw [← e]
    exact tpidrSite kit sub st _ (by decide +kernel) bt pr pa sites tls
  | free =>
    have e : Mrs.encode (tpidrFields ((FreeObj.words 19).extractLsb' 0 5)) = FreeObj.words 19 := by
      decide +kernel
    rw [← e]
    exact tpidrSite kit sub st _ (by decide +kernel) bt pr pa sites tls

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
