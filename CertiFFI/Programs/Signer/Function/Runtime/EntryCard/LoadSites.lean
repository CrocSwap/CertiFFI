/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.AccessSite
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.DecodeLimits
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Mem3

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl.Forms.LoadStore
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {real : Type} [Sail.SailReal real] {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → State → Call α → Prop} {r : State}

open CertiFFI.Card.Rules.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Forms.Impl.LdstKit (spBad dbytes)
variable {allow : ∀ {α : Type}, (AccessDescriptor → Mem.Call α) → Prop}

theorem ldrSite {a₀ : State} (kit : Kit Rel Stop R replayWrites @okCall)
    (sub : loadLimits.reads ⊆ R) (bt : r.regs.PSTATE.BTYPE = 0#2)
    (x : LdrImmU.Fields)
    (calls : GprCalls Rel Stop r.mem a₀.mem (Register.SEE.set LdrImmU.form.seeIndex r.regs)
      (Register.SEE.set LdrImmU.form.seeIndex a₀.regs)
      .MemOp_LOAD @allow)
    (late : LateCalls (fun s => s = Register.SEE.set LdrImmU.form.seeIndex r.regs)
      r.mem .MemOp_LOAD @allow)
    (sp : x.Rn.toNat = 31 → spBad (Register.SEE.set LdrImmU.form.seeIndex r.regs) = false)
    (mem : allow (fun a => Mem.Call.read (baseVal x.Rn r.regs + LdrImmU.offset x)
      (dbytes (LdrImmU.dsz x)) a)) :
    SiteAt real Rel Stop R @okCall r a₀ (LdrImmU.encode x) := by
  refine accessSite LdrImmU.data x loadLimits rfl (Limits.ofTest (by decide +kernel))
    sub (by decide +kernel) (by decide +kernel) kit bt (by decide +kernel)
    (E := LdrImmU.execSpec) rfl calls late ?_
  apply AccessProgram.load
  · rintro h _ rfl
    exact sp h
  · rintro _ rfl
    exact mem

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
