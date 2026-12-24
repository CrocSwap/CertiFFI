/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.RegisterSites
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Defs

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false
set_option maxRecDepth 40000


set_option maxHeartbeats 4000000
variable {real : Type} [Sail.SailReal real] {m a : State}
  {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}


open CertiFFI.Programs.Signer.Function.Card.LessThanBit
variable (kit : Kit Rel Stop R replayWrites @okCall) (sub : openReads decoderReads ⊆ R)
    (ref : CertiFFI.Card.Walk.Unfaulted m.regs) (act : CertiFFI.Card.Walk.Unfaulted a.regs)
include kit sub ref act

theorem comparatorRegisters {i : Nat}
    (row : i ∈ [2,3,4,5,6,7,8,9,10,11,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33]) :
    SiteAt real Rel Stop R @okCall m a (words i) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at row
  rcases row with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    register_site kit, sub, ref, act

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
