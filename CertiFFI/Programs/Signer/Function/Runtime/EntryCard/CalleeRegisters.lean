/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.RegisterSites

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false
set_option maxRecDepth 40000


open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
set_option maxHeartbeats 4000000
variable {real : Type} [Sail.SailReal real] {m : State}
  {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}


open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
variable (kit : Kit Rel Stop R replayWrites @okCall) (sub : decoderReads ⊆ R)
    (bt : m.regs.PSTATE.BTYPE = 0#2)
include kit sub bt

theorem allocRegisters {i : Nat}
    (row : i ∈ [2,4,5,6,7,8,9,11,12,21]) :
    Site real Rel Stop R @okCall m (Alloc.warmWord i) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at row
  rcases row with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    register_site kit, sub, bt

theorem freeRegisters {i : Nat}
    (row : i ∈ [1,2,4,6,9,10,11,13,14,20,26]) :
    Site real Rel Stop R @okCall m (FreeObj.words i) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at row
  rcases row with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    register_site kit, sub, bt

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
