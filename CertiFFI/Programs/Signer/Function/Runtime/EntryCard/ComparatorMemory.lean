/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.ComparatorSites
public import CertiFFI.Card.Interrupt.Entry.MemorySites

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 40000


open CertiFFI.Programs.Signer.Function.Card.LessThanBit
set_option maxHeartbeats 4000000
variable {real : Type} [Sail.SailReal real] {P : VA → Prop} {p : RunStep} {m a₀ : State}
  {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}

variable (h : SiteInputs P p m a₀ Rel Stop R @okCall)
include h

theorem comparatorMemory {i : Nat} (load : i ∈ [0,1,12,15])
    (span : PairAt P i p.pre) (clean : Unchanged p) :
    SiteAt real Rel Stop R @okCall m a₀ (words i) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at load
  rcases load with rfl|rfl|rfl|rfl
  · change SpanAt P (p.pre.regs.gpr[1] + 8) 16 8 at span
    memory_site h, span, clean.span span
    change m.regs.gpr[1] + 8 = _
    rw [h.gpr]
  · change SpanAt P (p.pre.regs.gpr[0] + 8) 16 8 at span
    memory_site h, span, clean.span span
    change m.regs.gpr[0] + 8 = _
    rw [h.gpr]
  · change SpanAt P (p.pre.regs.gpr[0] + 24) 16 8 at span
    memory_site h, span, clean.span span
    change m.regs.gpr[0] + 24 = _
    rw [h.gpr]
  · change SpanAt P (p.pre.regs.gpr[1] + 24) 16 8 at span
    memory_site h, span, clean.span span
    change m.regs.gpr[1] + 24 = _
    rw [h.gpr]

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
