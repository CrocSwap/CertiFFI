/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.Retired
public import CertiFFI.Card.Interrupt.Entry.MemorySites
public import CertiFFI.Card.Interrupt.Entry.Dispatch

public section
namespace CertiFFI.Card.Interrupt.Entry
theorem alignedStack {sp : BitVec 64}
    (h : (sp != ArmFull.Functions.Align_bits sp 16) = false) : sp.toNat % 16 = 0 := by
  have eq : ArmFull.Functions.Align_bits sp 16 = sp := by symm; simpa using h
  have low := IsaWitness.Std.Mem.Store.alignBits16_toNat sp
  rw [eq] at low
  omega
end CertiFFI.Card.Interrupt.Entry
end

public meta section
namespace CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt.Replay

/-- Consume the pre-indexed stack store footprint from this visit. -/
macro "stp_pre_site " recd:ident : tactic =>
  `(tactic| (
    intro m a rel stop R ok h _
    have valid := (show Access.Valid _ _ _ _ 8 from ($recd).access)
    have span := valid.span
    memory_site h, span, True.intro
    · exact alignedStack (valid.stack rfl)
    change m.regs.SP_EL0 + _ = _
    rw [h.sp]
    <;> rfl))

/-- The post-indexed load reads the old SP. Its increment affects only the
post-state, so no writeback offset occurs in the read footprint. -/
macro "ldp_post_site " recd:ident : tactic =>
  `(tactic| (
    intro m a rel stop R ok h _
    have valid := (show Access.Valid _ _ _ _ 8 from ($recd).access)
    have span := valid.span
    have clean := (show Access.Read _ _ _ from valid.permission).clean
    memory_site h, span, clean
    · exact alignedStack (valid.stack rfl)
    change m.regs.SP_EL0 = _
    rw [h.sp]
    <;> exact (BitVec.add_zero _).symm))

/-- The pre-indexed load reads at the new base, on any base register. -/
macro "ldp_pre_site " recd:ident : tactic =>
  `(tactic| (
    intro m a rel stop R ok h _
    have valid := (show Access.Valid _ _ _ _ 8 from ($recd).access)
    have span := valid.span
    have clean := (show Access.Read _ _ _ from valid.permission).clean
    memory_site h, span, clean
    all_goals first
      | exact alignedStack (valid.stack rfl)
      | change CertiFFI.Card.Walk.OpStep.baseOf m.regs.gpr m.regs.SP_EL0 _ + _ = _
        rw [h.gpr,h.sp]
        <;> rfl))

end CertiFFI.Card.Interrupt.Entry
end
