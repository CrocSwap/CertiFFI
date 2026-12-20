/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.ReadFrame

/-! Partial stores can be retried in any mixture of reference input and
output bytes. Only a completed instruction has to install all the outputs.
The physical store footprint may be empty on an early abort. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
set_option autoImplicit false

/-- Local memory obligations of an attempt, shared by normal completion
and the actual exception handoff. The address map here is the read map,
not a requirement that every byte is resident. -/
structure Effect (P : VA → Prop) (k : LinuxK) (p : RunStep) (l : LinuxK) (s t : State) : Prop where
  access : Access P l s
  frame : ReadFrame s t
  writes : LocalWrites P s t
  value : ∀ v a, TagClosed P v → translated s v a → s.mem.get? a ≠ t.mem.get? a →
    t.mem.get? a = content k p.post v
  visible : ∀ v a, TagClosed P v → el0ReadPA? s v = some a → s.mem.get? a ≠ t.mem.get? a →
    content l t v = t.mem.get? a
  high : ∀ v : VA, TagClosed P v → v.getLsbD 55 = true → userMem s v = userMem t v

variable {P : VA → Prop} {k l : LinuxK} {p : RunStep} {s t : State}

theorem Effect.impact (h : Effect P k p l s t) : Impact P k p l s t :=
  h.access.impact h.frame h.writes h.value

theorem Effect.bytes (h : Effect P k p l s t) (v : VA) (hv : TagClosed P v) :
    content l t v = content l s v ∨ content l t v = content k p.post v := by
  by_cases eq : userMem s v = userMem t v
  · exact .inl (content_of_raw eq.symm)
  have lo : v.getLsbD 55 = false := Bool.eq_false_iff.mpr fun high => eq (h.high v hv high)
  obtain ⟨a,pa,diff⟩ := h.frame v lo eq
  exact .inr ((h.visible v a hv pa diff).trans (h.value v a hv (.inl pa) diff))

theorem Effect.retry (h : Effect P k p l s t) (start : Start P k p l s)
    (regs : userRegs s = userRegs t) : Retry P k p l s t :=
  ⟨start.regs.trans regs,h.bytes,h.impact⟩

/-- Only reference writes can require an additional output proof. -/
theorem Effect.commit (h : Effect P k p l s t) (start : Start P k p l s)
    (regs : userRegs p.post = userRegs t)
    (installed : ∀ v, TagClosed P v → userMem p.pre v ≠ userMem p.post v →
      content l t v = content k p.post v) : Commit P k p l s t := by
  refine ⟨regs,fun v hv => ?_,h.impact⟩
  by_cases eq : userMem p.pre v = userMem p.post v
  · rcases h.bytes v hv with same | done
    · exact (same.trans ((start.clean hv eq).trans (content_of_raw eq))).symm
    · exact done.symm
  · exact (installed v hv eq).symm

theorem Effect.readOnly (h : Effect P k p l s t) (start : Start P k p l s)
    (regs : userRegs p.post = userRegs t)
    (ref : ∀ v, TagClosed P v → userMem p.pre v = userMem p.post v) :
    Commit P k p l s t :=
  h.commit start regs (fun v hv ne => (ne (ref v hv)).elim)

/-- Covers fetch faults, faults before a store, and instructions that only
touch translation descriptors. -/
theorem noDataWrite (access : Access P l s) (frame : ReadFrame s t)
    (high : ∀ v : VA, TagClosed P v → v.getLsbD 55 = true → userMem s v = userMem t v)
    (unchanged : ∀ v a, translated s v a → s.mem.get? a = t.mem.get? a) :
    Effect P k p l s t :=
  ⟨access,frame,fun v a _ tr diff => (diff (unchanged v a tr)).elim,
    fun v a _ tr diff => (diff (unchanged v a tr)).elim,
    fun v a _ tr diff => (diff (unchanged v a (.inl tr))).elim,high⟩

end CertiFFI.Card.Interrupt
end
