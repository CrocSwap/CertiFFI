/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Allowed
public import CertiFFI.Card.Interrupt.Paired

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl.Mem (accGPR0)
open IsaWitness.Release.Export.TwoRunCallNodes
open IsaWitness.Release.Export.TwoRunPairRetry
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
set_option autoImplicit false

/-- The reference call may use any descriptor draw. Pair accesses can cross a page. -/
structure ReferenceCalls (G : Regs → Prop) (mem : Memory) (P : VA → Prop) : Prop where
  load : ∀ (s : State), G s.regs → s.mem = mem → ∀ tc v va n, ScalarSize n → SpanAt P va n n →
    let a := accGPR0 .MemOp_LOAD false false tc v s.regs
    ∃ c, Profile s va n a c ∧ RamRead s c a va n
  store : ∀ (s : State), G s.regs → s.mem = mem → ∀ tc v va n, ScalarSize n → SpanAt P va n n →
    let a := accGPR0 .MemOp_STORE false false tc v s.regs
    ∃ c, Profile s va n a c ∧ Ram s c a va n
  loadPair : ∀ (s : State), G s.regs → s.mem = mem → ∀ tc v va, SpanAt P va 16 8 →
    let a := accGPR0 .MemOp_LOAD false false tc v s.regs
    ∃ c, (Profile s va 16 a c ∧ RamReadP s c a va 16) ∨ (Cross s va 16 a c ∧ CrossRamRead s c a va 16)
  storePair : ∀ (s : State), G s.regs → s.mem = mem → ∀ tc v va, SpanAt P va 16 8 →
    let a := accGPR0 .MemOp_STORE false false tc v s.regs
    ∃ c, (Profile s va 16 a c ∧ RamP s c a va 16) ∨ (Cross s va 16 a c ∧ CrossRam s c a va 16)
  storePairW : ∀ (s : State), G s.regs → s.mem = mem → ∀ tc v va, SpanAt P va 8 8 →
    let a := accGPR0 .MemOp_STORE false false tc v s.regs
    ∃ c, Profile s va 8 a c ∧ RamP s c a va 8

variable [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]

theorem ReferenceCalls.late {G : Regs → Prop} {mem : Memory} {P : VA → Prop} {p : RunStep}
    (h : ReferenceCalls G mem P) (op : MemOp) : LateCalls G mem op (@Allowed P p op) := by
  intro tc v s g sm α m allow t run
  cases allow with
  | load size span _ =>
    obtain ⟨_, profile, ram⟩ := h.load s g sm tc v _ _ size span
    exact lateRead profile (accGPR0_load false tc v s.regs)
      (accGPR0_unordered .MemOp_LOAD false tc v s.regs) ram run
  | store value size span =>
    obtain ⟨_, profile, ram⟩ := h.store s g sm tc v _ _ size span
    exact lateWrite profile (accGPR0_store false tc v s.regs) value ram run
  | loadPair span _ =>
    rcases h.loadPair s g sm tc v _ span with ⟨_, ⟨profile, ram⟩ | ⟨cross, ram⟩⟩
    · exact lateReadP profile (accGPR0_load false tc v s.regs)
        (accGPR0_unordered .MemOp_LOAD false tc v s.regs) (.inr rfl) ram run
    · exact lateReadX cross (accGPR0_load false tc v s.regs) ram run
  | storePair value span =>
    rcases h.storePair s g sm tc v _ span with ⟨_, ⟨profile, ram⟩ | ⟨cross, ram⟩⟩
    · exact lateWriteP profile (accGPR0_store false tc v s.regs) value (.inr rfl) ram run
    · exact lateWriteX cross (accGPR0_store false tc v s.regs) value ram run
  | storePairW value span =>
    obtain ⟨_, profile, ram⟩ := h.storePairW s g sm tc v _ span
    exact lateWriteP profile (accGPR0_store false tc v s.regs) value (.inl rfl) ram run

end CertiFFI.Card.Interrupt.Replay
end
