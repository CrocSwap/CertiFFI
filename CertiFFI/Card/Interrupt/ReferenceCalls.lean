/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Allowed
public import CertiFFI.Card.Interrupt.ReadOutcome

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl.Mem (accGPR0)
open IsaWitness.Release.Export.TwoRunCallNodes
open IsaWitness.Release.Export.TwoRunPairRetry
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
set_option autoImplicit false

/-- The reference call may use any descriptor draw. Pair accesses can cross a page. -/
structure ReferenceCalls (G : Regs → Prop) (mem : Memory) (P : VA → Prop) : Prop where
  facts : ∀ s : State, G s.regs → s.mem = mem → ∃ c, CallFacts P s c

theorem ReferenceCalls.of {G : Regs → Prop} {mem : Memory} {P : VA → Prop}
    (h : ∀ s : State, G s.regs → s.mem = mem → ∃ c, CallFacts P s c) :
    ReferenceCalls G mem P := ⟨h⟩

variable [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]

open IsaWitness.Std.Mem.Store (readHalf)
variable {s t : State} {c : IsaWitness.Std.Translate.Cfg} {P : VA → Prop} {va : VA} {n : Nat}

private theorem latePair (f : CallFacts P s c) (w : n = 8 ∨ n = 16)
    (sp : SpanAt P va n (readHalf n)) (tc : Bool) (v : AccessDescriptor)
    (run : (Mem.Call.readP va n (accGPR0 .MemOp_LOAD false false tc v s.regs) true).run s =
      .error (.User (.Error_ExceptionTaken ())) t) : t.regs.PSTATE.EL ≠ 0#2 := by
  rcases f.loadPair w sp tc v with ⟨pr,ram⟩ | ⟨cross,ram⟩
  · exact lateReadP pr (accGPR0_load false tc v s.regs)
      (accGPR0_unordered .MemOp_LOAD false tc v s.regs) w ram run
  · exact lateReadX cross (accGPR0_load false tc v s.regs) ram run

private theorem lateStorePair (f : CallFacts P s c) (w : n = 8 ∨ n = 16)
    (sp : SpanAt P va n (readHalf n)) (tc : Bool) (v : AccessDescriptor) (value : BitVec (n * 8))
    (run : (Mem.Call.writeP va n (accGPR0 .MemOp_STORE false false tc v s.regs) true value).run s =
      .error (.User (.Error_ExceptionTaken ())) t) : t.regs.PSTATE.EL ≠ 0#2 := by
  rcases f.storePair w sp tc v with ⟨pr,ram⟩ | ⟨cross,ram⟩
  · exact lateWriteP pr (accGPR0_store false tc v s.regs) value w ram run
  · exact lateWriteX cross (accGPR0_store false tc v s.regs) value ram run

theorem ReferenceCalls.late {G : Regs → Prop} {mem : Memory} {P : VA → Prop} {p : RunStep}
    (h : ReferenceCalls G mem P) (op : MemOp) : LateCalls G mem op (@Allowed P p op) := by
  intro tc v s g sm α m allow t run
  obtain ⟨c,f⟩ := h.facts s g sm
  cases allow with
  | load size span _ =>
    obtain ⟨profile, ram⟩ := f.load size span tc v
    exact lateRead profile (accGPR0_load false tc v s.regs)
      (accGPR0_unordered .MemOp_LOAD false tc v s.regs) ram run
  | store value size span =>
    obtain ⟨profile, ram⟩ := f.store size span tc v
    exact lateWrite profile (accGPR0_store false tc v s.regs) value ram run
  | load4 span _ => exact (f.single (.inl rfl) span tc v).late run
  | load8 span _ => exact (f.single (.inr rfl) span tc v).late run
  | @loadPairAny va _ span _ =>
    by_cases align : va.toNat % 8 = 0
    · exact latePair f (.inr rfl) ⟨span.low,align,span.covers⟩ tc v run
    · exact (f.misalignedPair span align tc v).late run
  | loadPair span _ => exact latePair f (.inr rfl) span tc v run
  | loadPairW sp div _ => exact latePair f (.inl rfl) (sp.pairW div) tc v run
  | storePair value span => exact lateStorePair f (.inr rfl) span tc v value run
  | storePairW value sp => exact lateStorePair f (.inl rfl) (sp.pairW (by decide)) tc v value run
  | storePairWAt value sp div => exact lateStorePair f (.inl rfl) (sp.pairW div) tc v value run

end CertiFFI.Card.Interrupt.Replay
end
