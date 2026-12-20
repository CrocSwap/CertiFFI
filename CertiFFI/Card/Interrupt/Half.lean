/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.DataStart
public import CertiFFI.Card.Interrupt.Paired

/-! A 16-byte pair with 8-byte alignment has two individually aligned
halves. The second translation is taken in the actual intermediate state. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Release.Export.TwoRunCallNodes
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 20000

variable {P : VA → Prop} {v : VA} {s t : State} {acc : ArmFull.AccessDescriptor}
  {c : Cfg} {p : RunStep}

abbrev upper8 (v : VA) := Sail.BitVec.addInt v (readHalf 16)

theorem upper8_eq (v : VA) : upper8 v = v + BitVec.ofNat 64 8 :=
  IsaWitness.Std.Mem.Store.addInt_natCast v 8

theorem SpanAt.first (sp : SpanAt P v 16 8) : SpanAt P v 8 8 :=
  sp.narrow 0 (by decide) (by simp) sp.aligned

theorem SpanAt.second (sp : SpanAt P v 16 8) : SpanAt P (upper8 v) 8 8 := by
  refine sp.narrow 8 (by decide) (upper8_eq v) ?_
  rw [upper8_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
  have := sp.aligned
  omega

theorem Replay.CleanSpan.first (h : Replay.CleanSpan p v 16) : Replay.CleanSpan p v 8 :=
  fun i hi => h i (by omega)

theorem Replay.CleanSpan.second (h : Replay.CleanSpan p v 16) :
    Replay.CleanSpan p (upper8 v) 8 := by
  intro i hi
  rw [upper8_eq,BitVec.add_assoc,← BitVec.ofNat_add]
  exact h (8 + i) (by omega)

theorem LaneProfile.half (sp : SpanAt P v 8 8) (cfg : cfgAt s v = some c)
    (gpr : acc.acctype = .AccessType_GPR) : LaneProfile s v 8 acc c :=
  ⟨cfg,gpr,by decide,IsaWitness.Std.Mem.Store.inQuantity16_of_aligned (by decide)
    (by simp [isAligned,sp.aligned])⟩

end CertiFFI.Card.Interrupt
end
