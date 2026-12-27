/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.DataStart
public import CertiFFI.Card.Interrupt.Paired

/-! A pair aligned to its element width has two individually aligned
halves. The second translation is taken in the actual intermediate state. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Release.Export.TwoRunCallNodes
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 20000

variable {P : VA → Prop} {v : VA} {s t : State} {acc : ArmFull.AccessDescriptor}
  {c : Cfg} {p : RunStep}

variable {n : Nat}

theorem halfBounds (w : n = 8 ∨ n = 16) :
    readHalf n + readHalf n = n ∧ (readHalf n = 4 ∨ readHalf n = 8) := by
  rcases w with rfl | rfl <;> decide

abbrev upper (v : VA) (n : Nat) := Sail.BitVec.addInt v (readHalf n)

theorem upper_eq (v : VA) (n : Nat) : upper v n = v + BitVec.ofNat 64 (readHalf n) :=
  IsaWitness.Std.Mem.Store.addInt_natCast v _

theorem SpanAt.first (sp : SpanAt P v n (readHalf n)) (w : n = 8 ∨ n = 16) :
    SpanAt P v (readHalf n) (readHalf n) :=
  sp.narrow 0 (by have := halfBounds w; omega) (by simp) sp.aligned

theorem SpanAt.second (sp : SpanAt P v n (readHalf n)) (w : n = 8 ∨ n = 16) :
    SpanAt P (upper v n) (readHalf n) (readHalf n) := by
  refine sp.narrow (readHalf n) (Nat.le_of_eq (halfBounds w).1) (upper_eq v n) ?_
  rw [upper_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
  have h := sp.aligned
  rcases (halfBounds w).2 with e | e <;> rw [e] at h ⊢ <;> omega

theorem Replay.CleanSpan.first (h : Replay.CleanSpan p v n) (w : n = 8 ∨ n = 16) :
    Replay.CleanSpan p v (readHalf n) :=
  fun i hi => h i (by have := halfBounds w; omega)

theorem Replay.CleanSpan.second (h : Replay.CleanSpan p v n) (w : n = 8 ∨ n = 16) :
    Replay.CleanSpan p (upper v n) (readHalf n) := by
  intro i hi
  rw [upper_eq,BitVec.add_assoc,← BitVec.ofNat_add]
  exact h (readHalf n + i) (by have := halfBounds w; omega)

theorem LaneProfile.half (sp : SpanAt P v n n) (w : n = 4 ∨ n = 8) (cfg : cfgAt s v = some c)
    (gpr : acc.acctype = .AccessType_GPR) : LaneProfile s v n acc c :=
  ⟨cfg,gpr,by omega,IsaWitness.Std.Mem.Store.inQuantity16_of_aligned (by omega)
    (by simp [isAligned,sp.aligned])⟩

end CertiFFI.Card.Interrupt
end
