/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.ReadPresent
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.WindowFacts

/-! Recover the live byte coverage of a reached snapshot from its translation walk. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)
set_option autoImplicit false

variable {P : VA → Prop} {s t : State} {snap : StateSnap}

theorem Mapped.walk (mem : Mapped P s) (sep : ReadDescDisjoint (seeReset s))
    (w : Walks (seeReset s) (seeReset t)) : Mapped P t :=
  ⟨fun q h => w.normal (mem.normal q h), mem.low,
    fun q h => w.readPresent sep (mem.low q h) (mem.present q h)⟩

theorem Mapped.filled (mem : Mapped P s) (sep : ReadDescDisjoint (seeReset s))
    (h : atSnap s snap t) : Filled P snap.V := by
  intro q hq
  rw [← h.2.2.2.2 q (mem.low q hq)]
  exact (mem.walk sep h.1).present q hq

theorem Mapped.afterRun {E : Env} {pc : VA} {n : Nat} (mem : Mapped P s)
    (start : At E pc s) (run : Run E n s t) : Mapped P t := by
  obtain ⟨_,_,_,cur⟩ := start
  exact mem.walk cur.sep run.walk

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
end
