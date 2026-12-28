/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedLift

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Recorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export KitMem
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms OSWitness.Machine
set_option autoImplicit false

variable {E : Env} {plan : AccessPlan} {P : VA → Prop} {pc next sp : VA}
  {s₀ a : State} {g : Vector (BitVec 64) 31} {V : Bytes} {d : Nat} {nextW : BitVec 32}

/-- The segment anchor survives either direction of a conditional branch.
The event is recorded at the actual branch state, using the placed row. -/
theorem bcond {fl : BitVec 4} (good : E.Safe) (det : CodeDet E.code)
    (x : Branch.BCond.Fields)
    (mem : E.code pc (Branch.BCond.encode x)) (nextMem : E.code next nextW)
    (placed : plan pc = some (.condBranch x,d))
    (hw : Continues (Branch.BCond.encode x))
    (plain : (Branch.BCond.encode x).extractLsb' 12 20 ≠ 0xD69F0#20)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (Branch.BCond.encode x) = true)
    (cf : classifyForm (Branch.BCond.encode x) = some Branch.BCond.form)
    (low : (Table.destination pc x.imm19).toNat < 2^55)
    (dest : (if condHolds x.cond fl then Table.destination pc x.imm19 else pc + 4#64) = next)
    (start : At E pc a) (snap : atState s₀ g sp (some fl) V a) :
    ∃ t, Run E 1 a t ∧ At E next t ∧ atState s₀ g sp (some fl) V t ∧
      Recorded plan E P 1 a t := by
  obtain ⟨t,_,run,atT,post⟩ := stepBcondTimed (s₀ := s₀) (g := g) (sp := sp)
    (V := V) (fl := fl) good det x mem nextMem hw nr cf rfl low dest a start snap
  exact ⟨t,run,atT,post,noData (op := .condBranch x) run det start mem placed plain nr rfl⟩

/-- CBZ uses the tested register. Its step contract forgets incoming flags. -/
theorem cbz {fl : Option (BitVec 4)} (good : E.Safe) (det : CodeDet E.code)
    (x : Branch.CBZ.Fields)
    (mem : E.code pc (Branch.CBZ.encode x)) (nextMem : E.code next nextW)
    (placed : plan pc = some (.cbz x,d))
    (hw : Continues (Branch.CBZ.encode x))
    (plain : (Branch.CBZ.encode x).extractLsb' 12 20 ≠ 0xD69F0#20)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (Branch.CBZ.encode x) = true)
    (cf : classifyForm (Branch.CBZ.encode x) = some Branch.CBZ.form)
    (low : (Table.destination pc x.imm19).toNat < 2^55)
    (dest : (if cbzIsZero x.sf x.Rt g then Table.destination pc x.imm19 else pc + 4#64) = next)
    (start : At E pc a) (snap : atState s₀ g sp fl V a) :
    ∃ t, Run E 1 a t ∧ At E next t ∧ atState s₀ g sp none V t ∧
      Recorded plan E P 1 a t := by
  obtain ⟨t,_,run,atT,post⟩ := stepCbzTimed (s₀ := s₀) (g := g) (sp := sp)
    (V := V) (fl := fl) good det x mem nextMem hw nr cf rfl low dest a start snap
  exact ⟨t,run,atT,post,noData (op := .cbz x) run det start mem placed plain nr rfl⟩

/-- A direct jump consumes one placed row and forgets flags. -/
theorem jump {fl : Option (BitVec 4)} (good : E.Safe) (det : CodeDet E.code)
    (x : BitVec 26)
    (mem : E.code pc (Branch.B.encode x)) (nextMem : E.code next nextW)
    (placed : plan pc = some (.jump x,d))
    (hw : Continues (Branch.B.encode x))
    (plain : (Branch.B.encode x).extractLsb' 12 20 ≠ 0xD69F0#20)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (Branch.B.encode x) = true)
    (cf : classifyForm (Branch.B.encode x) = some Branch.B.form)
    (low : (Table.destination pc x).toNat < 2^55)
    (dest : Table.destination pc x = next)
    (start : At E pc a) (snap : atState s₀ g sp fl V a) :
    ∃ t, Run E 1 a t ∧ At E next t ∧ atState s₀ g sp none V t ∧
      Recorded plan E P 1 a t := by
  obtain ⟨t,_,run,atT,post⟩ := stepJumpTimed (s₀ := s₀) (g := g) (sp := sp)
    (V := V) (fl := fl) good det x mem nextMem hw nr cf rfl low dest a start snap
  exact ⟨t,run,atT,post,noData (op := .jump x) run det start mem placed plain nr rfl⟩

end CertiFFI.Card.Entry.Recorded
end
