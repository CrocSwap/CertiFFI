/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.SnapshotCall

/-! Check a direct call against the instruction word and the two offsets
in the same image. The proof works at any load address. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open Region
set_option autoImplicit false

def callOffset (pc : BitVec 64) (w : BitVec 32) :=
  Table.destination pc (w.extractLsb' 0 26)

def callCheck (pc target : BitVec 64) (w : BitVec 32) : Bool :=
  decide (Branch.BL.encode (w.extractLsb' 0 26) = w) &&
  wordContinuesOk w && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w &&
  decide (classifyForm w = some Branch.BL.form) && decide (callOffset pc w = target)

theorem linkAtOffset {E : Env} {base pc target : BitVec 64} {w : BitVec 32}
    (mem : E.code (base + pc) w) (ok : callCheck pc target w = true) :
    ∃ imm, Link E (base + pc) (base + target) imm := by
  simp only [callCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨enc,h⟩,safe⟩,cf⟩,dest⟩ := ok
  refine ⟨w.extractLsb' 0 26,?_,?_,?_,?_,?_⟩
  · rw [enc]; exact mem
  · rw [enc]; exact continues_of_ok h
  · rw [enc]; exact safe
  · rw [enc]; exact cf
  · unfold callOffset Table.destination at dest
    rw [Table.destination,BitVec.add_assoc,dest]

end CertiFFI.Card.Walk.OpStep
end
