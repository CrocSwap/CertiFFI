module
public import OpenDoor.touch.Memory
@[expose] public noncomputable section
namespace OpenDoor.touch
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std

/-- `seen` counts up. If `slot` is not NULL, its `err` becomes 3 and its `pos` is the result, else the result is 0. -/
def model (m : Mem) : BitVec 64 × Mem :=
  let q := { m.q with seen := m.q.seen + 1 }
  match m.sl with
  | none => (0, { m with q })
  | some sl => (sl.pos, ⟨q, some { sl with err := 3 }⟩)

theorem result : Works code [] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 0) none (value model) := by
  apply prove
  intro plan E s m c
  cases h : m.sl with
  | none => exact way0 c h (by simp [model, h])
  | some sl => exact way1 c h (by simp [model, h])
end OpenDoor.touch
