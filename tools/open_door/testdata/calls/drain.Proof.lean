module
public import OpenDoor.drain.Memory
public import OpenDoor.take.Proof
public import OpenDoor.resets.Proof
@[expose] public noncomputable section
namespace OpenDoor.drain
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- Adds the value to the sum, puts 0 in its place, counts one more reset, and gives the new sum plus the new number of resets. -/
def model (m : Mem) : BitVec 64 × Mem :=
  let sum := m.b.sum + m.b.value.setWidth 64
  (sum + (m.b.resets + 1#32).setWidth 64, { b := { value := 0#32, resets := m.b.resets + 1#32, sum := sum } })
theorem result : Works code [OpenDoor.take.code, OpenDoor.resets.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 32) none (value model) :=
  prove fun {_ _ _ m0} c => way0 c (call4 c OpenDoor.take.result fun a0 e => way1 c (call10 c OpenDoor.resets.result fun a1 e1 => way2 c (by
    have e : BitVec.setWidth 32 a0 = m0.b.value := e
    have e1 : BitVec.setWidth 32 a1 = m0.b.resets + 1#32 := e1
    rw [e, e1]
    simp [model, OpenDoor.take.model])))
end OpenDoor.drain
end
