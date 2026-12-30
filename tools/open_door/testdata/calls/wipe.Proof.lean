module
public import OpenDoor.wipe.Memory
public import OpenDoor.first.Proof
public import OpenDoor.clear.Proof
@[expose] public noncomputable section
namespace OpenDoor.wipe
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- Gives the first number of `d`, and puts 0 into element 0 of `a`. -/
def model (m : Mem) (_ : BitVec 64) : BitVec 64 × After := (m.d.getD 0 0#64, { a := m.a.set 0 0#64 })
theorem result : Works code [OpenDoor.clear.code, OpenDoor.first.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 32) none (value model) :=
  prove_at fun c => way0 c (call6 c OpenDoor.clear.result c.a_count.symm (way1 c (call8 c OpenDoor.first.result (next := way2 c rfl))))
end OpenDoor.wipe
end
