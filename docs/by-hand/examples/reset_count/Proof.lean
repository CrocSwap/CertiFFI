module
public import OpenDoor.reset_count.Memory
public import OpenDoor.zero_count.Proof
@[expose] public noncomputable section
namespace OpenDoor.reset_count
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std

/-- Returns the old `n`. Afterwards `n` is 0 and `last` is the old `n`. -/
def model (m : Mem) : BitVec 32 × Mem := (m.c.n, { m with c := { m.c with n := 0, last := m.c.n } })

/-- `call4` is the call at instruction 4: it takes the theorem about `zero_count`. -/
theorem result : Works code [OpenDoor.zero_count.code] blocks arrays [] [] false 18 (.bits 0 0 32) [] allowed (fun _ _ _ => 32) none (value model) :=
  prove fun c => way0 c (call4 c OpenDoor.zero_count.result (way1 c rfl))
end OpenDoor.reset_count
end
