module
public import OpenDoor.zero_count.Memory
@[expose] public noncomputable section
namespace OpenDoor.zero_count
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std

/-- `last` gets the old `n`, `n` becomes 0, `id` stays. -/
def model (m : Mem) : Mem := { m with c := { m.c with n := 0, last := m.c.n } }

theorem result : Works code [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun c => way0 c rfl
end OpenDoor.zero_count
end
