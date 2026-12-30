module
public import OpenDoor.add.Memory
@[expose] public noncomputable section
namespace OpenDoor.add
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- `n` more in `used`; `limit` stays. -/
def model (m : Mem) (n : BitVec 64) : Mem :=
  { m with c := { m.c with used := m.c.used + n } }
theorem result : Works code [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun c _ => way0 c rfl
end OpenDoor.add
end
