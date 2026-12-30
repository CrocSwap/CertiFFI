module
public import OpenDoor.opened.Memory
public import OpenDoor.start.Proof
@[expose] public noncomputable section
namespace OpenDoor.opened
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- `used` is 0 afterwards, as in the local. The result is `v`, the local's limit, and the caller's limit. -/
def model (m : Mem) (v : BitVec 64) : BitVec 64 × Mem :=
  (v + m.c.limit, { m with c := { m.c with used := 0 } })
theorem result : Works code [OpenDoor.start.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 48) none (value model) :=
  prove fun c _ => way0 c (call5 c OpenDoor.start.result (way1 c rfl))
end OpenDoor.opened
end
