module
public import OpenDoor.twostep.Memory
public import OpenDoor.start.Proof
public import OpenDoor.add.Proof
@[expose] public noncomputable section
namespace OpenDoor.twostep
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- The caller's limit is `v` afterwards. The result is 0 and 5 more. -/
def model (m : Mem) (v : BitVec 64) : BitVec 64 × Mem :=
  (5, { m with c := { m.c with limit := v } })
theorem result : Works code [OpenDoor.start.code, OpenDoor.add.code] blocks arrays [] [] false 18 (.bits 0 0 64) [] allowed (fun _ _ _ => 48) none (value model) :=
  prove fun c _ => way0 c (call6 c OpenDoor.start.result (way1 c (call9 c OpenDoor.add.result (way2 c (by
    simp [model, OpenDoor.start.model, OpenDoor.add.model])))))
end OpenDoor.twostep
end
