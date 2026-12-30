module
public import OpenDoor.digested.Memory
public import OpenDoor.start.Proof
public import OpenDoor.feed.Proof
public import OpenDoor.digest.Proof
@[expose] public noncomputable section
namespace OpenDoor.digested
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
/-- The xor of the low halves of `d[0]` (0 if there is none) and of `limit`. -/
def model (m : Mem) (_ limit : BitVec 64) : BitVec 32 :=
  (m.d.getD 0 0#64).setWidth 32 ^^^ limit.setWidth 32
theorem result : Works code [OpenDoor.start.code, OpenDoor.feed.code, OpenDoor.digest.code] blocks arrays [] [] false 18 (.bits 0 0 32) [] allowed (fun _ _ _ => 80) none (value model) :=
  prove_at fun c =>
    way0 c (call9 c OpenDoor.start.result (way1 c (call13 c OpenDoor.feed.result c.d_count.symm (way2 c (call16 c OpenDoor.digest.result (way3 c (by
      simp [model, OpenDoor.start.model, OpenDoor.feed.model, OpenDoor.digest.model])))))))
end OpenDoor.digested
end
