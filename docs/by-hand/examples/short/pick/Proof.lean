module
public import OpenDoor.pick.Memory
public import CertiFFI.Card.Entry.CallSafety.MemoryMasks
@[expose] public noncomputable section
namespace OpenDoor.pick
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Lift

/-- Entry c & 15 of the table. -/
def model (_ : Mem) (c : BitVec 32) : BitVec 32 := tab (c.toNat % 16)

theorem works : WorksWith [] 0#64 [tab_] code [] blocks arrays [] [] false 18 (.bits 0 0 32) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun c x => way0 c (masked_lt x _ 4 rfl) (congrArg tab (lowInput x _ 32 4 rfl (by decide)).symm)
end OpenDoor.pick
