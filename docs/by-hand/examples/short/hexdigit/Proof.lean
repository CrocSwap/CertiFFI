module
public import OpenDoor.hexdigit.Memory

@[expose] public noncomputable section
namespace OpenDoor.hexdigit
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Lift

def model (_ : Mem) (x : BitVec 32) : BitVec 32 :=
  (hextab (x.toNat % 16)).setWidth 32

theorem result : Claim.Anywhere fun base =>
    WorksWith [] base [hextab_] (code base) [] blocks arrays [] [] false 18 (.bits 0 0 32) []
      allowed (fun _ _ _ => 0) none (value model) := by
  apply prove
  intro base plan E s m0 c x
  apply way0 c
  · exact masked_lt x _ 4 rfl
  · rw [model, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide)]
    exact congrArg (fun i => (hextab i).setWidth 32) (lowInput x _ 32 4 rfl (by decide)).symm

end OpenDoor.hexdigit
end
