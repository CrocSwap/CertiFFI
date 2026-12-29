import OpenDoor.digit_sum
import OpenDoor.digit_sum.Paths
import OpenDoor.fill.Proof
import CertiFFI.Card.Entry.CallSafety.GuardedAnywhere

/-! WHAT IS TO BE PROVED about `digit_sum`. Nothing is proved here, and nobody changes this file. -/
noncomputable section
namespace OpenDoor.digit_sum
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
set_option autoImplicit false

/-- In these 8 bytes of the file the loader writes the address of the guard. The code computes the place: 0x1f000 + 4072. -/
def slot : Nat := 0x1ffe8
/-- Byte `i` of x. Byte 0 is the lowest. -/
def part (x : BitVec 64) (i : Nat) : BitVec 8 := x.extractLsb' (8 * i) 8
/-- What the function returns: the sum of the 8 bytes of x. -/
def model (x : BitVec 64) : BitVec 32 :=
  (part x 0).setWidth 32 + (part x 1).setWidth 32 + (part x 2).setWidth 32 + (part x 3).setWidth 32 +
  (part x 4).setWidth 32 + (part x 5).setWidth 32 + (part x 6).setWidth 32 + (part x 7).setWidth 32

/-- `digit_sum`, which calls `fill`, in a file that Linux may load at any address. 32 bytes of stack. The number of instructions is not named. -/
def Works_ : Prop := Claim.Anywhere fun base => Claim.Memory.WorksGuarded false slot base [] (code base) [OpenDoor.fill.code base] [] [] [] [] false 18 (.bits 0 0 32) []
  (fun _ _ _ => True) (fun _ _ _ => 32) none (fun x _ _ => (model (x 0), (), ()))

/-- The whole certificate, with one start state that meets every condition. -/
def Certificate_ : Prop := CertifiedGuarded false slot [] code (fun base => [OpenDoor.fill.code base]) [] [] [] [] false 18 (.bits 0 0 32) [] [] []
  (fun _ _ _ => True) (fun _ _ _ => 32) 32 none (fun x _ _ => (model (x 0), (), ()))

end OpenDoor.digit_sum
end
