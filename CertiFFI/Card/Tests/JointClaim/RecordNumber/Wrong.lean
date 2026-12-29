/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.RecordNumber.Goal
/-! Three wrong descriptions of `strtod` for `record_number`, and why no certificate can hold them: each lacks a field of `CertifiedJoint`, and here it is PROVED that this field is false. (crypto-b87c) -/
noncomputable section
namespace CertiFFI.Card.Tests.RecordNumber.Wrong
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false

/-! ## 1. A double from a described function, but the header says that no vector register is used -/
def kept : Header := { header with vectors := .kept }
theorem kept_not_sound : kept.sound 16400 = false := by rfl
/-- Nothing else in it is wrong: the same description without its double passes. -/
theorem without_double : Assumption.sound kept { strtod with says := .described { Library.C.strtodSays with float := none } } = true := by rfl

/-! ## 2. A model that looks at x5, which the description doesn't name -/
def peek (c : Seen []) (_ : Held [] Library.C.strtodSays.arrays [] false []) : Gives .void (some 64) [] Library.C.strtodSays.arrays [] := ⟨(), c.x 5, ⟨(), ((), ()), (), (), (), ()⟩, []⟩
theorem peek_not_fair : ¬ Says.Fair (.described Library.C.strtodSays) (exactly peek) := by
  intro fair
  let c : Seen [] := ⟨fun _ => 0#64, (), []⟩
  let d : Seen [] := ⟨fun i => if i = 5 then 1#64 else 0#64, (), []⟩
  let m : Held [] Library.C.strtodSays.arrays [] false [] := ⟨(), ([0#8], ()), (), (), (), (), ()⟩
  have same : Library.C.strtodSays.SameArguments c.x d.x := by
    refine ⟨?_, ?_, nofun, ?_⟩
    · intro w h; cases List.mem_singleton.mp h; rfl
    · intro x h; cases List.mem_singleton.mp h; trivial
    · intro r h
      have h : r ∈ [0] := h
      cases List.mem_singleton.mp h; rfl
  have both := (fair.2.2 c d m m same rfl trivial ⟨rfl, trivial⟩ rfl rfl rfl).1
  have one : exactly peek c m (peek c m) := rfl
  rw [show exactly peek c m = exactly peek d m from both] at one
  have bits : (0#64 : BitVec 64) = 1#64 := congrArg Gives.float one
  exact absurd bits (by decide)

/-! ## 3. An array that can't be there at any call: 2^60 bytes -/
def hugeSays : Described := { arrays := [⟨1, .reg 0, .fixed (2^60), .read⟩], inputs := [⟨1, 0, 64, []⟩], library := true, answer := .void, float := some 64, allowed := fun c _ => c.x 1 = 0#64 }
theorem huge_never_possible (value : hugeSays.Model) (room : Nat) (library : Bool) : ¬ Says.Possible room library (.described hugeSays) value := by
  rintro ⟨base, own, h, E, v, _, _, _, m, finds, _⟩
  have supply : Supply E v hugeSays.arrays m.arrays := finds.2.1
  have given := supply.1
  have count : m.arrays.1.length = 2^60 := given.count
  have low := given.low
  rw [count] at low
  have low : (arg 64 v 0).toNat + 1 * 2^60 ≤ 2^55 := low
  omega
#print axioms kept_not_sound
#print axioms peek_not_fair
#print axioms huge_never_possible
end CertiFFI.Card.Tests.RecordNumber.Wrong
end
