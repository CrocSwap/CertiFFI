/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.Buffer

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry
open IsaWitness.Std
set_option autoImplicit false

/-- The caller supplies the pinned base state with public arguments installed.
Only the physical key buffer is specialized between the two runs. -/
structure Descriptor where
  pc : BitVec 64
  sp : BitVec 64
  gpr : Vector (BitVec 64) 31
  key : Buffer

namespace Descriptor

def init (d : Descriptor) (s : State) : State :=
  { s with regs := { s.regs with
      _PC := d.pc
      SP_EL0 := d.sp
      gpr := d.gpr
      PSTATE := { s.regs.PSTATE with DIT := 1#1, SSBS := 1#1, BTYPE := 0#2 } } }

def build (d : Descriptor) (s : State) (bytes : Nat → BitVec 8) : State :=
  d.key.install (d.init s) bytes

variable (d : Descriptor) (s : State) (bytes : Nat → BitVec 8)

theorem regs : (d.build s bytes).regs = (d.init s).regs := rfl
theorem choiceState : (d.build s bytes).choiceState = s.choiceState := rfl
theorem choiceOcc : (d.build s bytes).choiceOcc = s.choiceOcc := rfl
theorem readback {i : Nat} (hi : i < d.key.size) :
    (d.build s bytes).mem.get? (d.key.base + i) = some (bytes i) := by
  have h : d.key.contains (d.key.base + i) := by unfold Buffer.contains; omega
  rw [build,Buffer.inside h,Nat.add_sub_cancel_left]

theorem outside {p : Nat} (h : ¬ d.key.contains p) :
    (d.build s bytes).mem.get? p = s.mem.get? p :=
  Buffer.outside (s := d.init s) h

theorem pair {left right : Nat → BitVec 8} (pub : List Loc) (secret : Nat → Prop)
    (cover : ∀ q, d.key.contains q → secret q) {i : Nat} (hi : i < d.key.size)
    (ne : left i ≠ right i) :
    Grades.LowEq (Grades.SecPolicy.ofLocs pub (fun q => ¬ secret q))
      (d.build s left) (d.build s right) ∧
    ∃ q, secret q ∧ (d.build s left).mem.get? q ≠ (d.build s right).mem.get? q :=
  Buffer.pair (s := d.init s) pub secret cover hi ne

end Descriptor
end CertiFFI.Card.Entry
end
