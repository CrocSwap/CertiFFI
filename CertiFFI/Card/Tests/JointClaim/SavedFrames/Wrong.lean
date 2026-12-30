/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.SavedFrames.Two
/-! What the rules in SavedFrames.lean refuse. Each example holds with the number that stands in its last line; with the ones in front of it Lean must find no proof (`fail_if_success`). -/
open CertiFFI.Card.Interrupt CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Walk.Region
open CertiFFI.Card.Rules.Release.Export IsaWitness.Std
open IsaWitness.Release.Export.KitStp (stpLE)
open CertiFFI.Card.Entry.CallSafety.SavedRegisters
namespace CertiFFI.Card.Tests.SavedFrames
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety Claim Claim.Memory
noncomputable section
variable {s : State} {E : Env} {T : List Area} {os : List Obj} {t : StateSnap}

/-- `sub sp, sp, #32`: 16 or 48 bytes are not the frame of 32. -/
example (now : Now s T (stackObj s 32 :: os) t.V)
    (g : KeptBut [] s t.g) (sp : t.sp = s.regs.SP_EL0) :
    Held s 32 0 T os [] [] (lower t) := by
  fail_if_success
    exact Held.sub 32 0 now (t := t) _ g sp rfl (f := fun a => ⟨a.g, a.sp - 16#64, a.fl, a.V⟩) (fun _ => rfl) rfl
  fail_if_success
    exact Held.sub 32 0 now (t := t) _ g sp rfl (f := fun a => ⟨a.g, a.sp - 48#64, a.fl, a.V⟩) (fun _ => rfl) rfl
  exact Held.sub 32 0 now (t := t) _ g sp rfl (f := fun a => ⟨a.g, a.sp - 32#64, a.fl, a.V⟩) (fun _ => rfl) rfl

/-- `add sp, sp, #32`: the frame of 32 bytes isn't given back by 16 or by 48. -/
example (h : Held s 32 0 T os [] [18] t) :
    KeptAbi true 18 s (higher t).g := by
  fail_if_success
    exact (h.add _ (f := fun a => ⟨a.g, a.sp + 16#64, a.fl, a.V⟩) (fun _ => rfl) rfl).1.free18 rfl
  fail_if_success
    exact (h.add _ (f := fun a => ⟨a.g, a.sp + 48#64, a.fl, a.V⟩) (fun _ => rfl) rfl).1.free18 rfl
  exact (h.add _ (f := fun a => ⟨a.g, a.sp + 32#64, a.fl, a.V⟩) (fun _ => rfl) rfl).1.free18 rfl

/-- The frame grows by 32 bytes, not by 16 or 48. -/
example (h : Held s 16 32 T os [(29,0),(30,8)] [] t) :
    Held s 48 0 T os [(29,32),(30,40)] [] (lower t) := by
  fail_if_success
    exact Held.down 16 0 32 h _ rfl (f := fun a => ⟨a.g, a.sp - 16#64, a.fl, a.V⟩) (fun _ => rfl) rfl
  fail_if_success
    exact Held.down 16 0 32 h _ rfl (f := fun a => ⟨a.g, a.sp - 48#64, a.fl, a.V⟩) (fun _ => rfl) rfl
  exact Held.down 16 0 32 h _ rfl (f := fun a => ⟨a.g, a.sp - 32#64, a.fl, a.V⟩) (fun _ => rfl) rfl

/-- The lower 32 bytes are given back, not 16 or 48. -/
example (h : Held s 48 0 T os [(29,32),(30,40)] [] t) :
    Held s 16 32 T os [(29,0),(30,8)] [] (higher t) := by
  fail_if_success
    exact Held.up 16 0 32 h [(29,0),(30,8)] _ (by simp [raised]) rfl (f := fun a => ⟨a.g, a.sp + 16#64, a.fl, a.V⟩) (fun _ => rfl) rfl
  fail_if_success
    exact Held.up 16 0 32 h [(29,0),(30,8)] _ (by simp [raised]) rfl (f := fun a => ⟨a.g, a.sp + 48#64, a.fl, a.V⟩) (fun _ => rfl) rfl
  exact Held.up 16 0 32 h [(29,0),(30,8)] _ (by simp [raised]) rfl (f := fun a => ⟨a.g, a.sp + 32#64, a.fl, a.V⟩) (fun _ => rfl) rfl

/-- A value of 4 bytes at 0 or at 8 would destroy the saved x29 or x30. -/
example (room : StackGiven 32 E s) (h : Held s 32 0 T os [(29,0),(30,8)] [] t) :
    stackOK t.sp 31 := by
  fail_if_success
    exact let k := 0; (h.empty.putW room k 0 _ (by decide +revert) (by decide +revert) (by decide +revert) rfl (v := fun _ => 0)
      (f := fun a => ⟨a.g, a.sp, a.fl, patch a.V (addr a.sp k) 4 (fun i => (0#32).extractLsb' (8 * i) 8)⟩)
      (fun _ => rfl) rfl rfl).1.2.2
  fail_if_success
    exact let k := 8; (h.empty.putW room k 0 _ (by decide +revert) (by decide +revert) (by decide +revert) rfl (v := fun _ => 0)
      (f := fun a => ⟨a.g, a.sp, a.fl, patch a.V (addr a.sp k) 4 (fun i => (0#32).extractLsb' (8 * i) 8)⟩)
      (fun _ => rfl) rfl rfl).1.2.2
  exact let k := 16; (h.empty.putW room k 0 _ (by decide +revert) (by decide +revert) (by decide +revert) rfl (v := fun _ => 0)
    (f := fun a => ⟨a.g, a.sp, a.fl, patch a.V (addr a.sp k) 4 (fun i => (0#32).extractLsb' (8 * i) 8)⟩)
    (fun _ => rfl) rfl rfl).1.2.2

/-- The value of 4 bytes stands at 8, not at 4 or 12. -/
example (room : StackGiven 32 E s) (h : WithLocals s 32 0 T os [] [] [(8,.w 0)] t) :
    WithLocals s 32 0 T os [] [] [(8,.w 0)] (fetch 0 t) := by
  fail_if_success
    exact (h.getW room 1 4 0 0 _ rfl rfl (f := fetch 0) (fun _ => rfl) rfl).2
  fail_if_success
    exact (h.getW room 1 12 0 0 _ rfl rfl (f := fetch 0) (fun _ => rfl) rfl).2
  exact (h.getW room 1 8 0 0 _ rfl rfl (f := fetch 0) (fun _ => rfl) rfl).2

/-- It has 4 bytes, not 8. -/
example (room : StackGiven 32 E s) (h : WithLocals s 32 0 T os [] [] [(8,.w 0)] t) :
    WithLocals s 32 0 T os [] [] [(8,.w 0)] (fetch 0 t) := by
  fail_if_success
    exact (h.getWord room 1 8 0 8 0 _ (by decide) rfl rfl (f := fetch 0) (fun _ => rfl) rfl).2
  exact (h.getWord room 1 8 0 4 0 _ (by decide) rfl rfl (f := fetch 0) (fun _ => rfl) rfl).2

/-- A value of 8 bytes at 0 or at 8 would destroy the saved x29 or x30. -/
example (room : StackGiven 32 E s) (h : Held s 32 0 T os [(29,0),(30,8)] [] t) :
    stackOK t.sp 31 := by
  fail_if_success
    exact let k := 0; (h.empty.putX room k 0 _ (by decide +revert) (by decide +revert) (by decide +revert) rfl (v := fun _ => 0)
      (f := fun a => ⟨a.g, a.sp, a.fl, patch a.V (addr a.sp k) 8 (fun i => (0#64).extractLsb' (8 * i) 8)⟩)
      (fun _ => rfl) rfl rfl).1.2.2
  fail_if_success
    exact let k := 8; (h.empty.putX room k 0 _ (by decide +revert) (by decide +revert) (by decide +revert) rfl (v := fun _ => 0)
      (f := fun a => ⟨a.g, a.sp, a.fl, patch a.V (addr a.sp k) 8 (fun i => (0#64).extractLsb' (8 * i) 8)⟩)
      (fun _ => rfl) rfl rfl).1.2.2
  exact let k := 16; (h.empty.putX room k 0 _ (by decide +revert) (by decide +revert) (by decide +revert) rfl (v := fun _ => 0)
    (f := fun a => ⟨a.g, a.sp, a.fl, patch a.V (addr a.sp k) 8 (fun i => (0#64).extractLsb' (8 * i) 8)⟩)
    (fun _ => rfl) rfl rfl).1.2.2

/-- The value of 8 bytes stands at 8, not at 4 or 12. -/
example (room : StackGiven 32 E s) (h : WithLocals s 32 0 T os [] [] [(8,.x 0)] t) :
    WithLocals s 32 0 T os [] [] [(8,.x 0)] (fetch 0 t) := by
  fail_if_success
    exact (h.getX room 1 4 0 0 _ rfl rfl (f := fetch 0) (fun _ => rfl) rfl).2
  fail_if_success
    exact (h.getX room 1 12 0 0 _ rfl rfl (f := fetch 0) (fun _ => rfl) rfl).2
  exact (h.getX room 1 8 0 0 _ rfl rfl (f := fetch 0) (fun _ => rfl) rfl).2

/-- It has 8 bytes, not 4. -/
example (room : StackGiven 32 E s) (h : WithLocals s 32 0 T os [] [] [(8,.x 0)] t) :
    WithLocals s 32 0 T os [] [] [(8,.x 0)] (fetch 0 t) := by
  fail_if_success
    exact (h.getWord room 1 8 0 4 0 _ (by decide) rfl rfl (f := fetch 0) (fun _ => rfl) rfl).2
  exact (h.getWord room 1 8 0 8 0 _ (by decide) rfl rfl (f := fetch 0) (fun _ => rfl) rfl).2

/-- `stp x19, x0` at 0 or at 8 would destroy the saved x29 or x30. -/
example (room : StackGiven 32 E s) (h : Held s 32 0 T os [(29,0),(30,8)] [] t) :
    stackOK t.sp 31 := by
  fail_if_success
    exact let k := 0; (h.empty.mixed (al := 8) room 19 k _ (by decide) (by decide +revert) (by decide +revert) rfl (by decide +revert) rfl
      (v := fun a => a.g[19]) (w := fun a => a.g[0])
      (f := fun a => ⟨a.g, a.sp, a.fl, patch a.V (addr a.sp k) 16
        (fun i => (stpLE a.g[19] a.g[0]).extractLsb' (8 * i) 8)⟩) (fun _ => rfl) rfl).1.2.2
  fail_if_success
    exact let k := 8; (h.empty.mixed (al := 8) room 19 k _ (by decide) (by decide +revert) (by decide +revert) rfl (by decide +revert) rfl
      (v := fun a => a.g[19]) (w := fun a => a.g[0])
      (f := fun a => ⟨a.g, a.sp, a.fl, patch a.V (addr a.sp k) 16
        (fun i => (stpLE a.g[19] a.g[0]).extractLsb' (8 * i) 8)⟩) (fun _ => rfl) rfl).1.2.2
  exact let k := 16; (h.empty.mixed (al := 8) room 19 k _ (by decide) (by decide +revert) (by decide +revert) rfl (by decide +revert) rfl
    (v := fun a => a.g[19]) (w := fun a => a.g[0])
    (f := fun a => ⟨a.g, a.sp, a.fl, patch a.V (addr a.sp k) 16
      (fun i => (stpLE a.g[19] a.g[0]).extractLsb' (8 * i) 8)⟩) (fun _ => rfl) rfl).1.2.2

/-- The code may write x18, which the header leaves free, but not x19 or x30. -/
example (h : Left s [] t) :
    ∃ r : Nat, KeptAbi true 18 s (t.g.setIfInBounds r 0) := by
  fail_if_success
    exact let r := 19; ⟨r, (h.write r _ (v := fun _ => 0) (f := fun a => ⟨a.g.setIfInBounds r 0, a.sp, a.fl, a.V⟩) (fun _ => rfl) rfl).1.free18 rfl⟩
  fail_if_success
    exact let r := 30; ⟨r, (h.write r _ (v := fun _ => 0) (f := fun a => ⟨a.g.setIfInBounds r 0, a.sp, a.fl, a.V⟩) (fun _ => rfl) rfl).1.free18 rfl⟩
  exact let r := 18; ⟨r, (h.write r _ (v := fun _ => 0) (f := fun a => ⟨a.g.setIfInBounds r 0, a.sp, a.fl, a.V⟩) (fun _ => rfl) rfl).1.free18 rfl⟩

/-- The value stands 24 bytes above the end of the lent stack, not 8 or 16. -/
example (x : BitVec 64) (h : WithLocals s 32 16 T os [(29,0)] [] [(8,.x x)] t) :
    Saves s 48 [(24,.x x),(16,.x s.regs.gpr[29])] t.V := by
  fail_if_success
    exact ((h.saves) :
      Saves s 48 [(8,.x x),(16,.x s.regs.gpr[29])] t.V)
  fail_if_success
    exact ((h.saves) :
      Saves s 48 [(16,.x x),(16,.x s.regs.gpr[29])] t.V)
  exact h.saves

/-- The frame has 32 bytes, not 16 or 24, with the values at the places named. -/
example (x : BitVec 64) (sp : t.sp = below s 48 + BitVec.ofNat 64 16)
    (g : KeptBut [] s t.g) (now : Now s T (stackObj s 48 :: os) t.V)
    (sv : Saves s 48 [(24,.x x),(16,.x s.regs.gpr[29])] t.V) :
    WithLocals s 32 16 T os [(29,0)] [] [(8,.x x)] t := by
  fail_if_success
    exact WithLocals.again 32 16 [(29,0)] [] [(16,.x x)] sp g sv now rfl rfl
  fail_if_success
    exact WithLocals.again 32 16 [(29,0)] [] [(24,.x x)] sp g sv now rfl rfl
  exact WithLocals.again 32 16 [(29,0)] [] [(8,.x x)] sp g sv now rfl rfl

end
end CertiFFI.Card.Tests.SavedFrames
