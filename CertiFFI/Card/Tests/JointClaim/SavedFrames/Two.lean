/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.SavedFrames
/-! A frame in two steps: x29 and x30 are saved, 32 more bytes are reserved, x19 goes there together with a value of the function's own, which is read back, and all is undone. -/
open CertiFFI.Card.Interrupt CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Walk.Region
open CertiFFI.Card.Rules.Release.Export IsaWitness.Std
open IsaWitness.Release.Export.KitStp (stpLE)
open CertiFFI.Card.Entry.CallSafety.SavedRegisters
namespace CertiFFI.Card.Tests.SavedFrames
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety Claim Claim.Memory
noncomputable section
variable {s : State} {E : Env} {T : List Area} {os : List Obj} {t : StateSnap}

def lower (a : StateSnap) : StateSnap := ⟨a.g, a.sp - 32#64, a.fl, a.V⟩
def higher (a : StateSnap) : StateSnap := ⟨a.g, a.sp + 32#64, a.fl, a.V⟩
def pair (v : StateSnap → BitVec 64) (a : StateSnap) : StateSnap :=
  ⟨a.g, a.sp, a.fl, patch a.V (a.sp + 16#64) 16
    (fun i => (stpLE a.g[19] (v a)).extractLsb' (8 * i) 8)⟩
def fetch (x : BitVec 64) (a : StateSnap) : StateSnap :=
  ⟨a.g.setIfInBounds 1 x, a.sp, a.fl, a.V⟩
def finish (s : State) (a : StateSnap) : StateSnap :=
  ⟨(a.g.setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30], a.sp + 16#64, a.fl, a.V⟩

/-- After saving x29 and x30, reserve 32 more bytes, save x19 with a local,
read that local back into x1, then unwind with x18 free. -/
theorem splitFrame (room : StackGiven 48 E s)
    (h : Held s 16 32 T os [(29,0),(30,8)] [18,29,30] t) (v : StateSnap → BitVec 64) :
    ReadOK s (pair v (lower t)).V (addr (lower t).sp 24) 8 (v (lower t)) ∧
    KeptAbi true 18 s (finish s (higher (fetch (v (lower t)) (pair v (lower t))))).g := by
  have h := Held.down 16 0 32 h _ rfl (f := lower) (fun _ => rfl) rfl
  have h := (h.empty.mixed (al := 8) room 19 16 _ (by decide) (by decide) rfl rfl rfl rfl
    (f := pair v) (v := fun a => a.g[19]) (w := v) (fun _ => rfl) rfl).2
  obtain ⟨⟨_,rd,_⟩,h⟩ := h.getX room 1 24 0 (v (lower t)) _ rfl rfl
    (f := fetch (v (lower t))) (fun _ => rfl) rfl
  have h := Held.up 16 0 32 h.base [(29,0),(30,8)] _ (by simp [raised]) rfl
    (f := higher) (fun _ => rfl) rfl
  have l := (h.leave (al := 8) room 29 30 _ (by decide) (by decide) (by decide) (by decide)
    rfl (f := finish s) (fun _ => rfl) rfl).2.1
  fail_if_success have b := l.back rfl
  exact ⟨rd, l.free18 rfl⟩

example (room : StackGiven 48 E s) (h : Held s 16 32 T os [(29,0),(30,8)] [18,29,30] t) :
    KeptAbi true 18 s (finish s (higher (fetch t.g[0] (pair (fun a => a.g[0]) (lower t))))).g :=
  (splitFrame room h (fun a => a.g[0])).2

example (room : StackGiven 48 E s) (h : Held s 16 32 T os [(29,0),(30,8)] [18,29,30] t) :
    ReadOK s (pair (fun _ => 0) (lower t)).V (addr (lower t).sp 24) 8 0 :=
  (splitFrame room h (fun _ => 0)).1
end
end CertiFFI.Card.Tests.SavedFrames
