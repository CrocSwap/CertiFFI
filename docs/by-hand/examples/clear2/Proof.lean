/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.clear2
import OpenDoor.clear2.Paths
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.LibraryRest
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.MemoryValues
/-! `struct state { long first; int size, have, next; }; void clear2(struct state *s) { s->have = 0; s->next = 0; }`: one store of 8 bytes clears both fields. It begins 12 bytes behind the start of the struct, so its address is never a multiple of 8. -/
noncomputable section
namespace OpenDoor.clear2
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Interrupt (SpanAt)
open IsaWitness.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.clear2

/-! ## The statement -/
/-- The struct: first at 0, size at 8, have at 12, next at 16, then 4 bytes of padding, which stay as they are. -/
abbrev row : Block := ⟨.reg 0, 24, 8, [⟨0, 8, 1, []⟩, ⟨8, 4, 1, []⟩, ⟨12, 4, 1, []⟩, ⟨16, 4, 1, []⟩], .update, false, false⟩
/-- `unalignedStores`: instruction 0 of the function itself, `stur xzr, [x0, #12]`. -/
abbrev header : Header := { code := code, blocks := [row], free18 := true, kept := 18, answer := .void, unalignedStores := [(0, 0)] }
def allowed (_ : header.Seen) (_ : header.Held) : Prop := True
def cleared (x : Contents row.parts) : Contents row.parts := (x.1, x.2.1, #v[0], #v[0], ())
/-- have and next are 0, first and size are as before. -/
def value (_ : header.Seen) (m : header.Held) : End header := .returns ⟨(), (), ⟨(cleared m.blocks.1, ()), (), (), (), (), ()⟩, []⟩
theorem sound : header.sound 0 = true := by decide +kernel
/-- The header names the store, and no other instruction states less than its full alignment. -/
theorem named : alignedBoth header.unalignedLoads header.unalignedStores header.coded header.arrays (code 0) [] = true := by decide +kernel

/-! ## The proof -/
variable {base : BitVec 64} {s : State}
theorem place0 : baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 12 = row.base s + BitVec.ofNat 64 12 := by
  show s.regs.gpr[0] + _ = arg 64 s 0 + _
  rw [arg_64 s 0 (by decide)]; rfl
theorem zero : Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 31 (KitL1.onGpr (initial s).g)) = (0 : BitVec (8 * 8)) := by
  rw [KitLoad.castWidth_same]; exact (stored_zero _).2.2
theorem works : ∀ _ : Unit, Load.All .anywhere fun base => WorksJoint header () base allowed (fun _ _ => 0) none (exactly value) := by
  intro _ base page low54
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  have l : Loaded (image base) plan E := l
  obtain ⟨_, _, _, ⟨_, _, _, _, _, blocks, _, _⟩, _, _, apart, _⟩ := prem
  have given : BlockGiven row E s m.blocks.1 := blocks.1
  have inside : Inside row.size row.parts := by decide
  have small : ∀ a ∈ header.allAreas base s hid 0 m, a.size = 0 ∨ a.start.toNat + a.size ≤ 2^55 := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inl rfl
    · obtain rfl := List.mem_singleton.mp ha
      exact .inr given.low
  have now : Now s (header.allAreas base s hid 0 m) [stackObj s 0, blockObj s row inside m.blocks.1] (memory s) :=
    ⟨rfl, apart, small, by
      intro o ho
      rcases List.mem_cons.mp ho with rfl | ho
      · trivial
      · obtain rfl := List.mem_singleton.mp ho
        exact BlockHolds.start given (.inr rfl), fun _ _ => rfl⟩
  obtain ⟨span, write, after⟩ := now.storeField given rfl (i := 1) rfl (al := 1) (off := 12) (n := 8) (y' := cleared m.blocks.1) place0 (zero (s := s)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
    refine ⟨fun i hi => .inl ⟨by simp at hi ⊢; omega, rfl⟩, fun i hi => .inl ⟨by simp at hi ⊢; omega, rfl⟩, fun i hi => .inr (.inl ?_), fun i hi => .inr (.inl ?_), trivial⟩ <;>
      (have : i = 0 := Nat.lt_one_iff.mp hi; subst this; exact ⟨by decide, by decide, rfl⟩))
  have wide : ∀ {p : BitVec 64} {n a : Nat}, SpanAt (InAreas (header.allAreas base s hid 0 m)) p n a → SpanAt (InAreas (header.allAreas base s hid 0 m ++ header.errnoArea own)) p n a :=
    fun h => ⟨h.low, h.aligned, fun j hj => by obtain ⟨x, hx, b⟩ := h.covers j hj; exact ⟨x, List.mem_append_left _ hx, b⟩⟩
  have kept : ∀ j (hj : j < 31), 18 ≤ j → (path0.out (image base) (initial s)).g[j] = s.regs.gpr[j] := fun _ _ _ => rfl
  obtain ⟨u, moved, cur, snap, log⟩ := path0.body l good det s _ (initial s) (wide span) write s start (startSnap s)
  refine ofRun l good det (i := 1) moved cur (by decide +kernel) snap log kept fun t snap => ?_
  refine ⟨nofun, _, rfl, nofun, _, _, rfl, snap, fun j hj ge _ => kept j hj ge, by simp [AllPoint], trivial, nofun, trivial, trivial, ?_, ?_, trivial, trivial, trivial, trivial, trivial⟩
  · exact fun q far => after.rest q fun a ha w => far a (List.mem_append_left _ ha) w
  · have h : BlockHolds s row _ (cleared m.blocks.1) := after.holds _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact ⟨h.written (valid_free _ (by decide) _), trivial⟩
end OpenDoor.clear2
