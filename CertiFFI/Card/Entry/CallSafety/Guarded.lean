/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Claim
public import CertiFFI.Card.Entry.CallSafety.CompareValue
public import CertiFFI.Card.Entry.CallSafety.FrameSlots

/-! The stack guard of a compiler (`-fstack-protector`), for proofs by hand. Nothing in the library uses this file.

At its start such a function copies a secret number, the guard, into its stack. Before it returns, it compares the copy with the guard.
If they differ, it calls `__stack_chk_fail`, which does not come back. In a program linked with `-static -no-pie` the guard lies at a fixed
address, and the function loads that address from another fixed place, here called the slot (in the section .got).

`Claim.Guarded` is the statement for a function that takes numbers in registers, returns a number, calls nothing on its way to the return,
and touches no data but its own stack, the slot and the guard. `StackGuard` has the lemmas for its proof. -/

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Interrupt CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false

namespace Claim

/-- The 8 bytes from `p` on can be read when the function is called, they hold `y`, and they lie apart from the `frame` bytes of stack from
`bottom` on. -/
structure GuardCell (s : State) (bottom : BitVec 64) (frame : Nat) (p y : BitVec 64) : Prop where
  read : ReadOK s (memory s) p 8 y
  apart : Versions.Apart bottom frame p 8

/-- The data that the function may touch: its stack, the slot and the guard. -/
def GuardScope (bottom : BitVec 64) (frame : Nat) (slot guard p : BitVec 64) : Prop :=
  IsaWitness.Release.Export.KitMem.InFootX bottom frame p ∨ IsaWitness.Release.Export.KitMem.InFootX slot 8 p ∨ IsaWitness.Release.Export.KitMem.InFootX guard 8 p

/-- Like `Frame`, for a function that checks the stack guard. `slot` is the address of the 8 bytes that hold the address of the guard. The code
computes it. The address of the guard itself is no argument: this holds for EVERY address `guard`, a multiple of 8, that the slot can hold.

For EVERY value `v` of the guard the function returns to its caller with `value`. `value` and `steps` get the registers x0 to x30 of the start
and nothing else, and they stand before `guard` and `v`. So neither the result nor the number of instructions depends on where the guard lies
or what it holds.

Nothing is assumed about the code of `__stack_chk_fail`. If these conditions let the function reach the call of it, this would be false. So a
proof also shows: under these conditions the function never sets off the guard.

Not said: that the guard would catch a write past an array; that every write stays inside its array (one that touches neither the copy of the
guard nor a number used later does not contradict this); that no copy of the guard stays behind in the stack or in a register; anything about a
call that is interrupted, or during which another thread, a signal handler or a device changes the slot or the guard. -/
def Guarded (bits : Nat) (f : Code) (kept result frame : Nat) (slot : BitVec 64)
    (steps : (Nat → BitVec 64) → Nat) (value : (Nat → BitVec 64) → BitVec bits) : Prop :=
  ∀ (guard v : BitVec 64) (plan : AccessPlan) (E : Env) (s : State), Called f [] plan E s <|
    let bottom := s.regs.SP_EL0 - BitVec.ofNat 64 frame
    ByteBudget E s bottom frame →
    (frame ≤ s.regs.SP_EL0.toNat ∧ s.regs.SP_EL0.toNat ≤ 2^55 ∧ s.regs.SP_EL0.toNat % 16 = 0) →
    guard.toNat % 8 = 0 →
    GuardCell s bottom frame slot guard → GuardCell s bottom frame guard v →
    Returns plan E s (GuardScope bottom frame slot guard) (steps (arg 64 s)) fun t =>
      ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ Kept kept s g ∧
        Versions.Effect (memory s) V bottom frame ∧ reg bits g result = value (arg 64 s)

end Claim

namespace StackGuard
open Claim (GuardCell GuardScope)

variable {s : State} {bottom slot guard p y : BitVec 64} {frame : Nat} {V : Bytes}

/-! ## The slot and the guard -/

/-- After stores into its own stack the function still reads the same number from the slot and from the guard. -/
theorem later (c : GuardCell s bottom frame p y) (e : Versions.Effect (Claim.memory s) V bottom frame) : ReadOK s V p 8 y :=
  ⟨fun j hj => (e _ (c.apart j hj)).trans (c.read.bytes j hj), c.read.normal, c.read.low⟩

/-- The function may touch the slot. For the numbers of a program both conditions are `by decide`. -/
theorem spanSlot (low : slot.toNat + 8 ≤ 2 ^ 55) (even : slot.toNat % 8 = 0) : SpanAt (GuardScope bottom frame slot guard) slot 8 8 :=
  ⟨low, even, fun i hi => .inr (.inl ⟨i, hi, rfl⟩)⟩

/-- The function may touch the guard. Both conditions are premises of `Claim.Guarded`. -/
theorem spanGuard (c : GuardCell s bottom frame guard y) (even : guard.toNat % 8 = 0) : SpanAt (GuardScope bottom frame slot guard) guard 8 8 :=
  ⟨c.read.low, even, fun i hi => .inr (.inr ⟨i, hi, rfl⟩)⟩

/-- What it may touch in its stack (from `FrameSlots.grantAt`), it may touch here. -/
theorem spanStack {n k : Nat} (h : SpanAt (IsaWitness.Release.Export.KitMem.InFootX bottom frame) p n k) : SpanAt (GuardScope bottom frame slot guard) p n k :=
  ⟨h.low, h.aligned, fun i hi => .inl (h.covers i hi)⟩

/-! ## The stack -/

/-- A store of `size` bytes at `j` leaves the `n` bytes at `k` as they were, if the two places are apart. `FrameSlots.carry` is the case
`n = 8`, for example the copy of the guard. This one is also for the elements of an array of bytes. -/
theorem carry {b : BitVec 64} {k j n size : Nat} {x : BitVec (n * 8)} (old : Saved.Spill V (b + BitVec.ofNat 64 k) n x)
    (away : k + n ≤ j ∨ j + size ≤ k) (small : k + n ≤ 2 ^ 55 ∧ j + size ≤ 2 ^ 55) (h : p = b + BitVec.ofNat 64 j) (f : Nat → BitVec 8) :
    Saved.Spill (patch V p size f) (b + BitVec.ofNat 64 k) n x := by
  subst h
  refine old.carry fun i hi => Versions.Effect.ofPatch V _ size f _ ?_
  have eq : b + BitVec.ofNat 64 k + BitVec.ofNat 64 i - (b + BitVec.ofNat 64 j) = BitVec.ofNat 64 (k + i) - BitVec.ofNat 64 j := by
    rw [← BitVec.sub_sub, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm b, BitVec.add_sub_cancel]
  rw [eq, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-! ## The check -/

/-- The flags of `subs xD, xN, xM` and of `cmp xN, xM`. -/
theorem flags (g : Vector (BitVec 64) 31) (n m d : BitVec 5) (hn : n.toNat < 31) (hm : m.toNat < 31) :
    (AddSubShift.result true true ⟨1, 0, m, 0, n, d⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).2 = FlagValue.arithmetic true g[n.toNat] g[m.toNat] := by
  change (ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.rd64G n g) (AddSubImm.opnd2 true (IsaWitness.Release.Export.KitL1.rd64G m g <<< (0 : Nat))) (AddSubImm.cin true)).2 = _
  rw [BitVec.shiftLeft_zero, WordResult.read64 g n hn, WordResult.read64 g m hm]
  rfl

/-- When the copy and the guard are the same number, `b.ne` to the call of `__stack_chk_fail` is not taken, and `b.eq` around it is. -/
theorem passes (g : Vector (BitVec 64) 31) (n m d : BitVec 5) (hn : n.toNat < 31) (hm : m.toNat < 31) (same : g[n.toNat] = g[m.toNat]) :
    condHolds 1#4 (AddSubShift.result true true ⟨1, 0, m, 0, n, d⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).2 = false ∧
    condHolds 0#4 (AddSubShift.result true true ⟨1, 0, m, 0, n, d⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).2 = true := by
  rw [flags g n m d hn hm, same, CompareValue.sub_ne (.inr rfl), CompareValue.sub_eq (.inr rfl)]
  simp

end StackGuard
end CertiFFI.Card.Entry.CallSafety
end
