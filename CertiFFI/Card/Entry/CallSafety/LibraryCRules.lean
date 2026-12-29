/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LibraryC
public import CertiFFI.Card.Entry.CallSafety.LibraryByHand

/-! What the caller of a C library function has ready, in the words of LibraryC.lean. `L` is the memory of the library itself, `errno` in it: nothing is known about these bytes behind a call. -/
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Library.C
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry.CallSafety.Claim (memory)
open CertiFFI.Card.Entry.CallSafety.Claim.Library
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-! ## An area that is read, seen from the caller (non-null and apart from `L`) -/

/-- `xs` stands in memory from `p` on when the BL is reached: non-null, readable, outside the
callee's stack, and outside `L`. -/
structure Source (L : C.Bytes) (s : State) (room : Nat) (out : StateSnap) (p : BitVec 64) (xs : List (BitVec 8)) : Prop where
  some : p ≠ 0#64
  source : Library.Source s room out p xs
  away : ∀ i < xs.length, ¬ L (p + BitVec.ofNat 64 i)

theorem Source.lent {E : Env} {target pc : BitVec 64} {s v : State} {room : Nat} {out : StateSnap}
    {L : C.Bytes} {p : BitVec 64} {xs : List (BitVec 8)}
    (h : C.Source L s room out p xs) (enter : PathCall.Entry E target pc s out v) : C.Lent L room v p xs :=
  ⟨h.some, h.source.area enter, h.away⟩

theorem Source.ofEntry {F room : Nat} {s : State} {out : StateSnap} {L : C.Bytes} {p : BitVec 64} {xs : List (BitVec 8)}
    (h : C.Lent L (F + room) s p xs) (sp : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F)
    (far : ∀ q, ¬ Library.Stack (F + room) s q → out.V q = memory s q) : C.Source L s room out p xs :=
  ⟨h.some, Library.Source.ofEntry h.area sp far, h.away⟩

end CertiFFI.Card.Entry.CallSafety.Claim.Library.C
end
