/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.TrapNext.Proof
import CertiFFI.Card.Tests.JointClaim.ThreadEnter.Proof
import CertiFFI.Card.Tests.JointClaim.TwoBlocks.Proof
/-! Wrong statements about a trap, and about a variable of the thread. Lean refuses each of them: by the form of the header, or because what the claim asks for is false.
Beside them stand good ones of the same kind. What only the program file can show (another distance, size or name) is tested in tools/open_door/test_thread_variable.py. -/

noncomputable section
namespace CertiFFI.Card.Tests.WrongEnds
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 800000

/-! ## Traps, with the function `next` -/
namespace Trap
open TrapNext
def largest : header.Held := ⟨((#v[0x7fffffff#32], ()), ()), (), (), (), (), (), ()⟩
/-- WRONG: the statement allows the trap AND a return for the largest number. -/
def either (_ : header.Seen) (m : header.Held) (e : End header) : Prop :=
  e = .leaves ⟨0, by decide⟩ () (holding (old m)) ∨ e = .returns ⟨old m + 1, (), holding (old m + 1), []⟩
theorem either_refused (x : header.Seen) : ¬ header.TrapsExact (fun _ _ => True) either := fun h =>
  absurd ((h x largest trivial ⟨0, by decide⟩ () _ _ _ (List.mem_singleton.mpr rfl) (.inl rfl)).1 _ (.inr rfl)) (by intro no; cases no)
/-- WRONG: whether the trap comes hangs on an answer that the statement doesn't see, as of an assumed function that isn't in `listed`. Then it can only say "for some answer". -/
def hidden (_ : header.Seen) (m : header.Held) (e : End header) : Prop :=
  ∃ failed : Bool, e = if failed then .leaves ⟨0, by decide⟩ () (holding (old m)) else .returns ⟨old m + 1, (), holding (old m + 1), []⟩
theorem hidden_refused (x : header.Seen) : ¬ header.TrapsExact (fun _ _ => True) hidden := fun h =>
  absurd ((h x largest trivial ⟨0, by decide⟩ () _ _ _ (List.mem_singleton.mpr rfl) ⟨true, rfl⟩).1 _ ⟨false, rfl⟩) (by intro no; cases no)
/-- WRONG: at the trap the memory may be anything, and the statement doesn't say so in `untold`. -/
def anyMemory (_ : header.Seen) (_ : header.Held) (e : End header) : Prop := ∃ left, e = .leaves ⟨0, by decide⟩ () left
theorem anyMemory_refused (x : header.Seen) : ¬ header.TrapsExact (fun _ _ => True) anyMemory := fun h => by
  have two := (h x largest trivial ⟨0, by decide⟩ () (holding 0) [] [] (List.mem_singleton.mpr rfl) ⟨_, rfl⟩).2 (by decide) () (holding 1) [] [] ⟨_, rfl⟩
  exact absurd (congrArg (fun l : header.Left => (show Vector (BitVec 32) 1 from l.blocks.1.1)[0]) two) (by decide)
/-- Good: the same with `untold`. -/
def untold : Header := { header with untold := [0] }
theorem untold_sound : untold.sound 0 = true := by decide +kernel

def isBrk : CertiFFI.Card.Walk.Listing.Op → Bool | .more (.brk _) => true | _ => false
theorem good_place : header.TrapAt 0 ⟨0x4000d0, .void⟩ := ⟨8, 1000#16, by decide, by decide +kernel, rfl⟩
/-- WRONG: instruction 7 is no BRK. -/
theorem noBrk : ¬ header.TrapAt 0 ⟨0x4000cc, .void⟩ := by
  rintro ⟨i, imm, hi, pc, op⟩
  have all : ∀ i < 9, Layout.pc (header.code 0).pc (header.code 0).text i = Exit.start 0 ⟨0x4000cc, .void⟩ → isBrk ((header.code 0).text.op i) = false := by decide +kernel
  have no := all i hi pc
  rw [op] at no
  cases no
/-- WRONG: the exit lies in our own code, and `traps` doesn't name it. -/
theorem notNamed : ¬ header.Away 0 ⟨0x4000d0, .void⟩ := fun h => absurd (h.1 _ (List.mem_cons_self ..)) (by decide +kernel)
theorem noExit : ({ header with traps := [1] } : Header).sound 0 = false := by decide +kernel
theorem twice : ({ header with traps := [0, 0] } : Header).sound 0 = false := by decide +kernel
theorem untoldNoTrap : ({ header with traps := [], untold := [0] } : Header).sound 0 = false := by decide +kernel
/-- WRONG: a trap says nothing of registers. -/
theorem tellsRegister : ({ header with exits := [⟨0x4000d0, .bits 0 0 32⟩] } : Header).sound 0 = false := by decide +kernel
/-- WRONG in this version: a trap beside functions that deal with blocks. Without the trap the same header is good. -/
theorem withBlocks : ({ JointClaim.TwoBlocks.header with traps := [0] } : Header).trapsSound = false := by decide +kernel
theorem withoutTrap : JointClaim.TwoBlocks.header.trapsSound = true := by decide +kernel
end Trap

/-! ## Variables of the thread, with the function `enter` -/
namespace Thread
open ThreadEnter
def with_ (b : Memory.Block) : Bool := ({ header with blocks := [b] } : Header).sound 0
theorem good : with_ depth = true := by decide +kernel
theorem null : with_ { depth with null := true } = false := by decide +kernel
theorem loose : with_ { depth with loose := true } = false := by decide +kernel
/-- WRONG: the 16 bytes that the system keeps behind the thread register. -/
theorem systemPlace : with_ { depth with place := .thread 8 } = false := by decide +kernel
/-- WRONG: 4 bytes of a struct of 16. Good: two numbers that fill the 8 bytes as one row. -/
theorem partOfStruct : with_ { depth with size := 16, align := 8 } = false := by decide +kernel
theorem row : with_ { depth with size := 8, parts := [⟨0, 4, 2, []⟩] } = true := by decide +kernel

/-- WRONG: a place behind a pointer that stands in a variable of the thread. Good: the same behind a pointer that is an argument. -/
def behind (p : Place) : Bool := ({ header with blocks := [⟨p, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩, ⟨.stored p 0, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩] } : Header).sound 0
theorem pointerInVariable : behind (.thread 16) = false := by decide +kernel
theorem pointerInArgument : behind (.reg 0) = true := by decide +kernel

/-- Assumed functions: WRONG with the address in a variable of the thread, or with such a variable in their description. -/
def call (entry : Claim.Joint.Entry) (bs : List Memory.Block) : Assumption := { entry, room := 0, calls := [0x4000f4], says := .described { blocks := bs, answer := .void, allowed := fun _ _ => True } }
def assume (a : Assumption) : Bool := ({ header with assumed := [a] } : Header).threadsSound
theorem plainCall : assume (call (.at_ 0x400210) []) = true := by decide +kernel
theorem entryInVariable : assume (call (.behind (.stored (.thread 16) 0)) []) = false := by decide +kernel
theorem describedVariable : assume (call (.at_ 0x400210) [depth]) = false := by decide +kernel
/-- WRONG: a function that works with vector registers, or that takes or returns a `double`, beside a variable of the thread: there the read of the register has no step. Good: `.kept`. -/
def working (v : Vectors) : Bool := ({ header with vectors := v } : Header).threadsSound
theorem ordinary : working .kept = true := by decide +kernel
theorem withVectors : working .used = false := by decide +kernel
theorem withDouble : working (.float [64] (some 64)) = false := by decide +kernel
/-- WRONG: a number of instructions in such a statement. The field `uncounted` of the certificate is then false. -/
theorem counted (k : header.Seen → header.Held → Nat) : ((header.lands.isEmpty && !header.inPieces) || (some k).isNone) = false := rfl
/-- Without `threadKept` nothing is known of the thread register behind an assumed call. -/
theorem notKept (v t : IsaWitness.Std.State) (rest : Prop) : ThreadStays false v t rest ↔ rest := Iff.rfl
end Thread
end CertiFFI.Card.Tests.WrongEnds
end
