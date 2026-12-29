/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.JointJumpArrays
public import CertiFFI.Card.Entry.CallSafety.JointLocal

/-! # Shared words for contracts
Ten words that several authors would otherwise each define in their own way. Nobody has to use them: a contract may use words of its own.
They come from 64 contracts by four AI agents; the places that didn't fit came from two definitions of a text, from a heap state that named the environment, and from a callback that could write nearly everywhere.
NOT COVERED: a callback that writes a variable of the program, for example a counter (`CallbackMay` allows only its stack, errno and the heap); an allocator whose arena grows (`Allocator` has a fixed one); threads; what Linux does. A text in the claim `Works` (a row of bytes up to a 0, which is counted, without a greatest length) is the same as `Text`, but there the pointer may be 0. -/
@[expose] public noncomputable section
namespace Words
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.PathCall
open IsaWitness.Release.Export.KitMem (Untagged)
open IsaWitness.Std Claim.Memory
set_option autoImplicit false

/-- A range of bytes, with membership, inclusion and disjointness. It need not be mapped. -/
structure Piece where (start : BitVec 64) (size : Nat)
def Piece.has (b : Piece) (q : BitVec 64) : Prop := Claim.bytes b.start b.size q
def Piece.within (a b : Piece) : Prop := ∀ q, a.has q → b.has q
def Piece.apart (a b : Piece) : Prop := ∀ q, ¬ (a.has q ∧ b.has q)

/-- Each byte is present in `V`. This gives no write permission. -/
def There (V : Bytes) (b : Piece) : Prop := ∀ j < b.size, (V (b.start + BitVec.ofNat 64 j)).isSome
/-- At untagged addresses outside `may`, `w` holds the same bytes as `s`. It says nothing about tagged addresses. -/
def OnlyIn (s : State) (w : StateSnap) (may : BitVec 64 → Prop) : Prop :=
  ∀ q, Untagged q → ¬ may q → w.V q = Claim.memory s q
/-- What every C function keeps: SP and x19 through x29, as in the joint claim. x18 and x30 are NOT promised. A snapshot doesn't show the vector registers,
so d8 through d15, which a C function also keeps, are not mentioned: the joint claim promises them (`LowFloats`), and who keeps a double there over a call needs that. This says nothing about memory. -/
def Abi (s : State) (w : StateSnap) : Prop :=
  w.sp = s.regs.SP_EL0 ∧ ∀ j (hj : j < 31), 19 ≤ j → j ≠ 30 → w.g[j] = s.regs.gpr[j]
/-- The `n` bytes below the initial SP. This does not reserve them. -/
def under (s : State) (n : Nat) : Piece := ⟨below s n, n⟩

/-- A nonnull pointer to readable nonzero bytes and a final zero. No encoding is assumed. -/
def Text (V : Bytes) (s : State) (p : BitVec 64) (xs : List (BitVec 8)) : Prop :=
  p ≠ 0 ∧ (∀ c ∈ xs, c ≠ 0) ∧ Access.ReadGrant s p (xs.length + 1) ∧
  ∀ i (hi : i < (xs ++ [0]).length), V (p + BitVec.ofNat 64 i) = some (xs ++ [0])[i]

/-- The allocator's invariant depends only on untagged arena bytes outside live blocks.
It assumes a fixed arena. It is only a description: nobody has shown here that an allocator meets it. -/
structure Allocator where
  arena : Piece
  good : Bytes → List Piece → Prop
  frame : ∀ (V U : Bytes) (used : List Piece), good V used →
    (∀ q, Untagged q → arena.has q → (∀ b ∈ used, ¬ b.has q) → U q = V q) → good U used

/-- The arena is present and in order, with disjoint live blocks inside. No permissions are included. -/
def HeapState (H : Allocator) (V : Bytes) (used : List Piece) : Prop :=
  There V H.arena ∧ H.good V used ∧ (∀ b ∈ used, b.within H.arena) ∧ used.Pairwise Piece.apart

/-- A callback may change its stack, errno and unprotected arena bytes. Protection covers only heap. -/
def CallbackMay (H : Allocator) (errno : Piece) (s : State) (N : Nat) (protect : BitVec 64 → Prop)
    (q : BitVec 64) : Prop := (under s N).has q ∨ errno.has q ∨ (H.arena.has q ∧ ¬ protect q)

/-- The stack can be used, the heap and the four bytes of errno can be written, and the three don't overlap.
It doesn't say which value errno has. -/
structure Ready (H : Allocator) (errno : Piece) (E : Env) (s : State) (N : Nat) (V : Bytes) (used : List Piece) : Prop where
  owned : Access.WriteGrant E s H.arena.start H.arena.size
  heap : HeapState H V used
  stack : StackGiven N E s
  size : errno.size = 4
  writable : Access.WriteGrant E s errno.start errno.size
  errnoThere : There V errno
  stackHeap : (under s N).apart H.arena
  stackErrno : (under s N).apart errno
  heapErrno : H.arena.apart errno

variable {E E' : Env} {target pc next p : BitVec 64} {s v : State} {out : StateSnap} {fs : List Claim.Code}
  {H : Allocator} {errno : Piece} {used old : List Piece} {N F m : Nat} {V U : Bytes} {xs : List (BitVec 8)}

theorem text_kept (h : Text V s p xs) (same : ∀ q, Untagged q → Claim.bytes p (xs.length + 1) q → U q = V q) :
    Text U s p xs := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun i hi => ?_⟩
  have lt : i < xs.length + 1 := by simpa using hi
  exact (same _ (Joint.plain h.2.2.1.low lt) ⟨i, lt, rfl⟩).trans (h.2.2.2 i hi)

theorem text_at (enter : Entry E target pc s out v) (h : Text out.V s p xs) :
    Text (Claim.memory v) v p xs := by
  have t := text_kept h (fun q plain _ => enter.memoryAt plain)
  refine ⟨h.1, h.2.1, grantAt enter h.2.2.1.toNormal ?_, t.2.2.2⟩
  intro i hi
  rw [h.2.2.2 i (by simpa using hi)]
  rfl

/-- Use the caller's read grant and the reverse of Entry.memoryAt, or reflexivity on return. -/
theorem text_back (grant : Access.ReadGrant s p (xs.length + 1)) (h : Text V v p xs)
    (same : ∀ q, Untagged q → U q = V q) : Text U s p xs :=
  text_kept (V := V) ⟨h.1, h.2.1, grant, h.2.2.2⟩ fun q plain _ => same q plain

theorem heap_back (h : HeapState H V used) (low : H.arena.start.toNat + H.arena.size ≤ 2^55)
    (same : ∀ q, Untagged q → H.arena.has q → U q = V q) : HeapState H U used := by
  refine ⟨fun j hj => ?_, H.frame _ _ _ h.2.1 (fun q a b _ => same q a b), h.2.2⟩
  rw [same _ (Joint.plain low hj) ⟨j, hj, rfl⟩]
  exact h.1 j hj

theorem heap_at (enter : Entry E target pc s out v) (low : H.arena.start.toNat + H.arena.size ≤ 2^55)
    (h : HeapState H out.V used) : HeapState H (Claim.memory v) used :=
  heap_back h low fun _ plain _ => enter.memoryAt plain

theorem ready_at (enter : Entry E target pc s out v) (h : Ready H errno E s N out.V used)
    (sp : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F) (fit : F + m ≤ N)
    (whole : F % 16 = 0) (part : m % 16 = 0) (all : N % 16 = 0) :
    Ready H errno (Claim.only E fs next) v m (Claim.memory v) used := by
  have inside : (under v m).within (under s N) := fun _ b => Joint.lent_inside h.stack fit (enter.regs.sp.trans sp) b
  refine ⟨Joint.writeAt enter h.owned, heap_at enter h.owned.low h.heap, Joint.lend enter h.stack fit whole part all sp,
    h.size, Joint.writeAt enter h.writable, fun j hj => ?_, fun q b => h.stackHeap q ⟨inside q b.1, b.2⟩,
    fun q b => h.stackErrno q ⟨inside q b.1, b.2⟩, h.heapErrno⟩
  rw [enter.memoryAt (Joint.plain h.writable.low hj)]
  exact h.errnoThere j hj

/-- The caller keeps its stack and grants. The callee supplies the current list of live blocks. -/
theorem ready_back {initial : Bytes} (caller : Ready H errno E s N initial old)
    (returned : Ready H errno E' v m V used) (same : ∀ q, Untagged q → U q = V q) :
    Ready H errno E s N U used := by
  refine ⟨caller.owned, heap_back returned.heap caller.owned.low (fun q a _ => same q a),
    caller.stack, caller.size, caller.writable, fun j hj => ?_, caller.stackHeap,
    caller.stackErrno, caller.heapErrno⟩
  rw [same _ (Joint.plain caller.writable.low hj)]
  exact returned.errnoThere j hj

theorem callback_frame (enter : Entry E target pc s out v) (h : Ready H errno E s N V used)
    (sp : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F) (fit : F + m ≤ N) (protect : BitVec 64 → Prop)
    (q : BitVec 64) (frame : (under s F).has q) : ¬ CallbackMay H errno v m protect q := by
  have le : F ≤ N := by omega
  have own := Joint.local_own h.stack le (Nat.le_refl F) q frame
  rintro (stack | err | heap)
  · have lent := Joint.lent_low h.stack fit (enter.regs.sp.trans sp) stack
    obtain ⟨i, hi, rfl⟩ := frame
    exact apart_iff.mp (Joint.lent_frame_apart h.stack le) i hi lent
  · exact h.stackErrno q ⟨own, err⟩
  · exact h.stackHeap q ⟨own, heap.1⟩
end Words

#print axioms Words.text_kept
#print axioms Words.text_at
#print axioms Words.text_back
#print axioms Words.heap_back
#print axioms Words.heap_at
#print axioms Words.ready_at
#print axioms Words.ready_back
#print axioms Words.callback_frame
