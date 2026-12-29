/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LibraryCalls

/-! Contracts for functions of the C library whose code nobody has proved. Definitions only. They are used in `AssumedAt`
(LibraryCalls.lean), and a theorem with that premise is CONDITIONAL: nothing here says that a real library keeps them.

`L` is the memory of the library itself: `errno` of the running thread, and all bytes that the library keeps for its own use. The C standard allows a library function
to set `errno` even without an error, if its description does not speak of `errno` (C11 7.5 paragraph 3), and it does not forbid a library to change memory of its own.
So each contract leaves the bytes in `L` open. No argument may lie in `L`. A statement that uses these contracts says for every `L` what it needs: that the caller's
data and stack are not in `L`. Nobody checks that `L` really holds all such bytes of the library in the program: if it does not, the assumption can be false.
Pointers must not be null, also with length 0, as in C11 7.24.1 paragraph 2. That a pointer with length 0 is valid otherwise is not asked, because it can't be said here;
there the assumption is stronger than the standard. It is stronger, too, where `AssumedAt` is: no system call, and at the return only `room` bytes of stack have changed.
Not said: that no library function sets `errno` to zero, although C says so; calls that are interrupted; which bytes the library reads. -/
open IsaWitness.Release.Export.KitMem (InFootX)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Library.C
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry.CallSafety.Claim (memory)
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- A set of bytes, by their addresses. -/
abbrev Bytes := BitVec 64 → Prop

/-- The bytes `xs` that the caller lends for reading: they stand from `p` on, outside the callee's stack, and not in `L`. -/
structure Lent (L : Bytes) (room : Nat) (v : State) (p : BitVec 64) (xs : List (BitVec 8)) : Prop where
  some : p ≠ 0#64
  area : Library.Area room v p xs
  away : ∀ i < xs.length, ¬ L (p + BitVec.ofNat 64 i)

/-- The `n` bytes from `p` on that the caller lends for writing. -/
structure Target (L : Bytes) (room : Nat) (E : Env) (v : State) (p : BitVec 64) (n : Nat) : Prop where
  some : p ≠ 0#64
  space : Library.Space room E v p n
  away : ∀ i < n, ¬ L (p + BitVec.ofNat 64 i)

/-- `xs` has no zero byte. A string of C is such an `xs` with one zero byte behind it. -/
def NoZero (xs : List (BitVec 8)) : Prop := ∀ b ∈ xs, b ≠ 0#8

/-- What may change when `n` bytes at `p` are the target: these bytes and the library's own. -/
def Writes (L : Bytes) (p : BitVec 64) (n : Nat) (q : BitVec 64) : Prop := InFootX p n q ∨ L q

/-- `size_t strlen(const char *s)`: the number of bytes in front of the first zero byte. -/
def strlen (L : Bytes) : Contract where
  Owes room _ v := ∃ xs, NoZero xs ∧ Lent L room v v.regs.gpr[0] (xs ++ [0#8])
  Changes _ := L
  Gives v t := ∀ xs, NoZero xs → Area 0 v v.regs.gpr[0] (xs ++ [0#8]) → t.regs.gpr[0] = BitVec.ofNat 64 xs.length

/-- `int strcmp(const char *a, const char *b)`: only the sign is known. The strings may overlap. -/
def strcmp (L : Bytes) : Contract where
  Owes room _ v := ∃ xs ys, NoZero xs ∧ NoZero ys ∧ Lent L room v v.regs.gpr[0] (xs ++ [0#8]) ∧ Lent L room v v.regs.gpr[1] (ys ++ [0#8])
  Changes _ := L
  Gives v t := ∀ xs ys, NoZero xs → NoZero ys → Area 0 v v.regs.gpr[0] (xs ++ [0#8]) → Area 0 v v.regs.gpr[1] (ys ++ [0#8]) → Order t xs ys

/-- The address of the first byte `c` in `xs`, which stands from `p` on, or 0 if there is none. -/
def firstAt (p : BitVec 64) (c : BitVec 8) (xs : List (BitVec 8)) : BitVec 64 :=
  match xs.findIdx? (· == c) with
  | some i => p + BitVec.ofNat 64 i
  | none => 0#64

/-- `char *strchr(const char *s, int c)`: where the lowest byte of `c` stands first, or null. The zero byte at the end counts as part of the string. -/
def strchr (L : Bytes) : Contract where
  Owes room _ v := ∃ xs, NoZero xs ∧ Lent L room v v.regs.gpr[0] (xs ++ [0#8])
  Changes _ := L
  Gives v t := ∀ xs, NoZero xs → Area 0 v v.regs.gpr[0] (xs ++ [0#8]) →
    t.regs.gpr[0] = firstAt v.regs.gpr[0] (v.regs.gpr[1].setWidth 8) (xs ++ [0#8])

/-- `int memcmp(const void *a, const void *b, size_t n)`: only the sign is known. All `n` bytes of both must be readable. They may overlap. -/
def memcmp (L : Bytes) : Contract where
  Owes room _ v := ∃ xs ys, xs.length = v.regs.gpr[2].toNat ∧ ys.length = v.regs.gpr[2].toNat ∧
    Lent L room v v.regs.gpr[0] xs ∧ Lent L room v v.regs.gpr[1] ys
  Changes _ := L
  Gives := Library.memcmp.Gives

/-- `void *memmove(void *to, const void *from, size_t n)`: the `n` bytes at `to` are those that stood at `from` BEFORE the call. The two areas may overlap. -/
def memmove (L : Bytes) : Contract where
  Owes room E v := (∃ xs, xs.length = v.regs.gpr[2].toNat ∧ Lent L room v v.regs.gpr[1] xs) ∧ Target L room E v v.regs.gpr[0] v.regs.gpr[2].toNat
  Changes v := Writes L v.regs.gpr[0] v.regs.gpr[2].toNat
  Gives := Library.memcpy.Gives

/-- `void *memcpy(void *to, const void *from, size_t n)`: as `memmove`, but the caller owes besides that the two areas share no byte. -/
def memcpy (L : Bytes) : Contract where
  Owes room E v := (memmove L).Owes room E v ∧
    ∀ i < v.regs.gpr[2].toNat, ∀ j < v.regs.gpr[2].toNat, v.regs.gpr[0] + BitVec.ofNat 64 i ≠ v.regs.gpr[1] + BitVec.ofNat 64 j
  Changes v := Writes L v.regs.gpr[0] v.regs.gpr[2].toNat
  Gives := Library.memcpy.Gives

/-- `void *memset(void *to, int c, size_t n)`: each of the `n` bytes is then the lowest byte of `c`. -/
def memset (L : Bytes) : Contract where
  Owes room E v := Target L room E v v.regs.gpr[0] v.regs.gpr[2].toNat
  Changes v := Writes L v.regs.gpr[0] v.regs.gpr[2].toNat
  Gives := Library.memset.Gives

/-- `int *__errno_location(void)`: the address `e` of `errno`. It is no function of the C standard: glibc and musl use it for the macro `errno`.
Of the library's own bytes only those of `errno` are known to stay the same. The four bytes at `e` lie in `L`: so the other functions
may change them, and nobody has to remember it. -/
def errnoLocation (L : Bytes) (e : BitVec 64) : Contract where
  Owes _ _ _ := True
  Changes _ q := L q ∧ ¬ InFootX e 4 q
  Gives _ t := t.regs.gpr[0] = e ∧ ∀ q, InFootX e 4 q → L q

end CertiFFI.Card.Entry.CallSafety.Claim.Library.C
end
