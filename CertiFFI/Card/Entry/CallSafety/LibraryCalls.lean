/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Works
public import CertiFFI.Card.Entry.CallSafety.PathCalls
public import CertiFFI.Card.Entry.CallSafety.ComesBack
public import CertiFFI.Card.Entry.CallSafety.KnownReturn

/-! For a proof by hand of a function that calls `memcpy`, `memset` or `memcmp` of the C library, of which nothing is proved. Definitions only: what is ASSUMED
of such a call (`AssumedAt`), and what the caller's theorem then says (`EndedLibrary`). The lemmas are in LibraryByHand.lean.

A theorem with the premise `AssumedAt` is CONDITIONAL. Nothing here says that the assumption is true of any real library.
Real library functions copy with vector registers, and nobody has proved their steps. So only the two ends of the call are assumed. -/
open IsaWitness.Release.Export.KitMem (InFootX)
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Library
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Release.Export.KitMem (InFootX)
open IsaWitness.Release.Export.KitMem (Untagged)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open OSWitness.Machine
open OSWitness.Linux (LinuxK)
open OSWitness.Standard.SealStep (PathOf)
set_option autoImplicit false

/-! ## A way of the machine -/
/-- The moment of a return: at the return address, with the stack pointer of the entry. -/
def Returned (next sp : BitVec 64) (t : State) : Prop := t.regs._PC = next ∧ t.regs.SP_EL0 = sp

/-- `n` user instructions lead from `s` to `t`, none of them starts in a state of `avoid`, and none is a system call. -/
def Way (avoid : State → Prop) (n : Nat) (s t : State) : Prop :=
  ∀ (main : Nat) (k : LinuxK), ∃ xs ks os, PathOf (cycleEdge main) k s xs ks os k t ∧ xs.length = n ∧ ∀ st ∈ xs, ¬ avoid st.pre

/-- The own return of the function that was started in `s`. -/
def Home (E : Env) (s : State) : State → Prop := Returned E.ret s.regs.SP_EL0

/-- The lower halves of V8 to V15. The calling convention keeps these, and no other part of a vector register. -/
def LowFloats (s t : State) : Prop := ∀ r : Fin 32, 8 ≤ r.val → r.val < 16 → (t.regs._Z[r]).extractLsb' 0 64 = (s.regs._Z[r]).extractLsb' 0 64

/-- `x` lies outside the known code, and the stack pointer is above its value at the entry `v`. A function that runs in the usual way is never in such a state before
it returns: there it would have left its own stack upwards. At the return of each caller, however far above, the stack pointer IS above it, and that address is no known
code of the claim. So this one sentence says that the function passes none of these returns on its way. -/
def Strays (E : Env) (v x : State) : Prop := v.regs.SP_EL0.toNat < x.regs.SP_EL0.toNat ∧ ¬ ∃ w, E.code x.regs._PC w

/-- What must not happen before the end of a call that began in `v`: its return, so that the end is the FIRST return, and straying. -/
def Until (E : Env) (v x : State) : Prop := Returned v.regs.gpr[30] v.regs.SP_EL0 x ∨ Strays E v x

/-! ## What is assumed about one call -/
/-- `Owes room E v`: what the caller supplies at the entry `v`. `Changes v q`: the byte at `q` may be another one afterwards.
`Gives v t`: what holds at the return `t`. -/
structure Contract where
  Owes : Nat → Env → State → Prop
  Changes : State → BitVec 64 → Prop
  Gives : State → State → Prop

/-- The callee's own stack: `room` bytes below the stack pointer of the entry `v`. -/
def Stack (room : Nat) (v : State) (q : BitVec 64) : Prop := InFootX (v.regs.SP_EL0 - BitVec.ofNat 64 room) room q

/-- What every caller owes: x30 leads back to code of the program, `room` bytes below the stack pointer belong to the callee, and the
stack pointer is a multiple of 16. -/
structure Supplied (E : Env) (target : BitVec 64) (room : Nat) (v : State) : Prop where
  ready : At E target v
  back : ∃ w, E.code v.regs.gpr[30] w
  stack : ByteBudget E v (v.regs.SP_EL0 - BitVec.ofNat 64 room) room
  aligned : v.regs.SP_EL0.toNat % 16 = 0

/-- The return `t`: the general part, by the calling convention, and what this function gives. Not said: X0 to X18, V0 to V7, V16 to V31, the upper halves of
V8 to V15, FPCR, FPSR, DIT, SSBS, the thread pointers, and which bytes the function reads. `sp`, `saved`, `float`: the calling convention (AAPCS64).
`same`: no byte outside the destination and the own stack changes, so errno stays the same, too. That is more than the C standard promises: it lets these
functions set errno. `walk`: a user program cannot change its page tables without a system call. -/
structure Back (c : Contract) (E : Env) (room : Nat) (v t : State) : Prop where
  ready : At E v.regs.gpr[30] t
  walk : Walks (seeReset v) (seeReset t)
  sp : t.regs.SP_EL0 = v.regs.SP_EL0
  saved : ∀ j (h : j < 31), 19 ≤ j → j ≠ 30 → t.regs.gpr[j] = v.regs.gpr[j]
  float : LowFloats v t
  same : ∀ q, Untagged q → ¬ c.Changes v q → ¬ Stack room v q → memory t q = memory v q
  gives : c.Gives v t

/-- From the entry `v` the function comes to its first return without straying, and there the contract holds. -/
def Behaves (c : Contract) (E : Env) (room : Nat) (v : State) : Prop :=
  ∃ n t, Returned v.regs.gpr[30] v.regs.SP_EL0 t ∧ Way (Until E v) n v t ∧ Back c E room v t

/-- One step, the BL, leads from `u` to `v`: from code of the caller to `target`, and x30 is the address behind the BL. -/
structure Calls (E : Env) (target : BitVec 64) (u v : State) : Prop where
  step : Run E 1 u v
  there : At E target v
  link : v.regs.gpr[30] = u.regs._PC + 4#64

/-- The function that was started in `s` really comes to its BL at `pc`, without having returned before, and the BL leads to `v`. -/
def Enters (E : Env) (s : State) (pc target : BitVec 64) (v : State) : Prop :=
  ∃ k u, Way (Home E s) k s u ∧ At E pc u ∧ Calls E target u v

/-- THE ASSUMPTION about the function at `target`: each call that the function started in `s` really makes at one of `sites`, and for which it has supplied
what the contract asks, goes as the contract says, WITHOUT A SYSTEM CALL and
undisturbed by interrupts (`Way`). That there is code at `target` is assumed, too. `target` is the address in the BL: if a stub stands there, the assumption covers
stub and function together. A stub that calls the loader first does not meet it, for the loader writes the table and may make system calls. At the return the `room` bytes below
the stack pointer may have changed, too; how much stack it uses on the way is not said. That `room` is enough is part of the assumption: the author chooses it, no manual names it. `sites` are all BLs of the caller to `target`, from the program file:
for any address it would also speak of return addresses inside the callee, and then a correct function could not meet it. -/
def AssumedAt (c : Contract) (E : Env) (room : Nat) (s : State) (target : BitVec 64) (sites : List (BitVec 64)) : Prop :=
  (∃ w, E.code target w) ∧
    ∀ pc ∈ sites, ∀ v, Enters E s pc target v → Supplied E target room v → c.Owes room E v → Behaves c E room v

/-! ## The three contracts. x0, x1, x2 are the arguments.
What they give is the C standard's text (string.h). They ask more of the library than the standard does, for example in these points. With `n = 0`
nothing is asked of the pointers, so also a call `memset(NULL, 0, 0)` is assumed to go well; for the older standards that call is not defined. No byte outside
the destination and the own stack may change: not errno, which the standard lets a library function set even without an error (C11 7.5 paragraph 3), and not
the library's own memory. And there is no system call, see `AssumedAt`. -/
/-- `xs` stands in memory from `p` on, readable, and outside the callee's stack. -/
structure Area (room : Nat) (v : State) (p : BitVec 64) (xs : List (BitVec 8)) : Prop where
  low : p.toNat + xs.length ≤ 2^55
  read : ∀ i (h : i < xs.length), ReadOK v (memory v) (p + BitVec.ofNat 64 i) 1 xs[i]
  clear : ∀ i < xs.length, ¬ Stack room v (p + BitVec.ofNat 64 i)

/-- The callee may write the `n` bytes from `p` on. They lie outside its stack. -/
structure Space (room : Nat) (E : Env) (v : State) (p : BitVec 64) (n : Nat) : Prop where
  low : p.toNat + n ≤ 2^55
  write : ∀ i < n, WriteNormalOK E v (p + BitVec.ofNat 64 i) 1
  clear : ∀ i < n, ¬ Stack room v (p + BitVec.ofNat 64 i)

/-- What the caller of `memcpy` owes. `apart`: the two areas share no byte. -/
structure MemcpyOwes (room : Nat) (E : Env) (v : State) : Prop where
  source : ∃ xs, Area room v v.regs.gpr[1] xs ∧ xs.length = v.regs.gpr[2].toNat
  dest : Space room E v v.regs.gpr[0] v.regs.gpr[2].toNat
  apart : ∀ i < v.regs.gpr[2].toNat, ∀ j < v.regs.gpr[2].toNat, v.regs.gpr[0] + BitVec.ofNat 64 i ≠ v.regs.gpr[1] + BitVec.ofNat 64 j

/-- `memcpy(dst, src, n)`: the `n` bytes at `dst` are those that stood at `src`, x0 = dst, and no other byte changes. -/
def memcpy : Contract where
  Owes := MemcpyOwes
  Changes v := InFootX v.regs.gpr[0] v.regs.gpr[2].toNat
  Gives v t := t.regs.gpr[0] = v.regs.gpr[0] ∧
    ∀ i < v.regs.gpr[2].toNat, memory t (v.regs.gpr[0] + BitVec.ofNat 64 i) = memory v (v.regs.gpr[1] + BitVec.ofNat 64 i)

/-- `memset(dst, c, n)`: each of the `n` bytes is the lowest byte of `c`, x0 = dst, and no other byte changes. -/
def memset : Contract where
  Owes room E v := Space room E v v.regs.gpr[0] v.regs.gpr[2].toNat
  Changes v := InFootX v.regs.gpr[0] v.regs.gpr[2].toNat
  Gives v t := t.regs.gpr[0] = v.regs.gpr[0] ∧
    ∀ i < v.regs.gpr[2].toNat, memory t (v.regs.gpr[0] + BitVec.ofNat 64 i) = some (v.regs.gpr[1].setWidth 8)

/-- An `int` that tells the order of `xs` and `ys` by its SIGN alone; C promises no more. Bytes count from 0 to 255. Only the lower 32 bits of x0 count. -/
structure Order (t : State) (xs ys : List (BitVec 8)) : Prop where
  equal : (t.regs.gpr[0].setWidth 32).toInt = 0 ↔ xs = ys
  less : (t.regs.gpr[0].setWidth 32).toInt < 0 ↔ List.Lex (fun a b => a.toNat < b.toNat) xs ys

/-- `memcmp(a, b, n)`: the sign tells the order of the two areas, and no byte changes. -/
def memcmp : Contract where
  Owes room _ v := ∃ xs ys, Area room v v.regs.gpr[0] xs ∧ Area room v v.regs.gpr[1] ys ∧ xs.length = v.regs.gpr[2].toNat ∧ ys.length = v.regs.gpr[2].toNat
  Changes _ _ := False
  Gives v t := ∀ xs ys, Area 0 v v.regs.gpr[0] xs → Area 0 v v.regs.gpr[1] ys →
    xs.length = v.regs.gpr[2].toNat → ys.length = v.regs.gpr[2].toNat → Order t xs ys

/-! ## The end of the caller -/
/-- A run in pieces. `own`: a certified run with its record, as in every claim. `far`: one call of a function in `library`, from the BL to its first return
behind this BL. Of the call only the two ends are known. `top` is the stack pointer at the entry of the caller; each call begins below it.
This describes the way; what is assumed stands in the premise `AssumedAt` alone. -/
inductive Mixed (plan : AccessPlan) (E : Env) (scope : BitVec 64 → Prop) (library : List (BitVec 64)) (top : BitVec 64) : Nat → State → State → Prop
  | nil (s : State) : Mixed plan E scope library top 0 s s
  | own {n m : Nat} {s t u : State} : Run E n s t → Recorded plan E scope n s t → Mixed plan E scope library top m t u →
      Mixed plan E scope library top (n + m) s u
  | far {n m : Nat} {target : BitVec 64} {s v t u : State} : target ∈ library → Calls E target s v → Recorded plan E scope 1 s v →
      v.regs.SP_EL0.toNat < top.toNat → Returned v.regs.gpr[30] v.regs.SP_EL0 t → Way (Until E v) n v t → LowFloats v t →
      Mixed plan E scope library top m t u → Mixed plan E scope library top (1 + n + m) s u

end CertiFFI.Card.Entry.CallSafety.Claim.Library
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle

/-- Without library functions exactly `Ended`. With one, the function returns after a run in pieces. Its number of steps is not known, so `some` is not allowed.
Not said, unlike in `Ended`: V0 to V7, V16 to V31, the upper halves of V8 to V15, FPCR, FPSR, DIT, SSBS, the thread pointers, and which bytes the library
function reads. The pieces `far` have no record, so of memory only `Done` speaks for the whole run: a claim must say itself which bytes stay the same. No statement about constant time
follows from this end. -/
def EndedLibrary (library : List (BitVec 64)) (steps : Option Nat) (plan : AccessPlan) (E : Env) (s : State) (scope : BitVec 64 → Prop)
    (Done : State → Prop) : Prop :=
  match library, steps with
  | [], steps => Ended steps plan E s scope Done
  | _ :: _, some _ => False
  | f :: fs, none => E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
      ∃ n t, Library.Mixed plan E scope (f :: fs) s.regs.SP_EL0 n s t ∧ t.regs._PC = E.ret ∧ Library.LowFloats s t ∧ Done t

end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
