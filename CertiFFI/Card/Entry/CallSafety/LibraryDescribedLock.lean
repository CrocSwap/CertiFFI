/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
/-! Descriptions of `clock_gettime`, `pthread_mutex_lock` and `pthread_mutex_unlock`, and one lemma about a lock. They were read against the machine code of one library: glibc 2.39 of Ubuntu for AArch64.
A theorem that uses them is CONDITIONAL: nothing here says that a real library keeps them. All three: `outside := .system .none`, `keeps := []`; `room` is the author's number. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Library.C
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false

/-- Seconds and nanoseconds. -/
abbrev Time : Type := BitVec 64 × BitVec 64
/-- `int clock_gettime(clockid_t clock, struct timespec *t)`, only with `clock` = 1 (CLOCK_MONOTONIC). `t` (x1) leads to 16 bytes: seconds at 0, nanoseconds at 8. They are only written, so nothing is asked of what stood there. They may be a local variable of the caller.
`errno` and the library's own memory may change. -/
def clockGettimeSays : Described :=
  { library := true, blocks := [⟨.reg 1, 16, 8, [⟨0, 8, 2, []⟩], .fill, false, false⟩], inputs := [⟨0, 0, 32, []⟩], answer := .bits 0 0 32, allowed := fun c _ => (c.x 0).setWidth 32 = 1#32 }
/-- 0, and the 16 bytes hold `now`; or -1, and they hold anything. A statement has to hold for EVERY `now`.
A LIMIT THAT NO FIELD SAYS: `now` is ONE time for the whole call of the checked function. So this is right only for a function that asks this clock AT MOST ONCE in each call. With two calls it would claim that no time passes between them.
NOT SAID: that `now` is the time, that it never goes back, or that the nanoseconds are below 10^9. -/
def clockGettimeModel (now : Time) : clockGettimeSays.Model := fun _ _ out =>
  out.fresh = [] ∧ ((out.result = 0#32 ∧ out.left.blocks.1.1 = #v[now.1, now.2]) ∨ out.result = -1#32)

/-- The 48 bytes of glibc's `pthread_mutex_t` on AArch64 as twelve numbers of 32 bits. 0: the lock word; 1: count; 2: owner; 3: users; 4: kind; 5: spins; 6 to 11: list and padding. ONLY glibc: musl's lock is built differently. -/
abbrev Mutex : Type := Vector (BitVec 32) 12
def mutexBlock : Block := ⟨.reg 0, 48, 8, [⟨0, 4, 12, []⟩], .update, false, false⟩
/-- An ordinary lock: kind 0, made with NULL as attribute or with PTHREAD_MUTEX_INITIALIZER; and no owner stands in it while its lock word is 0. glibc itself keeps the second at all times, and stops the program where it is broken. -/
def Mutex.Ordinary (m : Mutex) : Prop := m[4] = 0#32 ∧ (m[0] = 0#32 → m[2] = 0#32)
/-- Nobody holds it. -/
def Mutex.Free (m : Mutex) : Prop := m[0] = 0#32 ∧ m[2] = 0#32
/-- The same lock with another lock word, owner and number of users. The other nine numbers are those of `m`. -/
def Mutex.now (m : Mutex) (word owner users : BitVec 32) : Mutex := ((m.set 0 word).set 2 owner).set 3 users

/-- `int pthread_mutex_lock(pthread_mutex_t *m)` of glibc, only for an ordinary lock. Another thread may hold it at the call. -/
def mutexLockSays : Described := { library := true, blocks := [mutexBlock], answer := .bits 0 0 32, allowed := fun _ m => Mutex.Ordinary m.blocks.1.1 }
/-- 0, and the lock is held: its lock word is not 0. If it was free at the call, it has one user more. Who stands there as owner is left open.
THREE LIMITS THAT NO FIELD SAYS. If the CALLING thread holds the lock already, it waits for itself: then this assumption is false, and a theorem that uses it says nothing about that call.
If another thread holds the lock, it is assumed that this thread gives it back while `pthread_mutex_lock` waits, and that no other thread changes other memory that the claim describes.
And between this call and the unlocking no other thread begins to wait: it would write into the lock word, and the claim knows no such change. NOT SAID: that the lock keeps other threads out. -/
def mutexLockModel : mutexLockSays.Model := fun _ m out => out.fresh = [] ∧ out.result = 0#32 ∧
  ∃ word owner users, word ≠ 0#32 ∧ (Mutex.Free m.blocks.1.1 → users = (m.blocks.1.1 : Mutex)[3] + 1#32) ∧ out.left.blocks.1.1 = Mutex.now m.blocks.1.1 word owner users

/-- `int pthread_mutex_unlock(pthread_mutex_t *m)` of glibc, only for an ordinary lock that is held. For this kind glibc doesn't look at the owner. -/
def mutexUnlockSays : Described := { library := true, blocks := [mutexBlock], answer := .bits 0 0 32, allowed := fun _ m => Mutex.Ordinary m.blocks.1.1 ∧ (m.blocks.1.1 : Mutex)[0] ≠ 0#32 }
/-- 0, and the lock is free: lock word and owner are 0, and it has one user less.
A LIMIT THAT NO FIELD SAYS: no other thread takes the lock between its release and the return of `pthread_mutex_unlock`. If one does, this assumption is false for that call. -/
def mutexUnlockModel : mutexUnlockSays.Model := fun _ m out => out.fresh = [] ∧ out.result = 0#32 ∧ out.left.blocks.1.1 = Mutex.now m.blocks.1.1 0#32 0#32 ((m.blocks.1.1 : Mutex)[3] - 1#32)

/-- To take a free lock and to give it back leaves all 48 bytes as they were. -/
theorem Mutex.back (m : Mutex) (word owner : BitVec 32) (free : Mutex.Free m) : Mutex.now (Mutex.now m word owner (m[3] + 1#32)) 0#32 0#32 ((Mutex.now m word owner (m[3] + 1#32))[3] - 1#32) = m := by
  obtain ⟨a, b⟩ := free
  apply Vector.ext
  intro i hi
  simp only [Mutex.now, Vector.getElem_set]
  repeat' split
  all_goals first | (subst_vars; simp_all [BitVec.add_sub_cancel]) | rfl
end CertiFFI.Card.Entry.CallSafety.Claim.Library.C
end
