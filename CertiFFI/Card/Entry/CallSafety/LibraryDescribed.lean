/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
/-! Reviewed descriptions of C library functions that need more than a contract of LibraryC.lean, for example a double as result. Definitions only. A header names one with `says := .described Library.C.…Says`, and `models` names the model beside it.
A theorem that uses them is CONDITIONAL: nothing here says that a real library keeps them. `check` calls a description reviewed only if it is the constant of this file, with the model of this file. For `strtod` its `f` must be left free; the models of the others have nothing to choose: they are relations, and allow every answer that fits them. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Library.C
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false

/-- `double strtod(const char *text, char **end)`, only with `end` = NULL (x1 = 0). x0 leads to a text with a zero byte at its end, and the text is only read. The result is a double in d0. FPCR is 0 before and after, so the rounding mode is the usual one.
`errno` and the library's own memory may change. WHICH number comes back is not said: see `strtodAnswer`. Reviewed only for an assumption with `outside := .quiet` (no system call) and `keeps := []`; `room` is the author's number. -/
def strtodSays : Described :=
  { arrays := [⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩], inputs := [⟨1, 0, 64, []⟩], library := true, answer := .void, float := some 64, allowed := fun c _ => c.x 1 = 0#64 }
/-- `f`: whatever number the library finds for a text, the zero byte included. A statement has to hold for EVERY `f`.
A LIMIT THAT NO FIELD SAYS: during one call of the checked function, from its start to its end, the same text gives the same number. That is false if LC_NUMERIC changes in that time: by another thread, or by a function that is called between two calls of `strtod`. Another call of the checked function may have another `f`. -/
def strtodAnswer (f : List (BitVec (1 * 8)) → BitVec 64) (_ : Seen []) (m : Held [] strtodSays.arrays [] false []) : Gives .void (some 64) [] strtodSays.arrays [] :=
  ⟨(), f m.arrays.1, ⟨(), ((), ()), (), (), (), ()⟩, []⟩
/-- The model to write in `models`. -/
abbrev strtodModel (f : List (BitVec (1 * 8)) → BitVec 64) : strtodSays.Model := exactly (strtodAnswer f)

/-- `int getpriority(int which, id_t who)`, any arguments. It reads and writes no memory of the caller, but for `errno`, which is told before and after. -/
def getpriorityKeepsErrnoSays : Described := { library := true, errno := true, inputs := [⟨0, 0, 32, []⟩, ⟨1, 0, 32, []⟩], answer := .bits 0 0 32, allowed := fun _ _ => True }
/-- A number from -20 to 19, and `errno` is as it was; or the call failed: -1, and `errno` is an error number, 1 to 4095. NOT SAID: that the number is a nice value, whose, or that two calls answer the same.
TWO LIMITS THAT NO FIELD SAYS. That `errno` stays as it was after success is no promise of the C standard; it was read in the machine code of the files that `check` names. And it is false if a filter for system calls or a tracer
invents an answer that Linux itself never gives. Reviewed only for an assumption with `outside := .system .none` and `keeps := []`; `room` is the author's number. -/
def getpriorityKeepsErrnoModel : getpriorityKeepsErrnoSays.Model := fun _ m out =>
  out.fresh = [] ∧ ((-20 ≤ BitVec.toInt (n := 32) out.result ∧ BitVec.toInt (n := 32) out.result ≤ 19 ∧ out.left.errno = m.errno) ∨
    (out.result = -1#32 ∧ 1 ≤ BitVec.toNat (w := 32) out.left.errno ∧ BitVec.toNat (w := 32) out.left.errno ≤ 4095))

/-- `int setpriority(int which, id_t who, int prio)`, any arguments. It reads and writes no memory of the caller, but for `errno`, which is told before and after. -/
def setpriorityKeepsErrnoSays : Described := { library := true, errno := true, inputs := [⟨0, 0, 32, []⟩, ⟨1, 0, 32, []⟩, ⟨2, 0, 32, []⟩], answer := .bits 0 0 32, allowed := fun _ _ => True }
/-- 0, and `errno` is as it was; or -1, and `errno` is an error number, 1 to 4095. NOT SAID: that anything has changed after 0, or that nothing has changed after -1. Limits, `outside`, `keeps` and `room` as for `getpriorityKeepsErrnoModel`. -/
def setpriorityKeepsErrnoModel : setpriorityKeepsErrnoSays.Model := fun _ m out =>
  out.fresh = [] ∧ ((out.result = 0#32 ∧ out.left.errno = m.errno) ∨ (out.result = -1#32 ∧ 1 ≤ BitVec.toNat (w := 32) out.left.errno ∧ BitVec.toNat (w := 32) out.left.errno ≤ 4095))

/-- `int epoll_ctl(int epfd, int op, int fd, struct epoll_event *event)`. For AArch64: 16 bytes, `events` at 0 (4 bytes), `data` at 8 (8 bytes). It only reads them.
The struct must be there for EPOLL_CTL_DEL too, where Linux does not read it: the safe side. `errno` may be anything afterwards. -/
def epollCtlSays : Described := { library := true, blocks := [⟨.reg 3, 16, 8, [⟨0, 4, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩], inputs := [⟨0, 0, 32, []⟩, ⟨1, 0, 32, []⟩, ⟨2, 0, 32, []⟩], answer := .bits 0 0 32, allowed := fun _ _ => True }
/-- Any `int`. NOT SAID: what the answer means, or what is registered afterwards. `outside`, `keeps` and `room` as for `getpriorityKeepsErrnoModel`. -/
def epollCtlModel : epollCtlSays.Model := fun _ _ out => out.fresh = []

/-- `ssize_t write(int fd, const void *buf, size_t count)`, any descriptor and any number. x1 leads to `count` bytes, which it only reads. All of them must be there, also where Linux reads fewer or none: the safe side; with `count` 0 none.
`errno` may be anything afterwards. -/
def writeSays : Described := { library := true, arrays := [⟨1, .reg 1, .reg 2, .read⟩], inputs := [⟨0, 0, 32, []⟩], answer := .bits 0 0 64, allowed := fun _ _ => True }
/-- -1, or a number from 0 to `count`. NOT SAID: that everything is written if there is room (0 can come for any `count`), that a second call writes the rest, what stands in the file afterwards, or that nothing was written after -1.
THREE CONDITIONS THAT NO FIELD SAYS. The call must come back. It doesn't if a signal ends or stops the program (SIGPIPE when nobody reads the pipe or socket any more, also after a part was written; SIGXFSZ at the limit for file sizes), if the thread is cancelled in it, or if it waits for ever, as on a full pipe that nobody empties.
The descriptor in x0 does not lead back into the program's own memory: what is written changes no memory of the program, neither data nor code. It would, for example, with /proc/self/mem, or with a file, a memfd or a shared memory object that is mapped there. Nobody is reading the other end of a pipe or socket into that memory.
No filter for system calls, no tracer, no BPF program and no driver gives an answer above the number of bytes given, other than -1. Linux itself doesn't check this in one place for all files; one case is known, a BPF program that lengthens what is written to a file in /proc/sys.
`outside`, `keeps` and `room` as for `getpriorityKeepsErrnoModel`. -/
def writeModel : writeSays.Model := fun _ m out => out.fresh = [] ∧ (out.result = -1#64 ∨ BitVec.toNat (w := 64) out.result ≤ m.arrays.1.length)
end CertiFFI.Card.Entry.CallSafety.Claim.Library.C
end
