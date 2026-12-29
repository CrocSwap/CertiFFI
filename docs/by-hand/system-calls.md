# A function that calls something with a system call, and `errno`

Many real functions call one that asks Linux for something, for example to write a file. Such a call can fail, and it says why in `errno`. This page shows how to state and check a function of this kind with `check --joint`. For the claim itself see [joint-claim.md](joint-claim.md).

**The result is always conditional.** You describe the called function yourself. Nobody has compared your description with its code or with Linux.

The example is `soft`, 18 instructions. Its program is [soft.c](examples/soft.c):

```c
int soft(int fd)
{
    int r = step(fd);          /* step makes a system call */
    if (r != 0 && *__errno_location() == 13) *__errno_location() = 1;
    return r;
}
```

`errno` in C is the same as `*__errno_location()`.

## Start

The commands run in the main folder of CertiFFI.

1. Build the program. `step` must stay a function of its own. In soft.c the line `__attribute__((noipa))` sees to that; without it gcc may put its code into `soft`.

```
gcc -O2 -fPIE -pie -Wl,-z,now -fno-stack-protector -mbranch-protection=none -o soft docs/by-hand/examples/soft.c
```

2. Write the listing and the step proofs. `paths` gets the names of the assumed functions, but not `--joint`; it takes a cut at each of their calls by itself.

```
python3 -B -m tools.open_door.listing --elf soft --function soft --out work
python3 -B -m tools.open_door.paths --elf soft --function soft --library __errno_location --assumed step --out work
```

3. Copy [soft/Proof.lean](examples/soft/Proof.lean) and [soft/Example.lean](examples/soft/Example.lean) to `work/OpenDoor/soft/`. If your gcc is the one of Ubuntu 24.04 (13.3.0), you can go to section 6 at once and check them as they are. Another gcc can give other addresses, and then the check refuses.

**All addresses below belong to this program.** For yours, `paths` prints where the assumed functions lie (`bl step, at 0x7f0 in the file`), and `objdump -d soft` shows the address of each `bl`.

## 1. Describe the called function

```lean
def stepping : Described := { library := true, errno := true, inputs := [⟨0, 0, 32, []⟩], answer := .bits 0 0 32, allowed := fun _ _ => True }
def step : Assumption := { entry := .at_ 0x7f0, room := 32, calls := [0x84c], outside := .system .none, says := .described stepping }
```

| Part | It says |
|---|---|
| `entry := .at_ 0x7f0` | where the function lies in the file |
| `inputs := [⟨0, 0, 32, []⟩]` | its argument: the lower 32 bits of x0, an `int`. The empty list sets no limit on the value |
| `answer := .bits 0 0 32` | its result: the lower 32 bits of x0 |
| `allowed := fun _ _ => True` | your own condition on the arguments. `True` asks nothing |
| `outside := .system .none` | this function may make system calls. Without the line it is assumed to make none |
| `library := true` | it may change the C library's own memory. With system calls this is required |
| `errno := true` | your description says what `errno` is after the call. Then the header of your own function needs `errno := true`, too |
| `calls` | the addresses of **all** calls of it in your function |
| `room` | the bytes below the stack pointer that it may change. You choose the number; a small one assumes more |

## 2. Say every answer that it can give

A description is a relation: it lists the answers that are possible, not one answer.

```lean
fun _ m out => out.fresh = [] ∧
  ((out.result = 0#32 ∧ out.left.errno = m.errno) ∨
   (out.result = -1#32 ∧ 1 ≤ BitVec.toNat (w := 32) out.left.errno ∧ BitVec.toNat (w := 32) out.left.errno ≤ 4095))
```

In words: it answers 0 and leaves `errno` alone, or it answers -1 and `errno` is from 1 to 4095.

- **Leave the failure in.** If you write down only the success, your theorem is silent about every call that fails.
- **"Leaves `errno` alone when it succeeds" is an assumption.** The C standard promises it for few functions. Look at the library that your program uses.
- **Name all memory that Linux writes**, for example the buffer of `read`. `check` can't see that something is missing there.
- **If you leave out `errno := true`**, `errno` may be anything after the call. You then can't prove that it is as before. We tried it with `soft`: the proof stops at the goal `afterwards = m.errno`.

## 3. Where `errno` lies

Compiled C asks `__errno_location()` for the address. This function has a contract in the library, so don't describe it yourself:

```lean
def location : Assumption := { entry := .at_ 0x7e0, room := 0, calls := [0x868, 0x878], says := .library .errnoLocation }
```

It is assumed to make no system call and to leave `errno` alone.

## 4. The model

With `listed := [0]` your statement also says which calls of function number 0 are made, with which arguments and in which order. The model first asks for a call, then goes on with the reply. `r.errno` is the value of `errno` when that call came back:

```lean
match c.replies with
| [] => .asks ...        -- first: one call step(fd)
| r :: _ => if r.x0.setWidth 32 = 0#32 then .returns ... else .returns ...
```

## 5. The proof

The proof goes along the ways that `paths` has printed, from call to call. The library file `JointSystemRules.lean` has a rule for each step. For a call, take the rule that fits the function that is **called**, not your own function:

| Step | Rule | In [soft/Proof.lean](examples/soft/Proof.lean) |
|---|---|---|
| the start | `heapRest_ends` | `works` |
| your own instructions up to the next call or the return | `heapRest_own` | `works`, `failure`, `tailPath` |
| a call of a described function that may make system calls | `heapRest_call_described` | `callStep` |
| a call of a function that makes none, here `__errno_location` | `heapRest_call_quiet` | `locate` |
| the return | `HeapRest.finish` | `finish` |

Two theorems show how `errno` goes through the proof: `beforeStep` says that your own instructions in front of the call have left it alone, `replyErr` that the model gets the value that stands in memory after the call.

## 6. Check it

```
python3 -B -m tools.open_door.check --elf soft --function soft --dir work --joint --library __errno_location --assumed step
```

The last line is `VERDICT: conditional`, the exit code 4.

## What to tell the person

First line: "CONDITIONAL on `step` and `__errno_location`: nobody has shown that they do what the theorem assumes." Then:

- what your description of `step` says, in plain words, with every answer that it allows;
- that `step` coming back at all is assumed: for a call that waits for ever the theorem says nothing;
- that nothing is shown about what Linux does with files, sockets, clocks or other processes, nor that the system call is made;
- what `errno` is at the end, for each result;
- that a signal handler or another thread that changes memory during the call is not covered.

## What does not work yet

- Functions that take memory away or protect it: `munmap`, `mprotect`. `check` refuses the names it knows.
- Functions that come back twice or somewhere else: `fork`, `longjmp`. One that never comes back, such as `exit`, can't be given with `--assumed`; `check` names the option to use.
- Interrupts in your own code: none is covered.
