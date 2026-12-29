# Assumed functions: your function calls one that nobody has proved

You can write down what the called function does, and prove your function under this condition. **The result is CONDITIONAL: nobody has shown that the called function does this, and Lean can't notice if it doesn't. Then the result says nothing about your program.** Read what is written about the called function as carefully as the statement itself. If you can prove the called function, do that and write `calls` in place of `assumes`, see [memory.md](memory.md).

This page is for functions whose files `memory` writes. If you write the statement yourself (`Scalar`, `Calls` or `ArrayCalls`), take the way of [chapter 1](README.md).

## The steps

```c
struct count { uint32_t n, last, id; };
void zero_count(struct count *c);                          /* no proof */
void reset_count(struct count *c) { zero_count(c); }
```

Compile it with `gcc -O2 -fno-optimize-sibling-calls -static -no-pie`, and `zero_count` in a file of its own. Without the second option gcc ends `reset_count` with a jump into `zero_count` in place of a call, and this way doesn't fit.

**1. Describe both functions.** Use the same struct line. `zero.mem`:

```
struct Count size 12 align 4 [n : U32 @ 0, last : U32 @ 4, id : U32 @ 8]
memory (c : rwStruct Count @ x0) returns void
```

`reset.mem` has two words more. `stack 16`: your function uses 16 bytes of stack. `assumes zero_count`: this one has no proof.

```
struct Count size 12 align 4 [n : U32 @ 0, last : U32 @ 4, id : U32 @ 8]
memory (c : rwStruct Count @ x0) returns void stack 16 assumes zero_count
```

If the called function uses stack, write `stack N` into its description, too. Then N bytes below the stack pointer may be different when it returns.

**2. Write the file of the assumed function**, without the program file, for nothing is read from its code:

```
python3 -B -m tools.open_door.memory --function zero_count --memory zero.mem --out DIR --assumed
```

**3. Write its model** into `DIR/OpenDoor/zero_count/Model.lean`. This is the assumption. No tool can check it:

```lean
module
public import OpenDoor.zero_count.Memory
@[expose] public noncomputable section
namespace OpenDoor.zero_count
/-- Assumed: `n` and `last` are 0 afterwards, `id` stays. -/
def model : Mem → Mem := fun m => { m with c := { m.c with n := 0, last := 0 } }
end OpenDoor.zero_count
```

This file may import only `Memory.lean` of the same function, and hold only definitions and theorems. `check` refuses words that change how Lean reads a text or a number, such as `notation`, `instance` or an attribute.

**4. Now your function.** The call stands at instruction 2, so cut there:

```
python3 -B -m tools.open_door.listing --elf F --function reset_count --out DIR
python3 -B -m tools.open_door.paths  --elf F --function reset_count --cut 2 --out DIR
python3 -B -m tools.open_door.memory --elf F --function reset_count --memory reset.mem --out DIR
```

**5. Write `DIR/OpenDoor/reset_count/Proof.lean`.** The theorem is called `works` here, not `result`. Copy its statement from the output of the command. `callK` is the call at instruction K:

```lean
module
public import OpenDoor.reset_count.Memory
@[expose] public noncomputable section
namespace OpenDoor.reset_count
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory
def model : Mem → Mem := fun m => { m with c := { m.c with n := 0, last := 0 } }
theorem works : WorksWith [zero_count_] 0 [] code [] blocks arrays [] [] true 18 (.void) [] allowed (fun _ _ _ => 16) none (value model) :=
  prove fun c => way0 c (call2 c (way1 c rfl))
end OpenDoor.reset_count
```

**6. The certificate.** The same command as in 4 with `--example` writes `Example.lean`. It holds `result`, which joins `works` with one call that meets all other conditions.

**7. Check it:**

```
python3 -B -m tools.open_door.check --elf F --function reset_count --assumed zero_count --dir DIR
```

Name every function behind `assumes`, in this order. The exit code is 4, the verdict says CONDITIONAL and shows the model.

## What is assumed besides the model

- It comes back, in each call that your function really makes.
- It makes no system call.
- It keeps x19 to x29, the stack pointer and the lower halves of V8 to V15.
- It changes at most as many bytes below the stack pointer as its description says with `stack N`; without it, none.
- Outside its own stack it changes only what its description lets it write: no `errno`, no counter or cache of its own. Padding between the fields counts, too: it stays as it was.
- Its answer depends only on the arguments that its description names, and on the described contents.

Many real functions break one of these. `check` can't know that. `check` refuses if it sees in the code of the assumed function, or of one that it calls, a system instruction, an address of program data, a jump or call through a register, a vector register, a signed return address, or an instruction that the library doesn't know. If it doesn't refuse, it prints what else a plain look shows, for example more stack along the calls than the description allows. **If it finds nothing, that proves nothing.**

## What is proved about an assumption

For each single call that meets its conditions there are values of the registers and bytes of the memory that are as you wrote. So for a single call the description doesn't contradict itself. NOT proved: that a complete state of the machine with them exists, that a run gets there, and that one piece of code can do it for all calls.

Your theorem says less than one without an assumed function. NOT said: that X18, V0 to V7, V16 to V31, the upper halves of V8 to V15, FPCR, FPSR, DIT, SSBS and the thread pointers are as before, and which data the assumed functions read. If your function returns a double, a float or a vector, this statement says nothing about that value.

## What does not fit yet

An assumed function that has a name of your own (`from`, chapter 1) or gets an array, `requires` or `position` in its description, `calls` and `assumes` in one function, constants of the program file beside them, a jump into the assumed function as the last step, a function of the C library behind the loader's table, and a file that Linux loads at any address. The commands refuse these and say so. The joint claim takes some of them, see [joint-claim.md](joint-claim.md).

## What to tell the person, besides chapter 11

In the first line: CONDITIONAL, and on which function. Then its model in plain words, the six points above, and what the remark of `check` found. Never write "proved" about your function without this condition in the same sentence. If you assume several functions, one wrong assumption is enough: then the result says nothing.
