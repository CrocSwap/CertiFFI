# Functions with the stack guard, by hand

Many Linux distributions compile C with `-fstack-protector-strong`. A function with an array on its stack then does two more things:
- At its start it copies a secret number, the **guard**, into its stack.
- Before it returns, it compares the copy with the guard. If they differ, it calls `__stack_chk_fail`, which stops the program.

You see it in the listing: a call of `__stack_chk_fail`, and loads from an address that no argument gives. This page is for such a function if it takes numbers in registers, returns a number, calls nothing else, and touches no data but its own stack. The claim text is `Claim.Guarded`, in `CertiFFI/Card/Entry/CallSafety/Guarded.lean`.

**Only for programs linked with `-static -no-pie`.** Programs that Ubuntu's gcc builds by default are loaded at another address on each start. They are not covered.

The example is [bytesum](examples/bytesum): one loop writes the 8 bytes of x into an array on the stack, a second loop adds them. The program is [guard.c](examples/guard.c).

## What you can tell the person

These are the words for `bytesum`. Change the name, the two addresses and, if it is another one, the section. Change nothing else.

> **Stack guard.** `bytesum` checks the stack guard before it returns.
>
> *Assumed at the call:*
> - The 8 bytes at 0x1008fc58 (section .got) hold 0x1008dd50, the address of `__stack_chk_guard`. These are the bytes in the program file.
> - The 8 bytes at 0x1008dd50 can be read. They may hold ANY value.
> - Nobody else changes these 16 bytes while `bytesum` runs (another thread, a signal handler). This is the same condition as for every other table that is read.
> - They lie apart from the stack of `bytesum` and from everything that it may write.
>
> *Proved, for every value of the guard and for every call that meets the conditions:*
> - `bytesum` gives the result of your model. The result and the fields of your structs do not depend on the guard.
> - When `bytesum` checks the guard, the copy on the stack still has the value of the guard, so the check succeeds and `__stack_chk_fail` is not called.
>
> *Not checked:*
> - that the guard is random or secret;
> - that no copy of it stays behind, in the stack or in a register. One does stay in the stack, below the caller's stack pointer.
> - This result says nothing about calls that are interrupted.

All other points of a letter (chapter 11 of the [handbook](README.md)) stay as they are. Above all: the theorem says that there is a run that returns, not that every run does. **There is no theorem about interrupted calls yet.**

## The statement

```lean
theorem result : Claim.Guarded 64 code 4 0 32 slot (fun _ => 118) (fun x => model (x 0))
```

In this order: the width of the result, the code, registers from x4 on are kept, the result is in x0, the function uses 32 bytes of stack, the slot, the number of instructions, the model. `x 0` is x0 at the start.

- `slot` is the place that holds the address of the guard. The code computes it, so with a wrong number the proof fails.
- The address of the guard itself is not in the statement. The theorem holds for every address, a multiple of 8, that the slot can hold, and for every value there. You need the number for the words above and for the example state. **Lean does not get it from the program file.** Look it up yourself, and say so in the letter:

```
aarch64-linux-gnu-objdump -d --disassemble=bytesum guard.elf    # adrp and ldr at the start: 0x1008f000 + 3160 = 0x1008fc58, the slot
aarch64-linux-gnu-readelf -x .got guard.elf                     # the 8 bytes at the slot, lowest byte first: 0x1008dd50
aarch64-linux-gnu-nm guard.elf | grep __stack_chk_guard         # the same address, by its name
```

- The model gets the registers and nothing else. So it cannot name the guard.
- Nothing is assumed about the code of `__stack_chk_fail`. If some input leads to the call, the statement is false and has no proof.
- It does **not** say that every write stays inside its array. A write past the array that touches neither the copy of the guard nor a number used later does not contradict it.

## The proof

```
python3 -B -m tools.open_door.paths --elf guard.elf --function bytesum --never __stack_chk_fail --cut 10 --cut 18 --out work
```

`--never` leaves out the way to the call. There is no theorem for that way. The condition `guardI` of the branch before it is where you show that no input goes there.

Before you start, draw the stack, counted from its lowest byte. For `bytesum`: 0 to 7 the array, 8 the copy of the guard, 16 x29, 24 x30.

| You need | You write |
|---|---|
| the slot, the guard, a place in the stack may be touched (`spanI`) | `StackGuard.spanSlot (by decide) (by decide)`, `StackGuard.spanGuard value eight` (both are premises of the statement), `StackGuard.spanStack` with the first part of `FrameSlots.grantAt` |
| the slot or the guard still holds its number after stores in the stack | `StackGuard.later` |
| the copy of the guard is in the stack after its store | `FrameSlots.storeWord` |
| **a later store leaves the copy as it was** | `FrameSlots.carry`: the store ends at or below the copy, or begins behind it |
| the same for an element of an array of bytes | `StackGuard.carry` |
| the branch to `__stack_chk_fail` is not taken | `StackGuard.passes`, with both numbers equal |

The row in bold is the heart of the proof. In a loop it needs the bound of the index: in `bytesum`, round i stores at byte i, and i < 8 puts it below the copy.

**The example state** needs numbers in the slot and in the guard too. Write their pages into `page` and `mappingFor`, as in [bytesum/Example.lean](examples/bytesum/Example.lean).

## Not supported

A function that also reads or writes memory of its caller, calls other functions, or returns nothing: there is no claim text with the guard for it yet. If you need one, see chapter 4. The tool itself still refuses functions with the guard.
