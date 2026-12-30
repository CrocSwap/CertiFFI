# Functions with the stack guard, by hand

Many Linux distributions compile C with `-fstack-protector-strong`. A function with an array on its stack then does two more things:
- At its start it copies a secret number, the **guard**, into its stack.
- Before it returns, it compares the copy with the guard. If they differ, it calls `__stack_chk_fail`, which stops the program.

You see it in the listing: a call of `__stack_chk_fail`, and loads from an address that no argument gives. This page is for such a function if it takes numbers in registers, returns a number, calls nothing else, and touches no data but its own stack. The claim text is `Claim.Guarded`, in `CertiFFI/Card/Entry/CallSafety/Guarded.lean`.

**This claim is only for programs linked with `-static -no-pie`.** Programs that Ubuntu's gcc builds by default are loaded at another address on each start. This claim doesn't cover them. The joint claim has a place for the guard in both kinds of program, see [below](#with-the-joint-claim).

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
> - `bytesum` gives the result of your model. The result does not depend on the guard.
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

## With the joint claim

If the function also reads memory of its caller, calls other functions or needs anything else that `Claim.Guarded` has no place for, use the [joint claim](joint-claim.md). Its header names the slot: `guard := some 0x1008fc58`. Give `--never __stack_chk_fail` to `paths` and `check`, and `--joint` to `check`.

In a program linked with `-static -no-pie`, `check` finds the slot in the program file by itself and compares it with your header. It must be clear which place it is, so the file needs all of this:
- its table of symbols (no `strip`), with exactly one variable `__stack_chk_guard` of 8 bytes;
- exactly one place with the address of this variable, and the code loads the address from there. With `-fno-pie` gcc takes the address without such a place. That is refused;
- the place lies in the part of the file that is closed for writing after the start (RELRO), and no relocation changes it.

Refused, too: a program with fixed addresses that uses shared libraries, and a statement whose `--variable`, `--constant` or compared code shares a byte with the slot or with the guard.

`check` then says what nobody has proved: that the file holds the address of the guard there and the start code leaves it as it is.

A finished proof of `Claim.Guarded` can be used again. Two theorems of the library, `WorksGuarded.ofGuarded` and `Joint.ofGuarded`, make the joint claim of it. For `bytesum` the certificate is [here](../../tools/open_door/testdata/stack_guard/bytesum_fixed/Example.lean); it needs the `Proof.lean` of the example with its last theorem renamed from `result` to `guarded`.

## A wrong program that the guard misses

`bytefar` is a program of our own, made wrong on purpose. It is the machine code of `bytesum` with one number changed: the first loop makes one round more and writes one byte past the array. There is a theorem about it in [bytefar/False.lean](examples/bytefar/False.lean).

**In a program of our own, made wrong on purpose, one byte is written past an array. In our runs it ends with the right result, and the stack guard reports nothing. Lean proves that our claim is false for this program: the claim has to hold for every value of the guard, not only for those that Linux chooses.**

**Why the guard misses it.** gcc puts the copy of the guard directly behind the array, so the stray byte lands in the copy. After 8 shifts x is 0, so that byte is 0. The lowest byte of the guard is 0 on Linux. So the copy does not change, and the check at the end of the function finds nothing. In our runs (gcc 13.3.0) the function returned the right number 200 times out of 200 for x = 1, and 200 times out of 200 for x = 0x0807060504030201. Control: the same machine code, changed so that the stray byte is not 0, stops with "stack smashing detected".

**What Lean proves.** `claim_false`: `Claim.Guarded`, with the same registers, stack and slot as for `bytesum`, is false for `bytefar`, whatever number of steps and whatever result one writes into it. `reached`: for every guard whose lowest byte is not 0, and every x, the run comes to the call of `__stack_chk_fail`. The row in bold above is where the proof of `bytesum` cannot be used: it needs i < 8, and here there is a round i = 8.

**What must be said with it:**
- The proof finds this mistake because it covers every value of the guard, also those that Linux does not choose. A statement only about guards whose lowest byte is 0 would hold for the wrong program too, with its own number of instructions. (This is from reading the code. It is not proved.)
- It does **not** show that such a proof finds every write past an array. One inside the function's own 32 bytes of stack that touches neither the copy of the guard nor a number used later stays unseen. A write outside these 32 bytes the claim does not allow at all.
- If you write the same mistake in C (`i < 9` for `i < 8`), gcc prints a warning ("iteration 8 invokes undefined behavior"), because it can see the bound. So this is not a mistake that only a proof can find.
- The claim allows the function only its own instructions. What the code of that call would do is not asked.
- It says nothing about stack guards in general, and nothing about how often such mistakes happen.
- `bytesum`, the right program, is proved by hand. It is not certified by the tool.

**To check it yourself,** in the folder of guard.c:

```
gcc -O2 -fstack-protector-strong -S guard.c -o bytefar.s
sed -i -e '0,/cmp\tx1, 9/s//cmp\tx1, 10/' -e 's/bytesum/bytefar/g' bytefar.s      # the first of the two compares, and the name
gcc -static -no-pie -Wl,-Ttext-segment=0x10000000 bytefar.s -o bytefar.elf
```

Then run `listing`, and `paths` with `--never __stack_chk_fail --cut 10 --cut 18 --cut 30`, both with `--function bytefar`. The third cut stands at the branch to the call, because here you show that it IS taken. Put `False.lean` beside `Paths.lean` and compile it (chapter 5 of the [handbook](README.md)). `check` is not for this file: it wants a `result` and an example state. `False.lean` has its example state in section 6.

## Not supported

A function that also reads or writes memory of its caller, calls other functions, or returns nothing: `Claim.Guarded` has no place for it. Use the [joint claim](#with-the-joint-claim). The tool itself still refuses functions with the guard.
