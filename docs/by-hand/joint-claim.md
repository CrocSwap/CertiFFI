# One claim for several things at once: `check --joint`

Each claim text of [chapter 4](README.md#4-which-claim-text-fits) covers some things and not others. `CertifiedJoint` has a place for all of them, so that a function which needs several at once has a claim, too. **In this version only a small part of it is open:**

| Open | Not open yet, `check` refuses it and names it |
|---|---|
| a program with fixed addresses | a file that Linux loads at any address |
| at most one text: bytes that are only read and end at the first zero byte. The pointer may be NULL | arrays with a length, more than one text, structs, memory that the function writes |
| a whole number as the result, in one register | a floating-point result, a struct as the result |
| calls of `strlen` | all other functions of the C library, functions of your own program, tables, variables, the stack guard |

**The form may still grow.** What you prove with it today may have to be changed and compiled again with a later version.

If another claim text fits, take that one: more is tried with it. For memcpy, memset and memcmp see [chapter 13](README.md#13-a-call-of-memcpy-memset-or-memcmp-a-conditional-result).

The example is [text_size](examples/text_size): `return s ? strlen(s) + 1 : 0;`, 9 instructions.

## What the result says

*If* `strlen` does what its description says, *then*, for every call that meets the conditions, there is a run without interruption that returns with the result of your model. All memory below 2^55 is then as before, except the lent bytes below the stack pointer and the library's own memory. x19 to x30, the stack pointer and the lower halves of v8 to v15 are as before, too. Nothing is said about the other registers and the flags. It does not say that every run goes this way. The result is **conditional**. Say so in the first line to the person: "CONDITIONAL on strlen: nobody has shown that the strlen of this program does what the theorem assumes."

## What is assumed about `strlen`

Nobody has proved these points. If one of them is false in a call, the result says nothing about that call, and Lean can't notice it.

1. It returns the number of bytes before the first zero byte. This is assumed only for a text that can be read and ends with a zero byte.
2. It comes back, to the instruction behind the call.
3. It makes no system call. We have read this in the machine code of glibc 2.39 (Ubuntu 2.39-0ubuntu8.9). For another library or version somebody has to look again.
4. It changes at most `room` bytes below the stack pointer. You choose this number, and `check` prints it. A small number assumes more.
5. It keeps x19 to x29, the stack pointer, the lower halves of v8 to v15 and the page tables. About other registers nothing is assumed.
6. In memory it changes only its own stack and the library's own memory, such as `errno`. This is less than chapter 13 assumes: there these bytes stay the same.
7. At the address of the call really stands `strlen`. The name comes from the symbol table of the program file. If the program picks the code when it starts (IFUNC), the assumption covers whatever code it picks.

The C standard promises neither point 3 nor point 4. That your function passes a pointer that is not NULL, and a text that ends, is not assumed: you prove it.

## What the caller must supply

- The text can be read, with its zero byte, or the pointer is NULL, if your statement allows that.
- The text does not lie in the library's own memory. So nothing is said about a text such as the result of `strerror`, which the library may overwrite. The library's own memory also lies outside the stack bytes that you lend.
- Enough stack: the bytes of your function and `room` together. The text shares no byte with it.
- The stack pointer is a multiple of 16. The text ends at or below 2^55. The return address in x30 is below 2^55 and outside the code. The code is in memory as the file has it, and nobody else changes this memory during the call.
- Nothing interrupts the call, neither in your function nor in `strlen`: no interrupt, no page fault, no signal. The code of the library must be in memory already, too. No program can make sure of this: Linux alone can interrupt a program many times a second. A short call mostly gets through, one with a very long text does not.
- What your own condition asks for, if you set one (`allowed`). `check` prints it below the verdict, after `MAY LEAVE OUT INPUTS`, and compares it with nothing. It can leave out calls that the person cares about. Only a reader can judge whether it is fair: name it in your letter, and say why it is there.

## What the result does not say

- How often `strlen` is called, in which order and with which arguments. `check` prints a line about it.
- How many instructions or how much time the call takes.
- Which bytes `strlen` reads. That of glibc also reads a few bytes before or behind the text, always in a page that the text touches.
- That nothing of the text stays behind: copies can stay in the vector registers.
- That a real `strlen` behaves as described. The example shows only that the conditions on the caller can hold together and that there is room for the code of `strlen`. It does not show that code stands there in this call, or that the assumption holds in it.

## How the program must be linked

- With `-static`, or
- with fixed addresses and a shared C library: `-no-pie -Wl,-z,relro -Wl,-z,now`. Then the loader writes the address of `strlen` into a table when the program starts, and closes the table for writing. `check` says what is trusted in addition: that the loader puts the right address there. If another file takes over the name (`LD_PRELOAD`), other code runs, and the result is not about it. Without `-z now` the loader looks for the function at the first call, and `check` refuses the file.

The call must not be the last thing that the function does, as in `return strlen(s);`: the compiler often makes a plain jump of it, and `check` refuses that.

## The way

The program of the example is built as [library.c](examples/library.c) says. The commands below run in the main folder of CertiFFI: copy `text_size.elf` there, or give its whole path.

1. Files: `listing` as in [chapter 5](README.md#5-from-the-program-file-to-lean). For `paths` give a cut at each `bl strlen`, here instruction 3:

```
python3 -B -m tools.open_door.listing --elf text_size.elf --function text_size --out work
python3 -B -m tools.open_door.paths --elf text_size.elf --function text_size --cut 3 --out work
```

Both commands also print advice for the other claims. Here take the example and the check command of this page.

2. Statement: copy [text_size/Proof.lean](examples/text_size/Proof.lean) to `work/OpenDoor/text_size/Proof.lean` and change these parts.

| Part | In the example | It says |
|---|---|---|
| `strlen` | `{ entry := .at_ 0x10000100, room := 512, calls := [0x100000dc], says := .library .strlen }` | the address in the BL, the bytes of stack that you allow, the addresses of **all** calls, and what is assumed |
| `arrays` | `[⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩]` | a text whose address stands in x0. The model gets its bytes, **with the zero byte at the end** |
| `nullable` | `[0]` | text number 0 may be NULL. Then the model gets the empty list |
| `kept` | `18` | the first register that keeps its value; with `free18 := true`, x18 may change all the same |
| `answer` | `.bits 0 0 64` | the result: all 64 bits of x0. For an `int` write `.bits 0 0 32` |
| `value` | the length of the list | your model. In the example the zero byte counts, so no `+ 1` stands there |
| `allowed` | `fun _ _ => True` | your own condition on the call. `True` leaves nothing out |
| `stack`, `maxStack` | `fun _ _ => 528` and `528` | the stack: 16 bytes of `text_size` and 512 for `strlen` |

The addresses and the number of bytes on the stack stand in more places, also in the proof and in `Example.lean`. Change them everywhere. In `Example.lean`, `0x100000d0` and `0x100000f4` are the start and the end of the function, `9` is its number of instructions, and `7664` is 8192 minus the 528 bytes of stack.

3. Proof: `Rest.ends` at the start, `Rest.own` for your own instructions up to the BL, `Rest.strlen` (LibraryRest.lean) for the call, `Rest.own` again behind it, `Rest.finish` for the return. `text_lent` turns the text of your statement into the text that `Rest.strlen` asks for. If the result is an `int`, the end of the proof is no plain copy: it then speaks of `slice` in place of `reg`, and for an ADD of a number to a W register the library has `IsaWitness.Release.Export.KitL1.addSubImmU_val32`.
4. Example: one call in which everything holds together, as in [text_size/Example.lean](examples/text_size/Example.lean). It goes to `work/OpenDoor/text_size/Example.lean`.
5. Check:

```
python3 -B -m tools.open_door.check --elf text_size.elf --function text_size --dir work --joint --library strlen
```

The last line is `VERDICT: conditional`, the exit code 4. For a function without a call of `strlen` leave out `--library strlen`; the last line can then be `VERDICT: checked`. That is not a pass either.
