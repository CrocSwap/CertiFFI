# One claim for several things at once: `check --joint`

Most claims of this handbook cover one thing: a text, a table, a call. The joint claim, `Claim.Joint.CertifiedJoint`, has a place for each of them, so one statement can use several together. You fill in a header; what you leave out keeps its default value, and `check` refuses what is not open yet.

It is a proof by hand, never a pass. If the function calls code that nobody has proved, the last line is `VERDICT: conditional`; otherwise it can be `VERDICT: checked`.

## What you may state

Examples with small letters lie in the folder [examples](examples): copy them. The others are tests of the library, in `CertiFFI/Card/Tests/JointClaim`: they are there to read, not to copy, because `check` wants other names and folders.

| You need | In the header | Option of `listing`, `paths`, `check` | Finished example |
|---|---|---|---|
| texts, arrays, results in memory | `arrays`, `blocks` | | [text_size](examples/text_size) |
| a record that says itself how long it is, and may begin at any byte | `coded` | `--any-address N` for the function itself, `--any-address FUNCTION:N` for a called one | [LastPair](../../CertiFFI/Card/Tests/JointClaim/LastPair) |
| arrays of structs, with texts behind their fields | `structs` | | no example yet |
| variables of the program | `vars` | `--variable` | no example yet |
| tables and texts of the program | `data` | `--constant` | no example yet |
| your own called functions, proved with their code | `reaches` | `--callee` | [LastPair](../../CertiFFI/Card/Tests/JointClaim/LastPair), or [CallOwn](../../CertiFFI/Card/Tests/JointClaim/CallOwn), which only calls |
| **a function that calls itself** | nothing of its own; `stack` counts all levels together | `--cut` for `paths` at the call and behind it, in the example `--cut 4 --cut 5` | [down](examples/down) |
| functions of the C library with a finished description | `assumed`, `.library` | `--library` | [text_size](examples/text_size) (`strlen`), [SameText](../../CertiFFI/Card/Tests/JointClaim/SameText) (`strcmp`), [HasChar](../../CertiFFI/Card/Tests/JointClaim/HasChar) (`strchr`), [LessBytes](../../CertiFFI/Card/Tests/JointClaim/LessBytes) (`memcmp`) |
| **other functions, described by you** | `assumed`, a description of your own | `--assumed` | [soft](examples/soft) (its `step`) |
| ... which read arrays, or return a `double` in v0 | `arrays`, `float := some 64` in the description; `vectors := .float ..` in your header | `--assumed` | [RecordNumber](../../CertiFFI/Card/Tests/JointClaim/RecordNumber) (`strtod`) |
| ... which make system calls | `outside := .system .none`, `library := true` | `--assumed` | [soft](examples/soft), see [system-calls.md](system-calls.md) |
| **`errno`** | `errno := true`, also in the description of each function that sets it | `--library __errno_location`, only if your code calls that function | [soft](examples/soft), see [system-calls.md](system-calls.md) |
| **an end that is no return**, such as a call of `exit` | `exits` | `--exit`, only with fixed addresses | [LeaveCall](../../CertiFFI/Card/Tests/JointClaim/LeaveCall) (a call), [LeaveJump](../../CertiFFI/Card/Tests/JointClaim/LeaveJump) (a jump), [LeaveOuter](../../CertiFFI/Card/Tests/JointClaim/LeaveOuter) (a called function leaves for good) |
| **a block that the caller hands over, and `free`** | `handed := handedAt header [(place, size), ...]`; `gone` in the end of `value` names the blocks that are given back | `--library free`; a shared file must be linked with `-z now` and must call `free` with BL | [drop_pair](examples/drop_pair); [DropPairStub](../../CertiFFI/Card/Tests/JointClaim/DropPairStub) (a shared file), [Drop](../../CertiFFI/Card/Tests/JointClaim/Drop) (through a pointer) |
| **new memory from `malloc` or `calloc`** | `assumed`, `outside := .system (.gives (.reg 0))`, for `calloc` `.gives (.times 0 1)`; in the model `fresh` | `--library malloc`, `--library calloc` | [copy_text](examples/copy_text) |
| **a pointer from the caller to a function of the same file** | `points`, `lands` | `--callee` for that function, only in `check` | [given](examples/given) |
| a jump through a register into the function itself, as gcc makes it for a `switch` | `lands` | `--cut` for `paths` at each landing place | no example yet |
| a pointer to a function that nobody has proved | `assumed`, behind a pointer | none; `check` reads the jumps by itself | [Drop](../../CertiFFI/Card/Tests/JointClaim/Drop) |
| a stack guard | `guard` | `--never __stack_chk_fail` | no example yet |
| a function that signs its return address, as in the packages of Ubuntu | `signs := true` | | no example yet in this claim; see [unset](examples/unset) |
| a file that Linux loads at any address | `code` by distance | | [given](examples/given), [down](examples/down), [LastPair](../../CertiFFI/Card/Tests/JointClaim/LastPair), [RecordNumber](../../CertiFFI/Card/Tests/JointClaim/RecordNumber) |

The end of an array of structs (`.endsAt`): `(x2 + 16)` on the page of `check` means this number itself; what stands in memory there is written `[x2 + 16]`.

Two functions that call each other: `check` takes them with `--callee`, but no real proof has gone through yet. `paths` does not take `--callee` there; write the steps of each function by itself.

## What is still refused

- `realloc` and every other function that hands out a new block, except `malloc` and `calloc`. Together with these two: `exits`, a list of the calls (`listed`), and a second function that takes blocks back, unless it is `free` of the C library. And a function that always calls another one with system calls before its first `malloc`, or a `calloc` after a `malloc`: the extra example that `check` asks for (last section of this page) can't be shown for it.
- In a shared file, a function that ends with a jump into `free`, as gcc often makes it when `free(p);` is the last line. `-fno-optimize-sibling-calls` avoids that, but it gives another program: ask the person first.
- Registers that an assumed function keeps beyond the usual ones (`keeps`), and a function of your own description that hands out new memory.
- Lists linked by pointers inside this claim. For them see [lists.md](lists.md).
- `exits` in a file that can be loaded at any address, and a stack guard in a file with fixed addresses.
- A jump through a register into compared code, if the file is built for BTI.
- Functions that no description fits: those that come back twice (`fork`, `setjmp`), start a thread, or change which memory the program has (`mmap`, `munmap`).
- For a described function: an array that it changes. Arrays are only read there; what it changes stands in its `blocks`. Of results in floating point only a `double` is open. A description of your own also can't have an argument in a floating-point register, a text that may be NULL (`nullable`), a record that tells its own length (`coded`), or a variable of the program by name.
- `lands` together with a described function that makes system calls. And a statement with `lands` or `exits` can't name the number of instructions (`steps`).

`check` names the piece that it refuses. For a function that never comes back it tells you to use `--never` or `--exit`.

## What the result says

This is for a run that returns. Other ends (`exits`), last jumps and memory that was given back have their own lines below.

*If* every assumed function does what its description says, *then*, for every call that meets the conditions, there is a run without interruption that returns with the result of your model. All memory below 2^55 is then as before, except the lent bytes below the stack pointer, the memory that your statement names as written (what the called functions write must lie there, too), and the library's own memory if a function of a library is assumed. If an assumed function may make system calls, this is said only of memory that could be read at the call. x19 to x30, the stack pointer and the lower halves of v8 to v15 are as before, too. Nothing is said about the other registers and the flags. It does not say that every run goes this way. If anything is assumed about a function, the result is **conditional**. Say so in the first line to the person, for example: "CONDITIONAL on strlen: nobody has shown that the strlen of this program does what the theorem assumes."

## What a reader must believe, piece by piece

Copy these points into your letter if the piece is in your statement. `check` prints them, too.

- **Every assumed function:** that it does what the description says. Nobody has proved that, and if it is false for this program, Lean can't notice it.
- **A description of your own:** you wrote it, so a reader must compare it with the function. `check` refuses to assume "no system call" if a plain look at the code finds one. If it can't read all the code, it says so.
  - If your model gives one answer for the same arguments and contents, it is assumed that every call gives this one. A setting can break that: a program that calls `setlocale` can get another decimal point from `strtod`.
  - You choose how many bytes of stack the function may use. A small number assumes more.
  - A function of another library may change that library's own memory, such as `errno`, so it needs `library := true`. `check` refuses the opposite.
  - With a `double`, the register FPCR must be 0 at the call. Nobody has checked that, and `check` says so.
- **System calls:** you say in the description everything that the function and Linux may write; `check` can't see that something is missing there. It is assumed that the function comes back, that memory which could be used before can still be used, and that it hands out no memory. Nothing is shown about what Linux does with files, sockets, clocks or other processes. See [system-calls.md](system-calls.md).
- **`errno`:** what a function leaves in `errno` stands in its description, which you wrote. That it leaves `errno` alone when it succeeds is an assumption about this library; the C standard promises it for few functions.
- **`free`:** each pointer that is named and isn't NULL points to the start of a block that came from the allocator to which `free` belongs, that nobody has given back yet, and that has at least the size named. No two of them hand over the same block. The heap is in order when the function is called: nobody has written past the end of a block before, or given one back twice. Each piece of memory that the statement describes lies wholly inside one of these blocks or outside of all of them, and the stack lies in none. `check` can't see where a pointer comes from. The statement says which blocks are gone, and nothing about their bytes; nobody may use them afterwards. It is assumed that `free` comes back, takes back exactly this block, does nothing with NULL, and changes no other memory of the program. With `--library free` the example shows only that the conditions can hold together, not a call in which `free` really gets a block.
- **`malloc` and `calloc`:** each call answers NULL, or it gives a block of at least the size asked for that nobody else uses. The block begins at a multiple of 16; for fewer than 16 bytes the C standard promises less. What stands in a block from `malloc` is unknown; one from `calloc` holds zeros. It is assumed that the heap is in order when the function is called, and that `malloc`, `calloc` and `free` belong to one allocator. **It is also assumed that the new memory is there at once.** Linux brings in most pages of new memory only when they are first touched. Such a call is not covered, and for new memory that is the usual case. At the end exactly those new blocks are left that `fresh` in the model names.
- **An end that is no return:** the result ends at the first instruction of that function. If the call goes through a stub, it ends in front of the stub and says nothing about where that leads. The statement tells the arguments that it gets, and the described memory; it says nothing about x19 to x30. That the function never comes back is not proved. `check` looks whether the file has the named function at this address, on a page that no other segment replaces; it compares nothing of its code. What your function wrote to its stack is still there.
- **A last jump into an assumed function** (`return f(x);`, which the compiler often makes a plain jump): the statement then doesn't say what x30 holds at the return, on any way. x19 to x29 are as before.
- **A pointer into the same file:** the pointer holds the address of the named function at the call; for any other pointer the result says nothing. And the page where the jump lands is not guarded (BTI). `check` prints both conditions and names them in its first line. With such places the theorems about interrupted runs don't apply.
- **A file that Linux loads at any address:** Linux and the loader place the whole file moved by one distance, a multiple of 4,096, and write only to the places that the file names for this. The tool has read these places, and none of them is code. If Linux starts another loader, or if another file takes over the name of your function, a call can run other code, and the result is not about it. This is trusted, not proved.
- **A signed return address** (your function or one that it calls): the chip signs with the method QARMA3, not with QARMA5 or a method of its maker, and neither the system nor the firmware stops these instructions. All bits of the return address above the address space of the program are 0. If an assumed function may make system calls, it is also assumed that the program's key for signing is the same after the call. Read [Branch protection](../MATRIX.md#branch-protection).
- **Pointers that must not be NULL:** the statement covers only calls in which they are not NULL; that holds for pointers in memory, too, for example in a struct. `check` prints one line that names them. Say it in your answer.
- **Structs and arrays of structs:** you write the layout yourself: the size of a struct, and the place and size of each field. Nobody has compared it with the C type. Compare it yourself, and say it in your answer. For a struct in `blocks`, `check` prints no such sentence. If an array goes up to an end entry, the caller must have that entry there; it is not counted, and only its end field is read. If your statement takes a whole register as the number of structs, all 64 bits count: with a shorter C type, such as `int`, a caller may leave anything in the upper half, and then the statement says nothing about that call.
- **A function that calls itself:** this is no assumption; the caller must see to it. `stack` counts all levels together and may depend on an argument. `maxStack` is one fixed number, so the argument that sets the depth needs a limit in `inputs`. For arguments beyond the limit the result says nothing. The caller must have that much stack.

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

The points are written for `text_size`. With other pieces the lines above come in addition.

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
- A file that Linux loads at any address, such as a shared library, needs `-Wl,-z,relro,-z,now` for the same reason.

## The way, with the example `text_size`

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

## For your own function

- Start with the finished example that is nearest to your function, not with an empty file. If you need two pieces, take the example of the harder one and add the field of the other. `Example.lean` ends with `theorem Example.runs : <the same statement> := result`; `check` asks for it.
- If the function calls `malloc` or `calloc`, prove one more theorem in `Example.lean`, `Example.gives_malloc` or `Example.gives_calloc`: in one call the function really comes to its call of `malloc`, and a new block fits there. Without it the result would also hold for an allocator that always answers NULL. If it is missing, `check` prints the exact line that you have to prove.
- The page or the letter of the example shows which command takes which option. The names of the called functions must be the same for `paths` and `check`, unless the table or the line below it says otherwise; `--joint` is only for `check`, and `paths` names it in its last line when `check` needs it.
