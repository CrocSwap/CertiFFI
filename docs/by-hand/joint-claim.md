# One claim for several things at once: `check --joint`

Most claims of this handbook cover one thing: a text, a table, a call. The joint claim, `Claim.Joint.CertifiedJoint`, has a place for each of them, so one statement can use several together. You fill in a header; what you leave out keeps its default value, and `check` refuses what is not open yet.

It is a proof by hand, never a pass. If the function calls code that nobody has proved, the last line is `VERDICT: conditional`; otherwise it can be `VERDICT: checked`.

## What you may state

Examples with small letters lie in the folder [examples](examples): copy them. The others are tests of the library, in `CertiFFI/Card/Tests/JointClaim`: they are there to read, not to copy, because `check` wants other names and folders.

| You need | In the header | Option of `listing`, `paths`, `check` | Finished example |
|---|---|---|---|
| texts, arrays, results in memory | `arrays`, `blocks` | | [text_size](examples/text_size) |
| a record that says itself how long it is, and may begin at any byte | `coded` | `--any-address N` for the function itself, `--any-address FUNCTION:N` for a called one | [LastPair](../../CertiFFI/Card/Tests/JointClaim/LastPair) |
| arrays of structs, with texts behind their fields | `structs` | | [SettingValue](../../CertiFFI/Card/Tests/JointClaim/SettingValue) |
| variables of the program | `vars` | `--variable` | no example yet |
| tables and texts of the program | `data` | `--constant` | [combine](examples/combine) (a table of bytes) |
| your own called functions, proved with their code | `reaches` | `--callee` | [LastPair](../../CertiFFI/Card/Tests/JointClaim/LastPair), or [CallOwn](../../CertiFFI/Card/Tests/JointClaim/CallOwn), which only calls |
| **a function that calls itself** | nothing of its own; `stack` counts all levels together | `--cut` for `paths` at the call and behind it, in the example `--cut 4 --cut 5` | [down](examples/down) |
| functions of the C library with a finished description | `assumed`, `.library` | `--library` | [text_size](examples/text_size) (`strlen`), [SameText](../../CertiFFI/Card/Tests/JointClaim/SameText) (`strcmp`), [HasChar](../../CertiFFI/Card/Tests/JointClaim/HasChar) (`strchr`), [LessBytes](../../CertiFFI/Card/Tests/JointClaim/LessBytes) (`memcmp`) |
| **other functions, described by you** | `assumed`, a description of your own | `--assumed` | [soft](examples/soft) (its `step`) |
| ... which read or change arrays, or return a `double` in v0 | `arrays`, `float := some 64` in the description; `vectors := .float ..` in your header | `--assumed` | [RecordNumber](../../CertiFFI/Card/Tests/JointClaim/RecordNumber) (`strtod`) |
| ... with a description from the library's reviewed list | import `CertiFFI.Card.Entry.CallSafety.LibraryDescribed`; `says := .described Library.C.strtodSays`, and beside it in `models` `Library.C.strtodModel f` | `--assumed` | [RecordNumber](../../CertiFFI/Card/Tests/JointClaim/RecordNumber) (`strtod`) |
| ... which make system calls | `outside := .system .none`, `library := true` | `--assumed` | [soft](examples/soft), see [system-calls.md](system-calls.md) |
| **`errno`** | `errno := true`, also in the description of each function that sets it | `--library __errno_location`, only if your code calls that function | [soft](examples/soft), see [system-calls.md](system-calls.md) |
| **an end that is no return**, such as a call of `exit` | `exits` | `--exit`, only with fixed addresses | [LeaveCall](../../CertiFFI/Card/Tests/JointClaim/LeaveCall) (a call), [LeaveJump](../../CertiFFI/Card/Tests/JointClaim/LeaveJump) (a jump), [LeaveOuter](../../CertiFFI/Card/Tests/JointClaim/LeaveOuter) (a called function leaves for good) |
| **a block that the caller hands over, and `free`** | `handed := handedAt header [(place, size), ...]`; `gone` in the end of `value` names the blocks that are given back | `--library free`; a shared file must be linked with `-z now` | [drop_pair](examples/drop_pair); [DropPairStub](../../CertiFFI/Card/Tests/JointClaim/DropPairStub) (a shared file), [DropPairJump](../../CertiFFI/Card/Tests/JointClaim/DropPairJump) (a shared file, and the last call is a jump), [Drop](../../CertiFFI/Card/Tests/JointClaim/Drop) (through a pointer) |
| ... whose start or size the function works out from numbers in memory, or blocks behind an array of structs | `handed := handedFrom header [entry, ...]`, see [below](#blocks-that-a-number-or-an-array-names) | as for `free`; no `--library` if the function that takes the block back is called through a pointer | no example yet |
| **new memory from `malloc` or `calloc`** | `assumed`, `outside := .system (.gives (.reg 0))`, for `calloc` `.gives (.times 0 1)`; in the model `fresh` | `--library malloc`, `--library calloc` | [copy_text](examples/copy_text) |
| **a pointer from the caller to a function of the same file** | `points`, `lands` | `--callee` for that function, only in `check` | [given](examples/given) |
| a jump through a register into the function itself, as gcc makes it for a `switch` | `lands` | `--constant NAME=ADDRESS:LENGTH` for the table, here `tab=0x56c:6`, in all three commands. `paths` reads the landing places from it and prints them. If it can't, `--cut` at each of them | [combine](examples/combine) |
| a pointer to a function that nobody has proved | `assumed`, behind a pointer | none; `check` reads the jumps by itself | [keep](examples/keep) (a call), [ask](examples/ask) (a jump at the end), both with doubles; [Drop](../../CertiFFI/Card/Tests/JointClaim/Drop) |
| a stack guard | `guard` | `--never __stack_chk_fail` | no example yet |
| a function that signs its return address, as in the packages of Ubuntu | `signs := true` | | no example yet in this claim; see [unset](examples/unset) |
| a file that Linux loads at any address | `code` by distance | | [given](examples/given), [down](examples/down), [LastPair](../../CertiFFI/Card/Tests/JointClaim/LastPair), [RecordNumber](../../CertiFFI/Card/Tests/JointClaim/RecordNumber) |

The end of an array of structs (`.endsAt`): `(x2 + 16)` on the page of `check` means this number itself; what stands in memory there is written `[x2 + 16]`.

Two functions that call each other: `check` takes them with `--callee`, but no real proof has gone through yet. `paths` does not take `--callee` there; write the steps of each function by itself.

### Blocks that a number or an array names

Many programs don't keep the size of a block, or the pointer to its start. They work it out: the block begins `8 * n` bytes before the pointer, or it has `24 * 2^n` bytes, with `n` in a struct. For them there is `handedFrom` in place of `handedAt`; import `CertiFFI.Card.Entry.CallSafety.JointHandedFrom`. Its list has four kinds of entries:

| Entry | The block |
|---|---|
| `.at_ place size` | as in `handedAt`: it begins where the pointer at `place` leads |
| `.computed { pointer, before, size, only }` | it begins `before` bytes before that address and has at least `size` bytes. Each of these two is an amount: `fixed`, plus `each := some (k, .field f)` for `k` times the number in `f`, or `some (k, .twoTo f)` for `k * 2^f`, plus the bytes in `more` whose condition is met. It is handed over only if every condition in `only` is met. If the pointer is NULL, or a struct with one of the numbers isn't there, no block is handed over |
| `.array ⟨i⟩` | array number `i` in `structs` is itself a block, with at least its own bytes. Not for an array that ends at an end entry (`.until`) |
| `.each ⟨i, offset⟩` | in each struct of array `i`, the pointer at byte `offset`. Nothing is said about the size of these blocks |

A number `f` is `⟨struct, offset, size⟩`: an unsigned number that is a part of its own in one of the `blocks` of your header, with the use `.read` or `.update`. `.twoTo` takes only a number of one byte. There are two conditions: `.clear f b`, bit `b` of the number is 0, and `.above f c`, the number is larger than `c`. All numbers and pointers are those at the START of the call.

For each entry that is not `.at_`, `check` asks for one theorem more in `Example.lean`: `Example.hands_0` for the first entry of the list, `Example.hands_1` for the second, and so on. It shows one call in which this entry really names a block; one proof may serve for several entries (`Example.shows`). Without it the result would also hold if that block were never there. If one is missing, `check` prints the exact line that you have to prove.

There is no finished example yet, but a whole proof with `.at_` and `.computed` has gone through `check`. For `.array` and `.each` nobody has done that yet, as far as we know.

## What is still refused

- `realloc` and every other function that hands out a new block, except `malloc` and `calloc`. Together with these two: `exits`, a list of the calls (`listed`), and a second function that takes blocks back, unless it is `free` of the C library. And a function that always calls another one with system calls before its first `malloc`, or a `calloc` after a `malloc`: the extra example that `check` asks for (last section of this page) can't be shown for it.
- Registers that an assumed function keeps beyond the usual ones (`keeps`), and a function of your own description that hands out new memory.
- Lists linked by pointers inside this claim. For them see [lists.md](lists.md).
- Blocks that hang on such a list (`.node` in `handedFrom`), and a search in a list of blocks.
- `exits` in a file that can be loaded at any address, and a stack guard in a file with fixed addresses.
- A jump through a register into compared code, if the file is built for BTI.
- Functions that no description fits: those that come back twice (`fork`, `setjmp`), start a thread, or change which memory the program has (`mmap`, `munmap`).
- For a described function: an array that it changes and whose length stands in memory (`.upTo`, `.stored`, `.computed` with `.stored`), where the function might overwrite it, or hangs on a second pointer (`.endAt`), a table at any address (`.anywhere`), and memory that it leaves in an unknown state (`.scratch`). Of results in floating point only a `double` is open. A description of your own also can't have an argument in a floating-point register, a text that may be NULL (`nullable`), or a record that tells its own length (`coded`). It may name a variable of the program (`vars`), if the header has the same one, with the same name, address, size and fields; it may change it only if the header says so, too.
- `lands` together with a described function that makes system calls. And a statement with `lands` or `exits` can't name the number of instructions (`steps`).

`check` names the piece that it refuses. For a function that never comes back it tells you to use `--never` or `--exit`.

## What the result says

This is for a run that returns. Other ends (`exits`), last jumps and memory that was given back have their own lines below.

*If* every assumed function does what its description says, *then*, for every call that meets the conditions, there is a run without interruption that returns with the result of your model. All memory below 2^55 is then as before, except the lent bytes below the stack pointer, the memory that your statement names as written (what the called functions write must lie there, too), and the library's own memory if a function of a library is assumed. If an assumed function may make system calls, this is said only of memory that could be read at the call. x19 to x30, the stack pointer and the lower halves of v8 to v15 are as before, too. Nothing is said about the other registers and the flags. It does not say that every run goes this way. If anything is assumed about a function, the result is **conditional**. Say so in the first line to the person, for example: "CONDITIONAL on strlen: nobody has shown that the strlen of this program does what the theorem assumes."

## What a reader must believe, piece by piece

Copy these points into your letter if the piece is in your statement. `check` prints them, too.

- **Every assumed function:** that it does what the description says. Nobody has proved that, and if it is false for this program, Lean can't notice it.
- **A description of your own:** you wrote it, so a reader must compare it with the function. `check` refuses to assume "no system call" if a plain look at the code finds one. If it can't read all the code, it says so.
  - `check` names each block and each array of the description, with place and size, and says whether the function reads it (`.read`), reads and may change it (`.update`), or may write it, with nothing said of what stood there before (`.fill`). If a part of a changed block has a range of permitted values, `check` names that, too: it is assumed that the function leaves such a value there. `check` takes these words from your statement and can't compare them with the function.
  - With `.fill` nothing is known of what stood there before, so your model can't say that a byte stays as it was. A function may leave some bytes alone, as `snprintf` does behind the end of a short text. Then either your model leaves open what stands in them afterwards, or you use `.update`. With `.update` the proof must know at each call what stands there.
  - A function that keeps the pointer and uses that memory after it has returned, as `setvbuf` does with its buffer, can't be described with a changed array or block.
  - If your model gives one answer for the same arguments and contents, it is assumed that every call gives this one. A setting can break that: a program that calls `setlocale` can get another decimal point from `strtod`.
  - For `strtod`, `getpriority`, `setpriority`, `epoll_ctl`, `clock_gettime`, `pthread_mutex_lock` and `pthread_mutex_unlock` the library has a reviewed description. Those of the last three stand in `CertiFFI.Card.Entry.CallSafety.LibraryDescribedLock`; import it for them. `check` names it so only if the description and the model are the library's own constants, the function has that name, and `outside` is as the list says: `.quiet` for `strtod`, `.system .none` for all others. For `strtod`, `f` must be free: `Choice` or a part of it; it is assumed that the same text gives the same number during one call of your function, from its start to its end. For `clock_gettime`, the time `now` must be free in the same way: `Choice`, a part of it, or its seconds and nanoseconds as two parts of it, one directly behind the other. The code must have exactly one place that calls it. The description holds only if your function calls it at most once. `check` can't see whether that place lies in a loop: look yourself, and say it in your answer. The two descriptions of the lock are only for an ordinary lock of glibc, and other threads can break them: `check` prints how. If another thread is waiting for the lock, it can take it before `pthread_mutex_unlock` has come back; the result says nothing about such a call. Say this in your answer. A copy of the text, even without a change, is a description of your own. So is a description of a function whose code stands in your file itself, if Linux loads the file at any address; the only exceptions are `getpriority` and `setpriority` in one build of musl's libc.so, where two readers have read them (`READ_HERE` in tools/open_door/joint.py). Reviewed means that a second reader has read the description. Nobody has proved that the code keeps it, and `room` is still your number.
  - You choose how many bytes of stack the function may use. A small number assumes more.
  - A function of another library may change that library's own memory, such as `errno`, so it needs `library := true`. `check` refuses the opposite. The same field stands for memory that a function of your own program keeps for itself; `check` then prints a paragraph OWN MEMORY.
  - With a `double`, the register FPCR must be 0 at the call. Nobody has checked that, and `check` says so.
- **System calls:** you say in the description everything that the function and Linux may write; `check` can't see that something is missing there. It is assumed that the function comes back, that memory which could be used before can still be used, and that it hands out no memory. Nothing is shown about what Linux does with files, sockets, clocks or other processes. See [system-calls.md](system-calls.md).
- **`errno`:** what a function leaves in `errno` stands in its description, which you wrote. That it leaves `errno` alone when it succeeds is an assumption about this library; the C standard promises it for few functions.
- **`free`:** each pointer that is named and isn't NULL points to the start of a block that came from the allocator to which `free` belongs, that nobody has given back yet, and that has at least the size named. No block that is handed over reaches beyond address 2^55. No two of them hand over the same block. The heap is in order when the function is called: nobody has written past the end of a block before, or given one back twice. Each piece of memory that the statement describes lies wholly inside one of these blocks or outside of all of them, and the stack lies in none. `check` can't see where a pointer comes from. The statement says which blocks are gone, and nothing about their bytes; nobody may use them afterwards. It is assumed that `free` comes back, takes back exactly this block, does nothing with NULL, and changes no other memory of the program. With `--library free` the example shows only that the conditions can hold together, not a call in which `free` really gets a block.
- **Blocks from `handedFrom`:** everything that stands above under `free`, and more.
  - Each block begins where your entry says and has at least the bytes that it says, with the numbers that stand in memory at the start of the call. `check` prints this in words, with the place of each number. Compare it with the source: if the program's own calculation is another one, the proof fails or the result is about other calls.
  - If a condition in `only` isn't met, the statement counts no block there, and the function may not give one back. There may well be one in memory; the result doesn't say so.
  - A call in which `before` is not smaller than the pointer is not covered.
  - `.array`: also with 0 structs the address must be NULL or the start of a block. A call with 0 structs and any other address there is not covered.
  - `.each`: no two structs name the same block; NULL may stand there more than once. The function may not read or write such a block, because its size is not known.
  - The example shows only that there is a call with such a block, not that the function gives it back in that call.
- **`malloc` and `calloc`:** each call answers NULL, or it gives a block of at least the size asked for that nobody else uses. The block begins at a multiple of 16; for fewer than 16 bytes the C standard promises less. What stands in a block from `malloc` is unknown; one from `calloc` holds zeros. It is assumed that the heap is in order when the function is called, and that `malloc`, `calloc` and `free` belong to one allocator. **It is also assumed that the new memory is there at once.** Linux brings in most pages of new memory only when they are first touched. Such a call is not covered, and for new memory that is the usual case. At the end exactly those new blocks are left that `fresh` in the model names.
- **An end that is no return:** the result ends at the first instruction of that function. If the call goes through a stub, it ends in front of the stub and says nothing about where that leads. The statement tells the arguments that it gets, and the described memory; it says nothing about x19 to x30. That the function never comes back is not proved. `check` looks whether the file has the named function at this address, on a page that no other segment replaces; it compares nothing of its code. What your function wrote to its stack is still there.
- **A last jump into an assumed function** (`return f(x);`, which the compiler often makes a plain jump): the statement then doesn't say what x30 holds at the return, on any way. x19 to x29 are as before. In a shared file the jump goes into the stub of the function; `paths` and `check` take that, too. Not refused, but there is no example and nobody has tried it to the end: a CALLED function that ends with such a jump, and a function that ends so and has a stack guard or signs its return address.
- **A pointer into the same file:** the pointer holds the address of the named function at the call; for any other pointer the result says nothing. And the page where the jump lands is not guarded (BTI). `check` prints both conditions and names them in its first line. With such places the theorems about interrupted runs don't apply.
- **An assumed function behind a pointer:** the address must not lie in the compared code, neither in the function itself nor in a called function that is proved with it. For a call with such an address the result says nothing. `check` doesn't print this yet: say it in your answer.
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
- That a real `strlen` behaves as described. The example shows only that the conditions on the caller can hold together and that some instruction stands at the address of `strlen` in this call. It does not show that this is the code of `strlen`, or that the assumption holds in this call.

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
4. Example: one call in which everything holds together, as in [text_size/Example.lean](examples/text_size/Example.lean). For a program with fixed addresses every example must stand at load address 0, the first value in its proof (`refine ⟨0, ...`). It goes to `work/OpenDoor/text_size/Example.lean`.
5. Check:

```
python3 -B -m tools.open_door.check --elf text_size.elf --function text_size --dir work --joint --library strlen
```

The last line is `VERDICT: conditional`, the exit code 4. For a function without a call of `strlen` leave out `--library strlen`; the last line can then be `VERDICT: checked`. That is not a pass either.

## For your own function

- Start with the finished example that is nearest to your function, not with an empty file. If you need two pieces, take the example of the harder one and add the field of the other. `Example.lean` ends with `theorem Example.runs : <the same statement> := result`; `check` asks for it.
- If the function calls `malloc` or `calloc`, prove one more theorem in `Example.lean`, `Example.gives_malloc` or `Example.gives_calloc`: in one call the function really comes to its call of `malloc`, and a new block fits there. Without it the result would also hold for an allocator that always answers NULL. If it is missing, `check` prints the exact line that you have to prove.
- If your statement uses `handedFrom`, prove `Example.hands_0`, `Example.hands_1` and so on, as [above](#blocks-that-a-number-or-an-array-names).
- The page or the letter of the example shows which command takes which option. The names of the called functions must be the same for `paths` and `check`, unless the table or the line below it says otherwise; `--joint` is only for `check`, and `paths` names it in its last line when `check` needs it.
