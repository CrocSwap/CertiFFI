# One claim for several things at once: `check --joint`

Most claims of this handbook cover one thing: a text, a table, a call. The joint claim, `Claim.Joint.CertifiedJoint`, has a place for each of them, so one statement can use several together. You fill in a header; what you leave out keeps its default value, and `check` refuses what is not open yet.

It is a proof by hand, never a pass. If the function calls code that nobody has proved, the last line is `VERDICT: conditional`; otherwise it can be `VERDICT: checked`.

## When a symbol is missing

For a direct call to an unnamed function in this file, give `--assumed 'helper at 0x5a0'` to `listing`, `paths` and `check --joint`. Choose your own name and use the address in the file, without an end address. Write `entry := .at_ 0x5a0` and the call sites in the header. The address must be a multiple of four in code, outside linker stubs. If the file names the function, use its name. For a symbol such as `part.0`, give `--assumed 'part_0 from "part.0"'`. If two functions have that symbol, identify the one you mean with `--assumed 'part_0 from "part.0" at 0x5a0'`. The answer shows both names. With the address alone, a person chose the address and no symbol table confirms it. The result is conditional on the description. This check can't tell whether it is one of the functions that it refuses by name, such as `setjmp`. Without a size the tool can't look whether the function keeps extra registers that you name in `keeps`.

For an unnamed variable in a file that Linux can load at any address, give e.g. `--variable limit=ADDRESS:4` to the same three commands. Put the same name, address and byte count in `vars`. A person chose the address and size and no symbol table confirms them. They must fit in one `.data`, `.bss` or `.data.rel.ro` section, clear of code, constants and other variables. The loader may write addresses into the variable before the program starts, each one whole inside it: the claim holds for every content. In RELRO it can only be read. `check` refuses bytes that the loader may write while the program runs, and copies of another library's variable. If a symbol covers the bytes, give its name. A compiler often takes the address of a neighbour and adds a distance to it: then name both variables. Keep `NAME=ADDRESS` for choosing between symbols of the same name.

## What you may state

Examples with small letters lie in the folder [examples](examples): copy them. The others are tests of the library, in `CertiFFI/Card/Tests/JointClaim`: they are there to read, not to copy, because `check` wants other names and folders.

| You need | In the header | Option of `listing`, `paths`, `check` | Finished example |
|---|---|---|---|
| texts, arrays, results in memory | `arrays`, `blocks` | | [text_size](examples/text_size) |
| an array of which the function is not told the length, as in `p[i] = 0` | `.given` as the length in `arrays`, only with `.read` or `.update`. The statement holds for every length that `allowed` permits, so say there which elements must exist, such as `i < n` | | [swap_at](examples/swap_at) |
| an array of bytes that begins at a pointer plus a number from a struct, as in `v->base[v->begin + i]` | `.plus p q offset size` as the place in `arrays`, see [below](#an-array-that-begins-at-a-pointer-plus-a-number) | | [view_at](examples/view_at) |
| a record that says itself how long it is, and may begin at any byte | `coded` | `--any-address N` for the function itself, `--any-address FUNCTION:N` for a called one | [LastPair](../../CertiFFI/Card/Tests/JointClaim/LastPair) |
| such bytes right behind a struct, as the entries behind the head of a list | `.after p n` as the place in `coded`: `p` is the place of the struct in `blocks`, `n` its size in bytes. The struct must always be there (not one that may be NULL). Not in the description of an assumed function | as for `coded` | [CodedBehind](../../CertiFFI/Card/Tests/JointClaim/CodedBehind.lean) |
| a load of 2, 4 or 8 bytes at an address that may be no multiple of its size | `unalignedLoads` | `--any-address N` for the function itself, `--any-address FUNCTION:N` for a called one | [read6](examples/read6), with an index register [take4](examples/take4) |
| a store of 2, 4 or 8 bytes at such an address, as when the compiler clears two fields with one store | `unalignedStores` | the same | [clear2](examples/clear2), of 2 bytes [take4](examples/take4) |
| arrays of structs, with texts behind their fields | `structs` | | [SettingValue](../../CertiFFI/Card/Tests/JointClaim/SettingValue) |
| **one list linked by pointers** | `lists`: where the first pointer stands, at which byte of a node the pointer to the next one stands (`link`), and the node as in `blocks`. If the nodes also point back, `ListOrder.holds` in `allowed` says that these pointers are right (not that the list is sorted). A node that is given back: `handed := handedFrom header [.node ⟨0, 16, .reg 1⟩]`, the first node of list 0 whose 8 bytes at offset 16 equal x1 | `--library free`, if a node is given back and no function behind a pointer takes it | [has](examples/has), a list that is only read; [Forget](../../CertiFFI/Card/Tests/JointClaim/Forget) takes a node out and gives it back |
| variables of the program | `vars` | `--variable` | [cell](examples/cell) (one that the function only reads) |
| tables and texts of the program | `data` | `--constant` | [combine](examples/combine) (a table of bytes) |
| a variable or constant of this file whose name other files can see, so that the code finds it through the loader's table (`paths` says 'FROM THE LOADER: ... a variable of this file that others can see') | the place and the address, both as numbers of the file, in `links`; the variable itself in `vars`, or the constant in `data` | `--variable NAME`, or `--constant NAME`. CONDITIONAL, see [below](#names-that-another-file-can-take-over) |
| a function of this file whose name other files can see, so that the code calls it through the linker's stub: described by you | `assumed`, with the address of the STUB: `entry := .at_ 0x480` | `--assumed NAME`; see [below](#names-that-another-file-can-take-over). [Adds](../../CertiFFI/Card/Tests/JointClaim/Adds) shows the same with a hidden function; only this address differs |
| ... proved with its code | stub and function in `reaches`; the place and the function's address in `links`; the function's address in `lands` | `--callee 'NAME_stub at 0x510 to 0x520' --callee NAME`. CONDITIONAL, see [below](#names-that-another-file-can-take-over). [CallVisible](../../CertiFFI/Card/Tests/JointClaim/CallVisible) |
| your own called functions, proved with their code | `reaches` | `--callee` | [LastPair](../../CertiFFI/Card/Tests/JointClaim/LastPair), or [CallOwn](../../CertiFFI/Card/Tests/JointClaim/CallOwn), which only calls |
| **a function that calls itself** | nothing of its own; `stack` counts all levels together | `--cut` for `paths` at the call and behind it, in the example `--cut 4 --cut 5` | [down](examples/down) |
| functions of the C library with a finished description | `assumed`, `.library` | `--library` | [text_size](examples/text_size) (`strlen`), [SameText](../../CertiFFI/Card/Tests/JointClaim/SameText) (`strcmp`), [HasChar](../../CertiFFI/Card/Tests/JointClaim/HasChar) (`strchr`), [LessBytes](../../CertiFFI/Card/Tests/JointClaim/LessBytes) (`memcmp`) |
| **other functions, described by you** | `assumed`, a description of your own | `--assumed` | [soft](examples/soft) (its `step`) |
| ... which read or change arrays, or return a `double` in v0 | `arrays`, `float := some 64` in the description; `vectors := .float ..` in your header. If the length of an array comes from an argument, say so in `allowed` of the description, too, for example `fun c m => m.arrays.1.length = (c.x 1).toNat`, or let the model take the length from the array. The model must fit (`Fair`) for every array and every argument that `allowed` permits. Without such a condition it must fit also where x1 is another number than the length | `--assumed` | [RecordNumber](../../CertiFFI/Card/Tests/JointClaim/RecordNumber) (`strtod`) |
| ... with a description from the library's reviewed list | import `CertiFFI.Card.Entry.CallSafety.LibraryDescribed`; `says := .described Library.C.strtodSays`, and beside it in `models` `Library.C.strtodModel f` | `--assumed` | [RecordNumber](../../CertiFFI/Card/Tests/JointClaim/RecordNumber) (`strtod`), [session_end](examples/session_end) (`__explicit_bzero_chk`), [read_code](examples/read_code) (`__memcpy_chk`) |
| ... with one description for several proofs | a file `OpenDoor/Shared/NAME.lean`, see [below](#one-description-for-several-proofs) | `--assumed` | no example yet |
| ... which leave registers alone that the calling convention lets them change | `keeps := [2]` in the entry of `assumed` | `--assumed` | [priced](examples/priced) (its `rate`) |
| ... which make system calls | `outside := .system .none`, `library := true` | `--assumed` | [soft](examples/soft), see [system-calls.md](system-calls.md) |
| ... which may end the program instead of coming back, as `xmalloc` or `die_if(...)` | `mayEnd := true` in the description, for an allocator of the program's own `true` as the last word: `.allocator (.gives (.reg 0) (.every 16)) false true`; always with `outside := .system ...` | `--assumed` | [node_must](examples/node_must) |
| **a helper that replaces or gives back a block**, as `grow(&buffer, n)` or `drop(&buffer)` | `says := .dealing DESCRIPTION [place, ...]`, the places where a block may stand that it gives back; `outside := .system (.told [place, ...] 16)`; its model also says which new blocks there are and which are gone; see [below](#helpers-that-deal-with-blocks) | `--assumed` | [enlarge](examples/enlarge) |
| **a helper that shows you memory which was there before**, as `find(table, key)` | `says := .described DESCRIPTION`, `lends := [{ at_ := .result, size := 24, align := 8 }]`, and its number in `listed`; `value` reads it with `r.lent header 0 16 4`; see [below](#memory-that-a-helper-lends) | `--assumed` | [size_of](examples/size_of), [length_of](examples/length_of), [copy_size](examples/copy_size) |
| **`errno`** | `errno := true`, also in the description of each function that sets it | `--library __errno_location`, only if your code calls that function | [soft](examples/soft), see [system-calls.md](system-calls.md) |
| **an end that is no return**, such as a call of `exit` | `exits` | `--exit` | [LeaveCall](../../CertiFFI/Card/Tests/JointClaim/LeaveCall) (a call), [LeaveJump](../../CertiFFI/Card/Tests/JointClaim/LeaveJump) (a jump), [LeaveOuter](../../CertiFFI/Card/Tests/JointClaim/LeaveOuter) (a called function leaves for good) |
| **a function that never comes back** | `exits`, `answer := .void`, and `.never` in place of `.back` | `--exit` for each function that ends it | [LeaveNever](../../CertiFFI/Card/Tests/JointClaim/LeaveNever) (two calls; the second one is the last instruction), see [below](#a-function-that-never-comes-back) |
| **a block that the caller hands over, and `free`** | `handed := handedAt header [(place, size), ...]`; `gone` in the end of `value` names the blocks that are given back | `--library free`; a shared file linked without `-z now` needs `slots`, too | [drop_pair](examples/drop_pair); [DropPairStub](../../CertiFFI/Card/Tests/JointClaim/DropPairStub) (a shared file), [DropPairJump](../../CertiFFI/Card/Tests/JointClaim/DropPairJump) (a shared file, and the last call is a jump), [Drop](../../CertiFFI/Card/Tests/JointClaim/Drop) (through a pointer) |
| ... whose start or size the function works out from numbers in memory, or blocks behind an array of structs | `handed := handedFrom header [entry, ...]`, see [below](#blocks-that-a-number-or-an-array-names) | as for `free`; no `--library` if the function that takes the block back is called through a pointer | no example yet |
| **new memory from `malloc` or `calloc`** | `assumed`, `outside := .system (.gives (.reg 0))`, for `calloc` `.gives (.times 0 1)`; in the model `fresh` | `--library malloc`, `--library calloc` | [copy_text](examples/copy_text) |
| ... a block that `realloc` makes larger or smaller | `assumed`, `outside := .system (.moves 0 (.reg 1))`; the caller's block in `handed`; in the model the new block in `fresh` and the old one in `gone` | `--library realloc` | [more](examples/more) |
| ... the same with `reallocarray` | as for `realloc`, with `outside := .system (.moves 0 (.times 1 2))` | `--library reallocarray` | [more_array](examples/more_array) |
| ... which the program calls through a variable of its own, as in `do_malloc(n)` | the variable in `vars`, not written; `entry := .behindVar 0x3128`, the place of the 8 bytes; the place of the jump or call through the register in `calls` (`blr`), `jumps` (`br` as the last step of the function itself, as in `void drop(void *p) { do_free(p); }`) or `inner` (`br` in a function called on the way); the rest as for `malloc`, `calloc`, `free` | `--variable do_malloc`, no `--library` for it | [cell](examples/cell) (a call) |
| ... from an allocator of the program's own; one function that makes a block larger or smaller | `says := .library (.allocator (.gives ..) false)` or `(.moves ..)`, the same in `outside`; the caller's blocks in `handed`, those that are gone in `gone` | `--assumed` for a function that is called by its name; none behind a pointer | [resize](examples/resize) (three pointers in a struct) |
| **a function of another library, or one of this file that you describe and whose name other files can see, in a file linked without `-z now`** | `slots := [0x20000]`: the places in the loader's table that a first call fills | nothing more; `check` names the places | see [The loader at a first call](#the-loader-at-a-first-call) |
| **a pointer from the caller to a function of the same file** | `points`, `lands` | `--callee` for that function, only in `check` | [given](examples/given) |
| a jump through a register into the function itself, as gcc makes it for a `switch` | `lands` | `--constant NAME=ADDRESS:LENGTH` for the table, here `tab=0x56c:6`, in all three commands. `paths` reads the landing places from it and prints them. If it can't, `--cut` at each of them | [combine](examples/combine) |
| a pointer to a function that nobody has proved | `assumed`, behind a pointer | none; `check` reads the jumps by itself. `paths` says for each one where the address comes from, and what to write for `entry` | [keep](examples/keep) (a call), [ask](examples/ask) (a jump at the end), both with doubles; [Drop](../../CertiFFI/Card/Tests/JointClaim/Drop) |
| ... whose address stands in a variable of the program, as in `hook(x)` | the variable in `vars`, not written; `entry := .behindVar 0x20000`, the place of the 8 bytes; `says := .described ...`, your description | `--variable hook` | [Hook](../../CertiFFI/Card/Tests/JointClaim/Hook) |
| a stack guard | `guard` | `--never __stack_chk_fail` | [stack-guard.md](stack-guard.md#with-the-joint-claim) (fixed addresses) |
| a function that signs its return address, as in the packages of Ubuntu | `signs := true`; a constant table stands in `data`, a variable in `vars` | `--constant` and `--variable`, if there are any | [pick_next](examples/pick_next) (a table, a variable and a called function, at any load address) |
| a file that Linux loads at any address | `code` by distance | | [given](examples/given), [down](examples/down), [LastPair](../../CertiFFI/Card/Tests/JointClaim/LastPair), [RecordNumber](../../CertiFFI/Card/Tests/JointClaim/RecordNumber) |

`listing` takes no `--library`. Give it to `paths` and `check`.

In a file that can be loaded at any address your example must also show that no exit is the return address and that none lies in memory that the statement names, also not in memory that is only read. For fixed addresses this isn't asked.

### A function that never comes back

Some functions have no `ret`: each call ends in `exit`, `abort` or `__assert_fail`. Often the call of that function is the last instruction.

- Give each function that ends it with `--exit`, to `listing`, `paths` and `check`, and name them in `exits` in this order. For a function without a name in the file write `--exit 'NAME at 0xADDRESS'` with a name of your own. Then only your word says that it never comes back.
- Write `.never` in place of `.back`, and `answer := .void`: there is no result. `value` gives `.leaves` for every call: which exit, what stands in its arguments there, and the memory.
- In the certificate, `returns` has two parts: `value` never allows a return, and one example of a call that ends at an exit. `leaves` needs an example for each exit. An exit to which no call goes can't be named.
- **What you have then:** for every call that the statement covers there is a run without interruption from the first instruction to one of these exits, with the arguments and the memory that `value` names. In that run the function doesn't go on for ever before it gets there. If an assumed function may end the program itself (`mayEnd := true`), a run can also stop in a call of it, and the last sentence doesn't hold. **What stays assumed:** that `exit` itself does not come back. If it did, the statement would say nothing about what follows.
- If some calls come back and others don't, write `.back`, also if only one call comes back.
- A function that runs for ever, such as the main loop of a server, has no form in this claim. `paths` prints `NO END` for a place from which no way leads to an end. If some calls come to such a place, `allowed` must leave them out. A jump through a table (`switch`) counts as an end there: look yourself whether a loop round it can be left.

The end of an array of structs (`.endsAt`): `(x2 + 16)` on the page of `check` means this number itself; what stands in memory there is written `[x2 + 16]`.

Two functions that call each other: `check` takes them with `--callee`, but no real proof has gone through yet. `paths` does not take `--callee` there; write the steps of each function by itself.

### A function that can arrive at a trap

Compilers write `brk` for `__builtin_trap()` and for checks that failed. The statement may say of a call that it ARRIVES AT such an instruction. Example: [TrapNext](../../CertiFFI/Card/Tests/JointClaim/TrapNext).

- Give the number of the instruction with `--trap`, to `paths` and `check`. Name the place in `exits`, and the number of this exit in `traps`.
- `value` gives `.leaves` for a call that arrives there, and `.returns` for the others. Lean asks in the field `exact` for a proof that `value` allows only one of the two for each covered call. If it hangs on the answer of an assumed function, this function must stand in `listed`.
- `value` also says what then stands in the memory that the statement names. If you don't want to say it, put the number of the exit in `untold`; `check` then prints that it is not described.
- `returns` needs an example call that comes back, `leaves` one that arrives at the trap. If no covered call comes back, write `.never`.
- **What you have then:** the call gets to the `brk`, before it is carried out. What happens from there on is not part of the result. Linux normally ends the program.
- The exit code is 7, with or without assumptions, and the last line is `VERDICT: can arrive at a trap, checked` or `VERDICT: no covered call returns, checked`. It ends with `conditional` in place of `checked` if the statement rests on an assumption. It is not a pass. Without `--trap`, `paths` leaves the way to the `brk` out, and your statement must exclude these calls.
- Not yet: a `brk` in a called function; traps in a function that gets or gives back blocks; and a `brk` in a function that uses vector registers, itself or in a function that it calls. Lean then refuses the file of `paths` at `theorem keeps`.

### Blocks that a number or an array names

Many programs don't keep the size of a block, or the pointer to its start. They work it out: the block begins `8 * n` bytes before the pointer, or it has `24 * 2^n` bytes, with `n` in a struct. For them there is `handedFrom` in place of `handedAt`; import `CertiFFI.Card.Entry.CallSafety.JointHandedFrom`. Its list has five kinds of entries:

| Entry | The block |
|---|---|
| `.at_ place size` | as in `handedAt`: it begins where the pointer at `place` leads |
| `.computed { pointer, before, size, only }` | it begins `before` bytes before that address and has at least `size` bytes. Each of these two is an amount: `fixed`, plus `each := some (k, .field f)` for `k` times the number in `f`, or `some (k, .twoTo f)` for `k * 2^f`, plus the bytes in `more` whose condition is met. It is handed over only if every condition in `only` is met. If the pointer is NULL, or a struct with one of the numbers isn't there, no block is handed over |
| `.array ⟨i⟩` | array number `i` in `structs` is itself a block, with at least its own bytes. Not for an array that ends at an end entry (`.until`) |
| `.each ⟨i, offset⟩` | in each struct of array `i`, the pointer at byte `offset`. Nothing is said about the size of these blocks |
| `.node ⟨0, offset, place⟩` | the first node of the list in `lists` whose 8 bytes at byte `offset` equal the number at `place`, for example `.reg 1`, with all bytes of the node. If no node fits, or the number is 0, this entry names no block. Only one such entry, and beside it only `.at_` |

A number `f` is `⟨struct, offset, size⟩`: an unsigned number that is a part of its own in one of the `blocks` of your header, with the use `.read` or `.update`. `.twoTo` takes only a number of one byte. There are two conditions: `.clear f b`, bit `b` of the number is 0, and `.above f c`, the number is larger than `c`. All numbers and pointers are those at the START of the call.

For each entry that is not `.at_`, `check` asks for one theorem more in `Example.lean`: `Example.hands_0` for the first entry of the list, `Example.hands_1` for the second, and so on. It shows one call in which this entry really names a block; one proof may serve for several entries (`Example.shows`). Without it the result would also hold if that block were never there. If one is missing, `check` prints the exact line that you have to prove.

For `.node` see [Forget](../../CertiFFI/Card/Tests/JointClaim/Forget). A whole proof with `.node` beside `.at_` has gone through `check`; there is no finished example of it yet. For the other four there is no finished example yet, but a whole proof with `.at_` and `.computed` has gone through `check`. For `.array` and `.each` nobody has done that yet, as far as we know.

### Helpers that deal with blocks

Many programs keep a buffer in a struct and have a helper that makes it larger: `grow(&buffer, n)` gets a new block, copies the old bytes, gives the old block back and writes the new address into the struct. You can describe such a helper without proving its code. The whole example is [enlarge](examples/enlarge).

- In the entry of the helper write `says := .dealing grows [.stored (.reg 0) 0]` and `outside := .system (.told [.stored (.reg 0) 0] 16)`. The list names each place where the address of a block may stand that the helper gives back, here the first 8 bytes of the struct at x0. Both lists must be the same. 16 says that a new block begins at a multiple of 16; write 1 if you don't want to assume anything about where it begins. The description itself (`grows`) has `library := true`.
- Its model gets four things: the arguments, the memory at the call, the answer, and `gone`, the addresses of the blocks that it gave back. `fresh` in the answer names the new blocks with their size and contents, `none` for a byte of which you say nothing. Write one case for each way that the helper can end, also the one without memory.
- The new address is up to the helper: write `∃ p, p ≠ 0#64 ∧ ...`, never a number.
- Does the caller of your function hand over the first block? Name it in `handed`, as for `free`. For a block whose size stands in memory that is `handedFrom`, see above.
- Are there two functions that deal with blocks, for example `grow` and `drop`, or `grow` and `free`? The claim knows only one heap. So each description must say `oneHeap := true`: all of them belong to the same allocator. `check` can't see whether that is true, and prints it. The same holds for two functions that only take blocks back (`.system (.takes 0)`), such as `release` and `free`.
- **`new` and `delete` of C++.** For plain `delete` give `--assumed _ZdlPv`, the name in the file, or `_ZdlPvm`, which gets the size in x1: say in `allowed` which size it must be. Describe it like that. For `delete[]` it is `_ZdaPv` or `_ZdaPvm`. `check` can't tell whether a block came from `new` or from `new[]`, so look at that yourself. For plain `new` give `--assumed _Znwm`, for `new[]` `--assumed _Znam`, and write `says := .library (.allocator (.gives (.reg 0) (.every 16)) false true)` and `outside := .system (.gives (.reg 0) (.every 16))`: it never answers NULL, and without memory it throws an exception, of which the statement says nothing. That is so, too, if your function catches the exception and returns. Every other `new` and `delete` stays refused, if it doesn't belong to a class. A class's own `new` or `delete` counts as a function of the program, like `release`.
- Does your function also call something that your statement should tell, for example a warning? Name that function in `listed`, but not the helper. The list then doesn't say when the helper was called between those calls, nor what it answered. If the end or a listed call depends on such an answer, `value` can only allow each of the possible ends. If the helper can fail, a function that always ends as if it had failed can then meet the same statement.
- In the proof, `HeapRest.callTells` in `JointToldRules.lean` is the step over such a call. It asks you to show that each block that the helper may give back is still given out, and hands you its answer.
- `Example.lean` needs one more theorem, `Example.told_grow`: see the last section.

What the result then says, and what it only assumes, `check` prints under BLOCKS OF MEMORY. Give all of it to your reader, above all that a new block is there at once.

### Memory that a helper lends

`find(table, key)` answers the address of an item, or NULL. Your function may then read the item, but nobody handed it over, and it is no new block. Only the helper knows where it is. You can say in the statement that the helper LENDS it. The whole example is [size_of](examples/size_of); in [length_of](examples/length_of) the function follows a pointer that stands in the item.

- Describe the helper with `.described` and `answer := .bits 0 0 64`. In its entry of `assumed` write `lends := [{ at_ := .result, size := 24, align := 8 }]`: if x0 is not 0, 24 bytes from there on can be read, and the address is a multiple of 8. `.result 0 16` begins 16 bytes before the address in x0, `.result 8` 8 bytes behind it.
- `.behind 0 8` is a second piece: it begins where the pointer leads that stands at byte 8 of piece 0. If that pointer is 0, the piece isn't there. You can go on from piece to piece, but each one must be written down: a list of any length is not possible this way.
- Name the helper in `listed`. Then `value` can read what was lent: `r.lent header 0 16 4` is the number in the 4 bytes at byte 16 of piece 0, as they stood when that call came back. It is `none` if the piece isn't there, so write `∃ size, r.lent header 0 16 4 = some size ∧ ...`. In another form, for example behind "if" or in front of an arrow, the statement can be empty for calls in which the piece isn't there, and `check` doesn't tell you. Nothing is promised about the bytes themselves.
- **The memory must have been there before your function was called.** If the helper makes the item during this call of your function, the result says nothing about that call. That leaves out a helper that adds what it doesn't find, and one that sets up its table at the first use.
- **No later call may change or free the item.** Each description says what its function changes, and everything else counts as unchanged. So if your function calls `find` and then `remove` or `update`, this form is wrong for it. `check` names all functions that your function calls, but it can't see what they do: look at each one.
- Your function can't write there. A proof of code that stores into lent memory can't be finished.
- In the proof, `LentRest.call` in `JointLentRules.lean` is the step over such a call, `LentWell.load` reads from a piece, and `Reply.word_at` turns what was read into `r.lent`. Beside a helper that deals with blocks use `HeapRest.call_also`; `LentWell.loadAfter` in `JointLentHeap.lean` reads from a piece after a later call. [copy_size](examples/copy_size) shows both.
- `Example.lean` needs one more theorem, `Example.lent_find`: one call in which your function really comes to `find`, and an answer with which every piece is there.

`check` prints all of this under MEMORY THAT `find` LENDS. Give it to your reader.

## An array that begins at a pointer plus a number

`.plus p q offset size` is the address `p` plus the number of `size` bytes, without a sign, that stands `offset` bytes behind `q`. For `v->base[v->begin + i]` with `v` in x0, `base` at 0 and `begin` in 4 bytes at 8 it is `.plus (.stored (.reg 0) 0) (.reg 0) 8 4`. Use it if memory at `p` itself may belong to somebody else, for example because `p` was only computed. If all bytes from `p` on may be read, an ordinary array at `p` with the length `.given` is simpler.

- **The number counts bytes**, so the elements must have 1 byte. It must be a declared part of a struct in `blocks` that is read and that can't be NULL.
- **Only outermost, and only in your own `arrays`.** Not inside `.after`, `.before`, `.stored` or another `.plus`, not counted from the stack pointer, and not in `blocks`, `structs`, `nullable` or the description of an assumed function.
- **What it leaves out:** calls in which `p` + number + length, added without wrapping, is more than 2^55. `check` prints this. If a program computes `p` by subtracting, it can be such a call: say so in your letter.
- **If `p` is NULL (0),** the call is covered at most if the array has no elements. (The claim then takes 0 for the beginning, without the number.) So say in `allowed` that `p` is not 0, or that the array is empty, as `view_at` does.
- **An array at `p` itself beside it** is not refused, as `a[1]` beside `a[0..n)` would be, because the header doesn't show that the two can meet. Unless both are only read, calls in which they share bytes are left out, and only the line AREAS MUST LIE APART says so.
- **In the proof** `Place.moved_address` gives the address as pointer plus number, from `low` of the array's `ArrayGiven`.

## Loads and stores at any address

`unalignedLoads := [(0, 0), (0, 1)]` names instructions 0 and 1 of the function itself. The first number is the function: 0 is your own, 1 the first of `reaches` in your header, 2 the second. The second number is the instruction, counted from 0 as in the listing and in `--any-address`. Each list is in rising order and names nothing twice.

- **The lists are complete.** As soon as one of them is not empty, every load or store whose listing states less than its full alignment must stand in one of them, also in a called function and also beside `coded`. Lean checks this in the field `aligned`. So give `--any-address` for exactly these instructions, to `listing`, `paths` and `check`.
- **The lists alone don't let a pointer be odd.** An array must still begin at a multiple of its element size, and a block at a multiple of its `align`. If the caller may pass an odd address, describe the memory as bytes, as [read6](examples/read6) does, or as a block with `align` 1. `check` prints for each array and block, and for the nodes of a list, where they may begin.
- **Loads:** `ldr`, `ldrh`, `ldrsh`, `ldrsw`, `ldur`, `ldurh`, `ldursh` and `ldursw` with a constant offset, `ldr` of 4 or 8 bytes with an index register, and `ldr` and `ldrh` with post-increment. **Stores:** `str`, `stur`, `strh` and `sturh` with a constant offset. All others are refused.
- **Not beside an array with `.anywhere`.** `check` refuses the two together.
- **With `coded` alone** both lists may stay empty, as in older proofs. Then `check` prints the loads from the option, and no line of the claim names them. In a new statement fill the list.
- **A store may cross from one field into the next**, as in [clear2](examples/clear2): say of both fields what they hold afterwards. A store that changes a byte of memory which your header gives only for reading makes the statement false: [Border.lean](Border.lean) proves it for the code of `clear2`.
- **Interrupted runs.** The library's theorems about them can't be used for a function that names a load of 2 bytes or any store here. They can't be used for a function that reads the thread register either: `retryable` is false for it. The joint claim doesn't speak of interrupted runs in any case.

## A variable that each thread has for itself

`__thread int depth;` in a program with fixed addresses stands at a fixed distance from the thread register (TPIDR_EL0). Write the place as `.thread 16`, here 16 bytes behind the register, and describe the variable as a block of its own. Example: [ThreadEnter](../../CertiFFI/Card/Tests/JointClaim/ThreadEnter).

- Give `--thread depth=16:4` to `check`: the name, the distance and the size. `check` compares them with the file: 16 bytes, rounded up to the alignment of the thread segment, plus the value of the symbol. In a shared library it can't compare them, and says so.
- Name the whole variable. A field of a struct is refused.
- The block holds one number, or one row of numbers of the same size, and it can't be NULL. No other place may begin at a pointer that stands in such a variable.
- **Assumed, and printed:** that the system has put the variable of this thread there, that it lies apart from all other memory of the statement, and that programs may read the thread register.
- If the function reads the thread register again behind an assumed call, write `threadKept := true`. Then the result assumes that no assumed function changes the register. Not yet for functions that make system calls.
- The result is no statement about several threads that run at once.
- Not yet: variables whose distance is known only when the file is loaded (`tlsdesc`, or a distance read from memory), and functions that use vector registers, or take or return a `double` or `float`.

## A pointer into a file that Linux may load anywhere

With `points` an argument or a field holds the address of something in your own file, as x1 in [given](examples/given). In a file with `.anywhere` this address is a different one at every load. So nothing in the statement may name it as a number, or describe memory behind it:

- **In the header.** The field `byArguments` refuses: a range for this register or field in `inputs` or in the parts of a block, a second block or an array that reads the same field, a length or a number of elements taken from it, and a block, an array or an assumed function that begins where it points. Also refused, because this check can't tell whether they touch the pointer: a string (`coded`) or an array of structs that begins in the same struct as the pointer, an array without a fixed length that begins there before it, and an array that begins there at a place moved by a number from memory (`.plus`). The memory there is your file: it belongs in `code`, `reaches`, `data`, `vars` or `links`.
- **In `allowed`, `stack`, `value` and `handed`.** The example must show that the call is allowed at EVERY load address, with as much stack, the same blocks handed over, and an end that the model allows. In the example this is `.intro HERE THERE` in the place where `allowed` is shown otherwise. HERE is the old proof. THERE gets a load address `base`, the arguments `x` and the memory `m` of the moved call, and `moved`, which says what is different: `moved.there` gives the new pointer, `base` plus the distance, and all other fields say that nothing else has changed. If none of the four speaks of the pointer, THERE is one line, as in [given](examples/given).
- **What you may say of the pointer.** That it isn't NULL: the distance in `points` is never 0. That it is a multiple of 4, if this distance is one, for load addresses are multiples of 4096. If you want to say WHICH address it is, `points` says so already. If `value` speaks of the pointer, see whether it says as much at the other load addresses: the example only has to show that SOME end is allowed there.
- **If another register holds the same pointer,** name it in `points`, too. "x2 equals x1" in `allowed` can't be shown, for in the moved call only the places in `points` have moved.

Without `points`, or with fixed addresses, the proof of `allowed` stands there alone, as before.

## What is still refused

- In a file linked without `-z now`: `realloc`, `reallocarray` and helpers of your own that hand out or move blocks. Link the file with `-z now` for these.
- `strdup`, and every other function that hands out a new block, except `malloc`, `calloc`, `realloc` and `reallocarray` of the C library, allocators of the program's own (`.allocator`: at most one function with `.gives` and one with `.moves` in a header) and helpers with a description of your own (`.dealing`). Together with these: a function that takes blocks back, unless it is `free` of the C library beside `malloc`, `calloc`, `realloc` and `reallocarray`, one described function beside your own allocator, or a helper with `.dealing`. Beside such a helper: `realloc` and `reallocarray` of the C library, `exits`, the helper's own number in `listed`, buffers of structs, a list linked by pointers, your own allocator (describe both with `.dealing`), a second function that takes back the block in a register, and a helper that is called through a pointer. Exits together with `.moves`, `realloc` or `reallocarray`, a function that may end the program (`mayEnd`) together with `realloc` or `reallocarray`, exits together with blocks that the caller hands over (`handed`), so also exits in a function that only calls `free`. And a function that always calls another one with system calls before its first `malloc`, or a `calloc` after a `malloc`: the extra example that `check` asks for (last section of this page) can't be shown for it.
- Behind a variable of the program: every function that is neither `malloc`, `calloc` or `free` with the contract of the library nor one that you describe with `.described`. And a variable that the function itself changes.
- Registers that an assumed function keeps beyond the usual ones (`keeps`), unless its code stands in the same file, it is given with `--assumed`, and it is only called, by its name.
- Two lists linked by pointers in one statement, a link into the middle of a node, a node as the result, a node that is given back beside another block that isn't named by one pointer (`.at_`), and a list beside new blocks, an allocator of the program's own, `structs`, `coded` or `vars`. Also a list beside `points`, unless the function may change the nodes (`use := .update`) and `meet` is empty. General facts about lists, for a proof without this claim: [lists.md](lists.md).
- In a file that can be loaded at any address: `exits` together with `malloc`, `calloc`, `realloc`, `reallocarray` or `free` of the C library. With functions of the program's own that give out, move or take back blocks it is supported. And a stack guard in a program with fixed addresses that uses shared libraries.
- A jump through a register into compared code, if the file is built for BTI.
- Functions that no description fits: those that come back twice (`fork`, `setjmp`), start a thread, or change which memory the program has (`mmap`, `munmap`).
- Functions that throw a C++ exception, by their name (`__cxa_throw`, `std::__throw_...`), can't be described: they don't come back. For each compared function `check` also names every `catch` block and every cleanup that belongs to one of its calls, if a called function is only assumed. The result says nothing about a call that throws. If the file's tables for exceptions can't be read, `check` says that it hasn't looked.
- For a described function: an array that it changes and whose length stands in memory (`.upTo`, `.stored`, `.computed` with `.stored`), where the function might overwrite it (open for `.stored`, and for `.computed` with `.stored`, if the count lies in a block of the same description that the function only reads, `.read`, and that is never NULL), or hangs on a second pointer (`.endAt`), a table at any address (`.anywhere`), and memory that it leaves in an unknown state (`.scratch`). Of results in floating point only a `double` is open. A description of your own also can't have an argument in a floating-point register, a text that may be NULL (`nullable`), or a record that tells its own length (`coded`). It may name a variable of the program (`vars`), if the header has the same one, with the same name, address, size and fields; it may change it only if the header says so, too.
- `lands` and `exits` together with a function that may make system calls. And a statement with `lands`, `exits` or a variable of the thread can't name the number of instructions (`steps`).

`check` names the piece that it refuses. For a function that never comes back it tells you to use `--never` or `--exit`.

A call to which no way through the code leads needs no option, in a file that can be loaded at any address. g++ writes such calls in a `catch` block, for example: only the C++ runtime jumps there. `paths` and `check` print `NOT REACHED` with each call that they skip for this reason, `listing` only with some of them. The result says nothing about what happens there.

A function may take the address of a place in its own file where the loader writes an address, and hand it on. Rust does this when an index is out of range: it hands over a record with the file name, the line and the column. This needs no option if the place is closed for writing after the start. `listing`, `paths` and `check` print `ADDRESS ALONE` for each instruction that uses the address. Behind a `switch` they follow only the blocks to which nothing but the jump leads: look yourself for a use in a block that a branch, or the code before it, reaches too. Nothing was compared there. If the function reads from the record through this address, no statement can name these bytes yet: a proof has no permission for the read, and `check` refuses a statement that calls the record a constant.

**Variables of other files.** `stderr` is a variable of the C library. Your code reads its address from a place in the table of your own file. Name both in `blocks`: the place as `.start d`, 8 bytes, only read, and the variable as `.stored (.start d) 0`. `d` is the distance from the first instruction of your function to the place; `listing --outer stderr` prints the place. Give `--outer stderr` to `listing`, `paths` and `check`. The statement holds for every address, and for every value of the variable that `allowed` doesn't leave out. In C a call with `stderr` hands on the VALUE of the variable, the pointer to the stream. Examples: [Stderr](../../CertiFFI/Card/Tests/JointClaim/Stderr).

**The address of a function as a number.** Your code may store, compare or hand on the address of a function of its own file. No option is needed. The statement doesn't know the load address, so it doesn't say which function it is. In `value` you can say that the number fits: there is a page address `b` so that the field holds `b + 0x5c0`. If an argument holds the address of another function or constant of the file (`points` in the header), the statement can say more: the field holds that argument plus the difference. If the file has no name for the function, as after `strip`, the unwind table of the file must say that a function begins there; then `check` prints `the function without a name at 0x...`. Examples: [FunctionAddress](../../CertiFFI/Card/Tests/JointClaim/FunctionAddress).

**The address of a function from the loader's table.** In a file that Linux can load at any address, code loads the address of a library function, such as `free`, from a place in the table of its own file. In a shared library it often does the same for a function of its own that other files can see. Give the name with `--outer free` to `listing`, `paths` and `check`, and name the place in `blocks`: `.start d`, 8 bytes, only read. `listing --outer free` prints the place. For the statement a number stands there, and any number may stand there. `value` can say that a field holds exactly this number, but not which function it belongs to. The number can be 0, if the function is a weak one and no file has it. If `allowed` leaves out a number here, for example 0, the result says nothing about a call in which it stands there. And for a function of your own file the loader can take one with the same name from another file. Don't name memory behind this place: `check` refuses it. For a call through this address, see the next paragraph.

**A call to an address that is found from your file on.** In a file that Linux can load at any address, an assumed function may have its address in one of these places. Describe it with `.described`, as for a pointer that the caller hands over. `paths` prints the form to copy.

- In the loader's table, as in a file that is compiled with `-fno-plt`: `entry := .behind (.stored (.start d) 0)`, and the option `--outer free`. Name the 8 bytes of the table in `blocks`. Write `library := true` in the description, as for every function of another library.
- In a variable of another file, as in `xmlFree(p)`: `entry := .behind (.stored (.stored (.start d) 0) 0)`, and the option `--outer xmlFree`. Name the place in the table `.start d` and the variable `.stored (.start d) 0` in `blocks`.
- In a struct to which a variable of another file points, as in `parent_class->finalize(obj)`: `entry := .behind (.stored (.stored (.stored (.start d) 0) 0) 16)`, and the option `--outer parent_class`. Name three things in `blocks`: the place in the table `.start d`, the variable `.stored (.start d) 0`, and the struct `.stored (.stored (.start d) 0) 0`. The last number is the byte in the struct at which the address stands.
- In a struct to which a variable of your own file points: `entry := .behind (.stored (.stored (.start d) 0) 16)`, and the option `--variable parent_class`. Here `d` leads to the variable itself. Name it in `blocks` as `.start d`, and not in `vars`. It must have 8 bytes, and lie behind your function in the file.
- In a struct behind a struct: one more `.stored` for each pointer on the way, and each struct in `blocks`.

If your function begins at an address that is no multiple of 8, `shifts` needs an entry for it. Example: 0x494 is 4 more than a multiple of 8, so write `(.file, 4, 8)`. The distances in the statement are counted from the first instruction, and the blocks must be aligned.

Your function may only read all of these blocks, and none of them may be NULL. The address counts as it stands when your function is called. Nobody has looked which function stands at the address. The result also assumes that no assumed function changes the variable or one of the structs, from the start of the call to its end. That goes for the function behind the address, too. `check` prints this with the names; look at what these functions do. The example shows a call in which the structs lie outside your file.

**The address of your own variable that other files can see,** as in a shared library. `--outer` takes it as a number, just as that of a function. If your code reads or writes the variable, give `--variable` in place of `--outer`, not both, see [Names that another file can take over](#names-that-another-file-can-take-over).

## What the result says

This is for a run that returns. Other ends (`exits`), last jumps and memory that was given back have their own lines below.

*If* every assumed function does what its description says, *then*, for every call that meets the conditions, there is a run without interruption that returns with the result of your model. If an assumed function may make system calls, `without interruption` is said only of the code that was compared, not of what happens inside that function. All memory below 2^55 is then as before, except the lent bytes below the stack pointer, the memory that your statement names as written (what the called functions write must lie there, too), and the library's own memory if a function of a library is assumed. If an assumed function may make system calls, this is said only of memory that could be read at the call. x19 to x30, the stack pointer and the lower halves of v8 to v15 are as before, too. Nothing is said about the other registers and the flags. It does not say that every run goes this way. If anything is assumed about a function, the result is **conditional**. Say so in the first line to the person, for example: "CONDITIONAL on strlen: nobody has shown that the strlen of this program does what the theorem assumes."

## What a reader must believe, piece by piece

Copy these points into your letter if the piece is in your statement. `check` prints them, too.

- **Every assumed function:** that it does what the description says. Nobody has proved that, and if it is false for this program, Lean can't notice it.
- **A description of your own:** you wrote it, so a reader must compare it with the function. `check` refuses to assume "no system call" if a plain look at the code finds one. If it can't read all the code, it says so.
  - `check` names each block and each array of the description, with place and size, and says whether the function reads it (`.read`), reads and may change it (`.update`), or may write it, with nothing said of what stood there before (`.fill`). If a part of a changed block has a range of permitted values, `check` names that, too: it is assumed that the function leaves such a value there. `check` takes these words from your statement and can't compare them with the function.
  - With `.fill` nothing is known of what stood there before, so your model can't say that a byte stays as it was. A function may leave some bytes alone, as `snprintf` does behind the end of a short text. Then either your model leaves open what stands in them afterwards, or you use `.update`. With `.update` the proof must know at each call what stands there.
  - A function that keeps the pointer and uses that memory after it has returned, as `setvbuf` does with its buffer, can't be described with a changed array or block.
  - If your model gives one answer for the same arguments and contents, it is assumed that every call gives this one. A setting can break that: a program that calls `setlocale` can get another decimal point from `strtod`.
  - For `strtod`, `getpriority`, `setpriority`, `epoll_ctl`, `write`, `clock_gettime`, `pthread_mutex_lock`, `pthread_mutex_unlock`, `__fprintf_chk`, `fputc`, `__explicit_bzero_chk`, `__memcpy_chk`, `__vsnprintf_chk`, `close`, `strncmp`, `strncpy`, `memchr`, `strrchr`, `strstr`, `strcspn`, `__strcpy_chk`, `__strcat_chk`, `__strncpy_chk` and `__memset_chk` the library has a reviewed description. Those of the clock and the lock stand in `CertiFFI.Card.Entry.CallSafety.LibraryDescribedLock`, those of `__fprintf_chk` and `fputc` in `CertiFFI.Card.Entry.CallSafety.LibraryDescribedPrint`, that of `__explicit_bzero_chk` in `CertiFFI.Card.Entry.CallSafety.LibraryDescribedErase`, that of `__memcpy_chk` in `CertiFFI.Card.Entry.CallSafety.LibraryDescribedCopy`, that of `__vsnprintf_chk` in `CertiFFI.Card.Entry.CallSafety.LibraryDescribedFormat`, that of `close` in `CertiFFI.Card.Entry.CallSafety.LibraryDescribedClose`, and the last ten in `CertiFFI.Card.Entry.CallSafety.LibraryDescribedText`; import it for them. `check` names it so only if the description and the model are the library's own constants, the function has that name, and `outside` is as the list says: `.quiet` for `strtod`, `__explicit_bzero_chk`, `__memcpy_chk` and the ten of `LibraryDescribedText`, `.system .none` for all others. For `strtod`, `f` must be free: `Choice` or a part of it; it is assumed that the same text gives the same number during one call of your function, from its start to its end. For `clock_gettime`, the time `now` must be free in the same way: `Choice`, a part of it, or its seconds and nanoseconds as two parts of it, one directly behind the other. The code must have exactly one place that calls it. The description holds only if your function calls it at most once. `check` can't see whether that place lies in a loop: look yourself, and say it in your answer. The description of `write` holds only for a call that comes back, and only if the descriptor does not lead into the program's own memory: `check` prints these and one more, and your answer has to say all three. The two descriptions of the lock are only for an ordinary lock of glibc, and other threads can break them: `check` prints how. If another thread is waiting for the lock, it can take it before `pthread_mutex_unlock` has come back; the result says nothing about such a call. Say this in your answer. The description of `__vsnprintf_chk`, to which gcc can turn `vsnprintf`, is for one fixed format, too, and says what is written: `Library.C.vsnprintfChkSays 5 format`, and the same two in the model. The number says how many registers with arguments are saved and not yet read when it is called: 5 if your function is `f(a, b, format, ...)`, for x3 to x7. Your statement must allow that the call fails, with a negative answer and unknown bytes at the target. The description of `__fprintf_chk` is for one fixed format, which you name: `fprintfChkSays FORMAT` and `fprintfChkModel FORMAT`, with the same text in both. The description of `__explicit_bzero_chk` doesn't say that no copy of the erased bytes is left in registers or on the stack: say this, too. Nobody has read glibc's machine code for `close` and the ten of `LibraryDescribedText`: they were compared with the standards and tried on real calls of one library. `close` holds only under conditions that no field shows, and `strncpy` and `__strncpy_chk` leave no zero byte at the end of a text that has n bytes or more: `check` prints both. For these eleven the library also proves that some call meets the description, with 256 bytes of stack, for example `Library.C.strrchr_possible`. A copy of the text, even without a change, is a description of your own. So is a description of a function whose code stands in your file itself, if Linux loads the file at any address; the only exceptions are `getpriority` and `setpriority` in one build of musl's libc.so, where two readers have read them (`READ_HERE` in tools/open_door/joint.py). Reviewed means that a second reader has read the description. Nobody has proved that the code keeps it, and `room` is still your number.
  - **`Choice` and `models` say what the assumed functions may do.** The statement holds for every member of this type and for nothing else. A type with a condition, such as `Answers` in [ask](examples/ask), leaves something out, and so can a `models` that doesn't use its member or changes it. Then say in your letter what is left out, and don't write "whatever the function answers".
  - You choose how many bytes of stack the function may use. A small number assumes more.
  - A function of another library may change that library's own memory, such as `errno`, so it needs `library := true`. `check` refuses the opposite. The same field stands for memory that a function of your own program keeps for itself; `check` then prints a paragraph OWN MEMORY.
  - **`keeps`: more registers than the calling convention names.** A compiler that has seen the code of a called function can keep a value in x0 to x15 across the call. You see it when the code reads such a register after the call without having written it, and it holds no result of the call. Then the proof needs `keeps := [2]` for x2. This is one more assumption, and if it is false the result says nothing. `check` prints it in a line of its own. It also looks at every instruction of that function up to its size in the symbol table, and refuses if one writes such a register, if it can't tell what an instruction writes, or if the function calls another one, makes a system call or jumps out of itself. This look proves nothing. A jump through a register it can't follow: then the line says so, and you have to look yourself. x16, x17, x18 and the registers of the result can't stand there. If you can, give the function with `--callee` instead: then its code is compared and proved, and nothing is assumed about it.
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
- **`malloc` and `calloc`:** each call answers NULL, or it gives a block of at least the size asked for that nobody else uses. The block begins at a multiple of 16; for fewer than 16 bytes the C standard promises less. What stands in a block from `malloc` is unknown; one from `calloc` holds zeros. It is assumed that the heap is in order when the function is called, and that `malloc`, `calloc` and `free` belong to one allocator. **It is also assumed that the new memory is there at once.** Linux brings in most pages of new memory only when they are first touched. Such a call is not covered, and for new memory that is the usual case. At the end exactly those new blocks are left that `fresh` in the model names. If your function must succeed whenever it gets memory, name `malloc` in `listed`, too. Without the list the statement can only say "NULL, or the new block", and a function that always answers NULL would satisfy it. With the list `value` names the call and then says what follows each answer, `r.x0`: 0 is NULL, everything else the address of the new block.
- **`realloc`:** give it with `--library realloc`, and write `says := .library .realloc` and `outside := .system (.moves 0 (.reg 1))`. It answers NULL, and then the old block is still there, unchanged. Or it gives a block of at least the new size, which begins with the old bytes, as many as the old block has, but no more than were asked for, as far as they could be read at the call; and then the old block is gone. What stands behind the old bytes is unknown. The new block may stand at the old address, so your statement can't say that it moved, nor that it stayed. Your proof owes at each call that the size is not 0, and that the old block is NULL or one that is given out at that moment: from the caller (`handed`), or from a call before. **Size 0 is not covered, also not with NULL:** with a real block glibc then frees it and answers NULL, which looks as if the block were still there. A function that writes `p = realloc(p, n)` loses the block if the answer is NULL. The statement must then name it: as a new block that is still given out, if it came from a call before; and if it came from the caller, it is still the caller's. `malloc`, `calloc`, `realloc` and `free` of the C library may stand together. Beside `realloc`, exits, functions that may end the program (`mayEnd`), helpers with `.dealing` and an allocator of the program's own are refused, and so is a `realloc` that is called through a pointer or a variable. The description has been compared with the machine code of glibc 2.39 of Ubuntu only. A whole example is [more](examples/more); its `Wrong.lean` shows what such a proof can't do. **The call may also be the last jump of the function,** as gcc makes it by default for `return realloc(p, n);`: then give `paths` a cut at the jump, in a program with fixed addresses.
- **`reallocarray`:** all that stands above for `realloc` holds for it, too. Give it with `--library reallocarray`, and write `says := .library .reallocarray` and `outside := .system (.moves 0 (.times 1 2))`. It gets the block in x0, and the new size is x1 times x2. Your proof owes at each call that this product is not 0. The product counts whole, also if it doesn't fit into 64 bits. No block can be that large, so then NULL is the only answer left (`reallocarray_too_large` in `LibraryHeap.lean`). In proofs use `HeapRest.reallocarray`, and the extra example is `Example.moves_reallocarray`. One reader, not the one who wrote it, has compared it with the machine code of reallocarray in glibc 2.39 (Ubuntu, 0f1905dc), but not with that of realloc, to which it jumps. For another library or version somebody has to look again. A whole example is [more_array](examples/more_array).
- **New memory, or the end of the program:** a function that calls `exit` or `abort` when `malloc` gives NULL. Give the exit with `--exit`, name it in `exits`, and name in `listed` every function that hands out blocks. Then the statement sees each answer and can say when the function leaves. For `malloc` as the first entry of `assumed`:

  ```lean
  def value (c : header.Seen) (_ : header.Held) : End header := match c.replies with
    | [] => .asks ⟨0, by decide⟩ [some (c.x 0)]
    | r :: _ => if r.x0 = 0#64 then .leaves ⟨0, by decide⟩ () nothing [] [] else .returns ⟨r.x0, (), nothing, [⟨r.x0, List.replicate (c.x 0).toNat none⟩]⟩
  ```

  `.asks` names the next call and its arguments, `.leaves` the exit. The last two lists of `.leaves` are the new blocks that are still given out there and the caller's blocks that were given back; the second one is empty here, because this function gets no block from the caller. A block from the caller beside an exit: `check` takes this only if `handedAt` names the block, a function of the program's own makes it larger or smaller (`.moves`), and nothing in the statement gives blocks back. If the function got one block and the next `malloc` gives NULL, the first one must stand there. The list only lets the statement see the answers. That it uses them, you have to read in `value`. The rules for the proof are in `JointHeapExit.lean`; a whole example is [TwoBlocks](../../CertiFFI/Card/Tests/JointClaim/TwoBlocks): two calls of `malloc`, and if the second one gives NULL, the function leaves with the first block still given out.
- **An allocator of the program's own:** a function that your code calls by its name or through a pointer, and that gives a new block or NULL. Give it with `--assumed` (not needed behind a pointer) and write `says := .library (.allocator (.gives (.reg 1) (.every 8)) false)` and `outside := .system (.gives (.reg 1) (.every 8))`: here x1 holds the size, a block begins at a multiple of 8, and `false` says that it need not hold zeros. Does your allocator take its size as `unsigned int`? Then write 32 bits: `.reg 1 32`; without a number all 64 bits count. New memory is not zero, unless your allocator says so. All of this is your word, and `check` says so. Hold these three against the allocator's code, for if one is false, the result says nothing: it changes nothing else that your statement names (many allocators keep their place in a struct that you pass, or in a variable); it always comes back (for one that ends the program when there is no memory, see "or it does not come back" below); and it does its work whatever stands in its other arguments, so the proof does not show that you pass the right pool. To say which pool is passed, name the allocator in `listed`. Beside it one described function may take blocks back (`outside := .system (.takes 1)`). `malloc`, `calloc`, `realloc` and `free` can't stand beside it.
- **A function of the program's own that makes a block larger or smaller,** as `realloc` does for the C library. Write `.moves 1 (.reg 2) (.every 8)` in place of `.gives ...`, in `says` and in `outside`: here x1 holds the old block and x2 the new size. It is assumed that the function answers NULL, and then the old block is still there, unchanged; or that it gives a block of at least the new size, which begins with the old bytes, as many as the old block has, but no more than were asked for, as far as they could be read at the call, and then the old block is gone. The new one may stand at the old address. If the old block is NULL, it hands out a new one. **After the call everything can still be used that did not belong to the library before it, but for the blocks that it took.** The library is here the allocator, with its own memory. What stands in the paragraph above holds for this function, too. Your proof owes at each call that the size is not 0, and that the old block is NULL or one that is given out at that moment: from the caller (`handed`), or from a call before. It owes nothing about the other arguments. Many such functions also want the OLD size; if the program passes a wrong one, the assumption can be false. So name the function in `listed`: then the statement says what it gets. One function with `.gives` and one that takes blocks back may stand beside it. That they all belong to one allocator is assumed.
- **"Or it does not come back"** (`mayEnd := true`, or `true` as the last word of `.allocator`): the function may end the program, or never return, instead of answering. Then nobody assumes that a return comes, only that each one that comes is as described. That is less than without the word. What it means for your result:
  - The statement doesn't say for which calls the function ends the program. If it does, nothing is said of that run after the call. Of the time before the call the statement says only that our own code comes to it and touches no memory but what the statement gives it, the stack that you name included. It doesn't say what stands in memory there, nor that the arguments of the call are proper; the proof has to show that for the assumption.
  - **An allocator with this word never answers NULL.** So the caller needn't test for it, and the proof has only one way. Both go together: you can't say that an allocator never answers NULL without saying that it may end the program. For a size that no block can have, the assumption then means that the allocator never comes back. That is right for `xmalloc`. Look whether it is right for yours.
  - A description must still allow an answer for every call that `allowed` permits (`Fair`). But an answer in the model can be one that no real run gives, for example a new block at address 0 for large sizes. Then the statement assumes that the function doesn't come back for these calls, and `check` can't see that. Read `models`.
  - Not with `outside := .quiet`: a function that ends the program makes a system call. Not for the functions of the C library's list. For a function that never comes back write an exit instead (`exits`).
  - Not for `.moves`: a function that makes a block larger or smaller, as `realloc` does, and that may end the program is still refused.
- **An end that is no return:** the result ends at the first instruction of that function. If the call goes through a stub, it ends in front of the stub and says nothing about where that leads. The statement tells the arguments that it gets, and the described memory; it says nothing about x19 to x30. That the function never comes back is not proved. `check` looks whether the file has the named function at this address, on a page that no other segment replaces; it compares nothing of its code. What your function wrote to its stack is still there.
- **A last jump into an assumed function** (`return f(x);`, which the compiler often makes a plain jump): the statement then doesn't say what x30 holds at the return, on any way. x19 to x29 are as before. In a shared file the jump goes into the stub of the function; `paths` and `check` take that, too. Not refused, but there is no example and nobody has tried it to the end: a CALLED function that ends with such a jump, and a function that ends so and has a stack guard or signs its return address.
- **A pointer into the same file:** the pointer holds the address of the named function at the call; for any other pointer the result says nothing. And the page where the jump lands is not guarded (BTI). If an assumed function may make system calls, as `free` may, it is also assumed that this function leaves these pages so. Only code that asks Linux to guard a page of your program breaks that. `check` prints these conditions and names them in its first line. With such places the theorems about interrupted runs don't apply.
- **An assumed function behind a pointer or a variable:** the address must not lie in the compared code, neither in the function itself nor in a called function that is proved with it. For a call with such an address the result says nothing. `check` prints it.
- **A file that Linux loads at any address:** Linux and the loader place the whole file moved by one distance, a multiple of 4,096, and write only to the places that the file names for this. The tool has read these places, and none of them is code. If Linux starts another loader, or if another file takes over the name of your function, a call can run other code, and the result is not about it. This is trusted, not proved.
- **A signed return address** (your function or one that it calls): the chip signs with the method QARMA3, not with QARMA5 or a method of its maker, and neither the system nor the firmware stops these instructions. All bits of the return address above the address space of the program are 0. If an assumed function may make system calls, it is also assumed that the program's key for signing is the same after the call. Read [Branch protection](../MATRIX.md#branch-protection).
- **Pointers that must not be NULL:** the statement covers only calls in which they are not NULL; that holds for pointers in memory, too, for example in a struct. `check` prints one line that names them. Say it in your answer.
- **Structs and arrays of structs:** you write the layout yourself: the size of a struct, and the place and size of each field. Nobody has compared it with the C type. Compare it yourself, and say it in your answer. For a struct in `blocks`, `check` prints no such sentence. If an array goes up to an end entry, the caller must have that entry there; it is not counted, and only its end field is read. If your statement takes a whole register as the number of structs, all 64 bits count: with a shorter C type, such as `int`, a caller may leave anything in the upper half, and then the statement says nothing about that call.
- **A function that calls itself:** this is no assumption; the caller must see to it. `stack` counts all levels together and may depend on an argument. `maxStack` is one fixed number, so the argument that sets the depth needs a limit in `inputs`. For arguments beyond the limit the result says nothing. The caller must have that much stack.

### One description for several proofs

Does your project have a function that many others call, for example one that writes a line to a log? Then write its description once, in `DIR/OpenDoor/Shared/Log.lean`:

```lean
import CertiFFI.Card.Entry.CallSafety.JointClaim

noncomputable section
namespace OpenDoor.Shared.Log
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint

def says : Described := { library := true, inputs := [⟨0, 0, 32, []⟩], answer := .void, allowed := fun _ _ => True }
def model : Says.Model (.described says) := fun _ _ out => out.fresh = []
end OpenDoor.Shared.Log
end
```

In each proof write `import OpenDoor.Shared.Log`, in the entry of `assumed` `says := .described OpenDoor.Shared.Log.says`, and beside it in `models` `OpenDoor.Shared.Log.model`. `check --joint` needs no option for it. You can prove `Fair` in the shared file, too, once for all. `Possible` stays in each proof, for it depends on `room`.

- **What `check` prints:** the names of description and model, the file, its sha256 and that of every shared file that it imports, and a sum of the library. If two answers show the same names for description and model, the same sums and the same library, they use the same words. `check` looks at one answer only and doesn't compare them.
- **What it doesn't mean:** you wrote the description, and nobody has reviewed it. If it is wrong, it is now wrong in every proof that uses it.
- **What still stands in each proof:** the stack that the function may use (`room`), the registers it leaves alone (`keeps`), whether it may make system calls (`outside`), and which function it is. One proof can say "no system call" and the other one can allow them. `check` prints these fields behind the description. Compare them.
- **It counts as shared only as it stands.** If you change it in the proof (`{ Log.says with ... }`), give it an argument (`Log.says 512`), put a name of your own in between, or take the model from elsewhere, `check` says that the description is your own, and names the shared file only as one that you use.
- **What may stand in such a file:** definitions and theorems, all under `OpenDoor.Shared.Log`, and imports of the library and of other shared files. No attributes, no notation, no `instance`. `check` compiles these files first and alone, so nothing in a proof can change what they mean.

If you change a shared file, run `check` again for every proof that uses it; an old answer shows the old sum. This command lists the proofs that import it, and what the statements say differently beside one description:

```
python3 -B -m tools.open_door.shared --dir DIR ANSWER ...
```

`ANSWER` are files with the output of `check`. The command gives no verdict.

### A description that asks too little

`session_end` in [wipe16.c](examples/wipe16.c) is a wrong program. It asks `__explicit_bzero_chk` to erase 32 bytes and tells it that the target has only 16. The real function then ends the program: run it, and it stops with `buffer overflow detected`.

- With the library's reviewed description there is no proof. The description asks that the number of bytes is not larger than the size of the target. Your proof must show that for the call, and 32 ≤ 16 is false.
- Leave this condition out of the description, and the proof goes through. `check` ends with `VERDICT: conditional`. The theorem is not false: it says what follows IF the function erases the 32 bytes and comes back. Here it doesn't, so the theorem says nothing about this program. `check` can't see that. It does say that you wrote the description, and no longer that it is from the library's reviewed list.

[read_code4.c](examples/read_code4.c) is a mistake of the same kind with `__memcpy_chk`: up to 8 bytes are copied, and the function is told that the target has 4. There the program stops only for more than 4 bytes, so a short test doesn't show it.

So before you write a description, look up what the function asks of its caller, in its documentation and its source. Put all of it into `allowed`. Say in your answer that the description is your own.

## What is assumed about `strlen`

Nobody has proved these points. If one of them is false in a call, the result says nothing about that call, and Lean can't notice it.

1. It returns the number of bytes before the first zero byte. This is assumed only for a text that can be read and ends with a zero byte.
2. It comes back, to the instruction behind the call.
3. It makes no system call. We have read this in the machine code of glibc 2.39 (Ubuntu 2.39-0ubuntu8.9). For another library or version somebody has to look again.
4. It changes at most `room` bytes below the stack pointer. You choose this number, and `check` prints it. A small number assumes more. Choose at least the most stack that the function needs in the library your program runs with: for `malloc` and `free` of glibc 2.39 (Ubuntu 2.39-0ubuntu8.9) on AArch64 that can be 1,568 bytes, in a rare case about 4,400. For another library or version somebody has to look again. The example `copy_text` takes 4608.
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
- with fixed addresses and a shared C library: `-no-pie -Wl,-z,relro -Wl,-z,now`. Then the loader writes the address of `strlen` into a table when the program starts, and closes the table for writing. `check` says what is trusted in addition: that the loader puts the right address there. If another file takes over the name (`LD_PRELOAD`), other code runs, and the result is not about it. Without `-z now` the loader looks for the function at the first call: see [The loader at a first call](#the-loader-at-a-first-call).
- A file that Linux loads at any address, such as a shared library, is linked with `-Wl,-z,relro,-z,now` for the same reason, or see the next section.

## Names that another file can take over
A shared library has `int level;` and `int twice(int x)`, and uses both itself. Other files can see these names. So the compiler doesn't take the address from the file. The loader writes it into a table when the program starts, and it looks for the name in the program first, then in one library after the other. If an earlier file has the name, too, your library works with THAT variable and calls THAT function. This is no rare case: a main program with a function `log_init` of its own can be enough. If it uses your variable `level` and is linked with `-no-pie`, it can have a copy of its own, and your library then works with the copy.

If no other file needs the name, hide it: `static`, `__attribute__((visibility("hidden")))` or `-fvisibility=hidden`. Then nothing of this section is needed.

- **A variable, or a function that is proved with its code:** the statement speaks of the one in this file. `check` prints `ASSUMED, NOT PROVED: when the program runs, twice is the one of this file`, names it in its first lines and again below the line `CHECKED`, and ends with `VERDICT: conditional`, exit code 4. Say it in your answer.
- **A function that you only describe:** nothing is assumed about the file that it comes from. The description is assumed of whatever function the loader finds. `check` prints that nobody has compared the code of the one in this file with it, and for each variable of the statement whether the description lets this function change it. A function that counts its own calls in a `static` variable changes memory of its own: write `library := true`. Without it the description says that nothing else changes, so it is false, and Lean doesn't tell you.
- **One program:** `check --program FILE` reads the program and the libraries that it names, in the order of glibc's loader (version 2.39), and refuses if an earlier file has the name of a variable or of a function that is proved with its code. For a function that you only describe it names the file from which the loader may take it. If that can depend on the versions of names, it names several. Look whether your description fits the function in each of them. It starts nothing. It can't see `LD_PRELOAD`, `LD_LIBRARY_PATH`, a library that the program loads later (`dlopen`), or another version of one of these files. So the result stays conditional.
- **Weak and unique names,** as C++ makes them for inline functions and templates: several files often bring the same one. Then the condition is often false, and `check` says so. For a unique name a file that is loaded later can count, too; `--program` refuses if it can't rule that out.

**For a proved function** `paths` says which four instructions are the stub. Give them as a range of 16 bytes. They load the address of the function into x17 and jump there, so x16 and x17 are lost, and the page of the function must not be guarded (BTI). The rules for the proof are in `JointClaimStub.lean`: `Rest.callStub` for a `bl` to the stub, `Rest.jumpStub` for a `b` at the end of your function. Both ask that your function has not changed the place from which the stub loads (`Stub.Untouched`).

Refused: `malloc`, `free` and the other functions that programs replace on purpose; the variables of the C library; a name that the file has twice, for example in two versions; a variable with a second name for the same bytes; for a variable and for a proved function also a table that stays open for writing; for a proved function also a file that is not linked with `-z now`, and one that is built for BTI; a stub of another form, as with `-z pac-plt`.

## The loader at a first call
If a file is linked without `-z now`, the address of `strlen` is not yet in the file's table when the program starts. The first call of `strlen` from this file runs code of the loader, the part of glibc that joins a program with its libraries: it looks the function up, writes its address into the table, and goes on to it. Every later call goes there directly.

`check --joint` accepts such calls of functions in another library, and of a function of this file whose name other files can see, if you describe it. The first call counts like every other. For that, the loader is assumed to do the following. Nobody has proved it. Two AI agents have read this version of the loader, glibc 2.39-0ubuntu8.9; no person has.

A first call does what a direct call of the function does. Besides, the loader
- writes the function's address into its slot in the table, and writes some memory of its own;
- may change up to 976 bytes below the stack pointer;
- hands over x0 to x9, x19 to x30, the stack pointer and the 128 bits of v0 to v31 as they were at the call. Other registers and the flags may change;
- may make a system call that wakes another thread, if the program has or once had more than one thread;
- does not change `errno`.

This holds only if
- the program runs with this version of glibc;
- the function's library was there when the program started. Your own file may be loaded with `dlopen`, but not if the function that is called stands in it;
- the library has the function as an ordinary one. If it chooses between versions (IFUNC), only glibc's own choosers for `strlen`, `memcpy`, `memset` and `memchr` have been read;
- LD_AUDIT, LD_PROFILE and LD_DEBUG are not set;
- no other thread loads or unloads a library during the call, and no signal handler runs.

The slot stays open for writing while the program runs. ASSUMED: nothing but the loader ever writes to it. With `-z now` and `-z relro` the table is closed when the program starts, so this isn't needed.

In the statement:
- `slots := [0x20000]` in the header names the places in the table that a first call fills. `check` tells you which. They count as memory of the library, so nothing that your statement describes may share a byte with them.
- For each such function: `room` of at least 976, and `outside := .system .none` instead of `.quiet`. (`free` and the other functions that deal with blocks keep the word that they have.)
- Each function that you describe yourself needs `library := true`. x10 to x18 can't stand in `keeps`.
- `free`, `malloc` and `calloc` can stand beside `slots`. For `malloc` and `calloc` it is assumed that they never hand out memory that holds a byte of these places; nobody has checked that. `realloc` and helpers of your own that hand out or move blocks are refused.
- An exit (`--exit`) needs nothing of this, also if the loader fills its slot at the first call: the statement ends before the loader's code runs.

Not accepted: a signed table and functions with a special calling convention. Link the file with `-z now` for these. A function of this file that is proved with its code needs `-z now`, see [Names that another file can take over](#names-that-another-file-can-take-over). A weak name that the file does not define is refused with `-z now`, too.
If you don't want to assume the loader, link the file with `-z now`. Then nothing of this is needed.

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

The addresses and the number of bytes on the stack stand in more places, also in the proof and in `Example.lean`. Change them everywhere. In `Example.lean`, `0x100000d0` and `0x100000f4` are the start and the end of the function, `9` is its number of instructions, and `7664` is 8192 minus the 528 bytes of stack. There the stack lies in one page of 4096 bytes. If yours needs more, take `mapping`, `writable` and `args` from [copy_text/Example.lean](examples/copy_text/Example.lean): two pages, and the stack begins at 0x3000.

3. Proof: `Rest.ends` at the start, `Rest.own` for your own instructions up to the BL, `Rest.strlen` (LibraryRest.lean) for the call, `Rest.own` again behind it, `Rest.finish` for the return. `text_lent` turns the text of your statement into the text that `Rest.strlen` asks for. If the result is an `int`, the end of the proof is no plain copy: it then speaks of `slice` in place of `reg`, and for an ADD of a number to a W register the library has `IsaWitness.Release.Export.KitL1.addSubImmU_val32`.
4. Example: one call in which everything holds together, as in [text_size/Example.lean](examples/text_size/Example.lean). For a program with fixed addresses every example must stand at load address 0, the first value in its proof (`refine ⟨0, ...`). It goes to `work/OpenDoor/text_size/Example.lean`.
   The tool can begin this file for you, see [Begin the example with the tool](#begin-the-example-with-the-tool).
5. Check:

```
python3 -B -m tools.open_door.check --elf text_size.elf --function text_size --dir work --joint --library strlen
```

The last line is `VERDICT: conditional`, the exit code 4. For a function without a call of `strlen` leave out `--library strlen`; the last line can then be `VERDICT: checked`. That is not a pass either.

### Check the form first

`check --joint --form-only` reads the statement before there is a proof. Put the header and the model in `Proof.lean`, as always; the proofs in it may be missing or be `sorry`. `Paths.lean` must be there, too. Write `Example.lean` up to the statement of `result`, with `sorry` as its proof, and take the options that the finished check will need:

```
python3 -B -m tools.open_door.check --elf text_size.elf --function text_size --dir work --joint --library strlen --form-only
```

It compares the header with the program file, says which part it can't judge, and prints the statement. It proves nothing: the first and the last line are `FORM ONLY: nothing is proved`, there is no `VERDICT`, and the exit code is 5. If the form is refused, the last line is `VERDICT: refused`, and the exit code is 1. Nobody has looked at the proof or the example then. The statement can still be false, or say too little.

**After the form, prove two things for every function that you describe, before any step of the code:** that some call meets the conditions of its description (`Possible`), and that your model allows an answer for every such call, and keeps to the description (`Fair`). That takes little time, and no claim can be finished without them. If one of them is false, the mistake is in the statement, and no proof can mend it. Examples are two blocks behind the same register, one of them written, and neither may be NULL; two conditions that contradict each other; or a model without an answer for some call. It is better to see that now than at the end.

Don't describe a function that is never reached with a condition that is always false: then `Possible` is false, too. Close the way to it in `allowed` of your own function instead. `check` prints that condition, and your letter should say which calls it leaves out.

### Begin the example with the tool

Write down how the machine stands at the call. For `text_size`, in a file `text_size.start`:

```
x0 = 0x100000000
sp = 0x2000
stack 528
u8 0x100000000 = 97, 98, 99, 100, 0
code 0x10000100 = 0          -- some instruction where strlen begins
```

```
python3 -B -m tools.open_door.example --elf text_size.elf --function text_size --start text_size.start --dir work
```

The new `Example.lean` proves what follows from these lines: the pages, the code, the stack, the bytes in memory. What depends on your claim is left open: 31 places `?_`, each in a line of its own with a comment. Many of them are only `()`, `nofun` or `rfl`. Lean does not accept the file before all are filled. The command never writes over a file that is there.

In our three trials about 30, 90 and 120 lines were left for the author, where the finished examples have 123, 189 and 275 lines (`down`, `text_size`, `keep`). `--help` lists all lines that the text may have, and the claims for which this does not work.

For a file that Linux may load anywhere, the example stands at load address 0: a call of the model, as in the finished example `keep`, not one that Linux makes. If the header has `points`, `moved_ok` needs more than `allowed_ok`, see [above](#a-pointer-into-a-file-that-linux-may-load-anywhere).

## For your own function

- Start with the finished example that is nearest to your function, not with an empty file. If you need two pieces, take the example of the harder one and add the field of the other. `Example.lean` ends with `theorem Example.runs : <the same statement> := result`; `check` asks for it. `Example.can_hold`, which the table in [README.md](README.md) names, isn't needed with this claim: the example is a part of the claim itself (`returns`).
- If the function calls `realloc`, prove `Example.moves_realloc` in `Example.lean` (for `reallocarray`: `Example.moves_reallocarray`): in one call the function comes to its call of `realloc` with a block that is not NULL, and a new block of the new size fits. [more](examples/more/Example.lean) shows it for a block from the caller.
- If the function calls `malloc` or `calloc`, prove one more theorem in `Example.lean`, `Example.gives_malloc` or `Example.gives_calloc` (for an allocator of your own `Example.gives_` and its name; behind a pointer `Example.gives_at_0`, with its position in `assumed`): in one call the function really comes to its call of `malloc`, and a new block fits there. If the header has `slots`, prove `Header.ExampleGivesBeside` in place of `Header.ExampleGives`. It also says that the new block holds no byte of the places in `slots`. Without it the result would also hold for an allocator that always answers NULL, or, with the word "or it does not come back", for one that always ends the program. For a function that makes a block larger or smaller the theorem is `Example.moves_` and its name, or `Example.moves_at_1`: in one call it gets a block that is not NULL, and a block of the new size fits. For a helper with `.dealing` it is `Example.told_` and its name (`Header.ExampleTold`): in one call the function really comes to the helper, and there an answer fits in which it hands out a new block or, if it never does, gives one back. If one is missing, `check` prints the exact line that you have to prove.
- If your statement uses `handedFrom`, prove `Example.hands_0`, `Example.hands_1` and so on, as [above](#blocks-that-a-number-or-an-array-names).
- If a helper lends memory (`lends`), prove `Example.lent_` and its name: in one call the function really comes to its call of this helper, and an answer that the model allows lends every piece. [size_of](examples/size_of/Example.lean) shows it. If a function of the header lends memory, the other example theorems use the form with `Lending` at the end, such as `Header.ExampleToldLending`. [copy_size](examples/copy_size/Example.lean) shows it.
- The page or the letter of the example shows which command takes which option. The names of the called functions must be the same for `paths` and `check`, unless the table or the line below it says otherwise; `--joint` is only for `check`, and `paths` names it in its last line when `check` needs it.
