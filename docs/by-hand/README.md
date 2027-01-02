# When the tool refuses your function: a proof by hand

This handbook is for an AI agent, or a person, who has a compiled function that the CertiFFI tool refuses. It shows how to prove in Lean what the machine code does, with the library's own words, and how to report it.

**There are two ways.**
- **The short way** (chapter 2) is for functions that take numbers and touch no memory. The tool asks you questions about numbers, you prove them, and the tool prints a pass.
- **The long way** (from chapter 3 on) is for everything else, such as structs and stores. **What you get there is a Lean theorem, not a pass.** Only the tool prints a pass. Say it that way.

**The parts of the long way**
- **You write:** the model (what should come out), the proof, and one example state.
- **A command writes for you:** the instructions as Lean text, and a proof of what each instruction does, except calls and jumps into another function.
- **The library supplies:** the claim text, that is the sentence you prove.

**Write the statement first, and check its form before you begin the proof.** The theorem `result` must apply one claim of the library to your header and your model, with nothing in front of it and nothing beside it. With `--joint` `check` takes nothing else: not a theorem in your own words, and not one about a place in the middle of the function, even if Lean accepts its proof. For the joint claim, write the statement with `sorry` as its proof and run `check --joint --form-only` with the options that you will need at the end. It takes a minute or two and says whether `check` can read this statement and whether its header is sound. Then compare the statement with the request, and only then begin the proof. See [Check the form first](joint-claim.md#check-the-form-first).

| Step | Chapter | What you have afterwards |
|---|---|---|
| Is it really refused, and why? | 1 | a reason to go on, or to stop |
| Numbers only? The short way | 2 | **a pass**, and you are done |
| Choose the claim text | 3, 4 | the statement |
| From the program file to Lean | 5 | `NAME.lean`, `Paths.lean` |
| [Try it first](#try-it-first) | after 5 | a call that differs, if one turns up |
| The proof | 6 to 9 | `Proof.lean` |
| The example state | 10 | `Example.lean` |
| Check and report | 11 | a line `CHECKED, NOT A PASS` and a letter |
| Lean is stuck | 12 | |

Sixty-three complete examples are in [examples](examples). Four of them, in [examples/short](examples/short), prove a function a second time, with the command `memory` and in far fewer lines, see [memory.md](memory.md#the-same-function-by-hand-and-with-memory). Each of the sixty-three has a proof and an example state, and all but `fill`, `zero_count`, `digits`, `size_of`, `length_of`, `copy_size` and `more_array` have a letter. Lean has checked all of them. The results of `put`, `fill`, `text_size`, `priced`, `soft`, `copy_text`, `more`, `more_array`, `resize`, `node_new`, `node_must`, `cell`, `drop_pair`, `enlarge`, `session_end`, `read_code`, `keep`, `ask`, `size_of`, `length_of` and `copy_size` are CONDITIONAL.

| Example | Code | Shows |
|---|---|---|
| [total](examples/total) | `return p->price * p->count;` | one load after another, 32 and 64 bits |
| [sum_ab](examples/sum_ab) | `return p->a + p->b;` | one instruction that loads two fields (`ldp`). **Start here, it is the shortest.** |
| [set_b](examples/set_b) | `p->b = v;` | a store, and a statement of our own |
| [draw](examples/draw) | a loop over the fields of a struct | branches and a loop |
| [mark](examples/mark) | `p->a = v; p->c = w;` | two stores |
| [read32](examples/read32) | `memcpy(&v, p, 4); return v;` | a load at any address, and bytes joined to one number |
| [ahead](examples/ahead) | `return q->len + q->slot->pos;` | a pointer that is itself read from memory |
| [touch](examples/touch) | `q->seen += 1; if (q->slot) { q->slot->err = 3; return q->slot->pos; } return 0;` | the same with stores, and a pointer that may be NULL. With `memory`: [short/touch](examples/short/touch) |
| [sum](examples/sum) | `for (i = 0; i < l->count; i++) r += l->item[i];` | an array behind a pointer, with a loop. With `memory`: [short/sum](examples/short/sum) |
| [log_add](examples/log_add) | `for (i = 0; i < l->cap; i++) l->buf[i] += v;` | an array behind a pointer that is written, with the command `memory` |
| [one](examples/one) | saves `x19`, keeps a local number, restores both | the function's own stack |
| [pick](examples/pick) | `return tab[x & 15];` | a constant table in the program file, checked with `--constant tab`. With `memory`: [short/pick](examples/short/pick) |
| [bytesum](examples/bytesum) | one loop writes 8 bytes into an array on the stack, a second one adds them | a function that checks the stack guard of the compiler |
| [digits](examples/digits) | `do { t[n++] = '0' + (x & 7); x >>= 3; } while (…); while (n > 0) out[k++] = t[--n];` ([digits.c](examples/digits.c)) | an array on the function's own stack at a computed place, see [local-arrays.md](local-arrays.md) |
| [room](examples/room) | `return n + (n >> 3) + 13;`, compiled with branch protection ([signed.c](examples/signed.c)) | `paciasp` and `autiasp`, a stack frame, and a statement with two more conditions. Read [Branch protection](../MATRIX.md#branch-protection) first |
| [unset](examples/unset) | `return t->id == -1;` ([unset.c](examples/unset.c)) | a program that Linux loads at any address, see [any-address.md](any-address.md), and a pointer in a function that signs its return address |
| [hexdigit](examples/hexdigit) | `return hextab[x & 15];` ([hexdigit.c](examples/hexdigit.c)) | a constant table in a shared library, which Linux loads at any address, see [any-address.md](any-address.md#a-table-of-the-file). With `memory`: [short/hexdigit](examples/short/hexdigit) |
| [publish](examples/publish) | `p->data = v; p->ready = 1;`, the second store with release order ([publish.c](examples/publish.c)) | an instruction that `paths` keeps apart (STLR), and what the theorem does not say about other threads, see [single-steps.md](single-steps.md#9-rare-instructions-that-stand-alone) |
| [copy4](examples/copy4) | `*to = *from;` for a struct of 32 bytes | a copy through vector registers, see [vector-registers.md](vector-registers.md) |
| [clear8](examples/clear8) | `*p = (struct eight){0};` for a struct of 64 bytes ([clear.c](examples/clear.c)) | a struct that is cleared through a vector register, see [vector-registers.md](vector-registers.md) |
| [next4](examples/next4) | `p->a += 1;` and the same for `b`, `c` and `d`, four numbers of 32 bits ([next4.c](examples/next4.c)) | four sums at once in a vector register, see [vector-registers.md](vector-registers.md) |
| [bigger](examples/bigger) | `return a > b;` for two doubles ([bigger.c](examples/bigger.c)) | a comparison of doubles that arrive in d0 and d1, also with NaN, see [vector-registers.md](vector-registers.md) |
| [fill4](examples/fill4) | `for (i = 0; i < n; i++) v[i] = (four){1, 1, 1, 1};` ([fill4.c](examples/fill4.c)) | a loop that writes 16 bytes in each round from a vector register, see [vector-registers.md](vector-registers.md#loops) |
| [copy4_ok](examples/copy4_ok) | `copy4(to, from); return 0;` | a function that calls another one, here one with vector registers, see [vector-registers.md](vector-registers.md) |
| [reset_count](examples/reset_count) | `zero_count(c); return c->last;` | a function that saves `x19`, `x29` and `x30` and calls another function of the same program, with the command `memory`, see [memory.md](memory.md) |
| [zero_count](examples/zero_count) | `c->last = c->n; c->n = 0;` | the called function of `reset_count`, without a letter of its own ([count.c](examples/count.c)) |
| [put](examples/put) | `memcpy(to, from, n); return n;` | a call of memcpy. The result is CONDITIONAL, see [chapter 13](#13-a-call-of-memcpy-memset-or-memcmp-a-conditional-result) |
| [fill](examples/fill) | `memset(p, c, n); return n;` | the same for memset, without a letter of its own |
| [text_size](examples/text_size) | `return s ? strlen(s) + 1 : 0;` ([library.c](examples/library.c)) | a call of `strlen`, and a text that may be NULL. The result is CONDITIONAL, see [joint-claim.md](joint-claim.md) |
| [priced](examples/priced) | `return rate(kind) + count;` ([priced.c](examples/priced.c)) | a value that the compiler keeps in x2 across a call, although the calling convention lets the called function change x2. The header assumes it (`keeps`). Joint claim. The result is CONDITIONAL, see [joint-claim.md](joint-claim.md) |
| [given](examples/given) | `return f(x) + 1;` ([given.c](examples/given.c)) | a call through a pointer that the caller passes. The result holds only for calls that pass one named function of the same file. Joint claim, a program that Linux loads at any address |
| [choose](examples/choose) | `return note(x) ? 10 : 20;` ([choose.c](examples/choose.c)) | a call of a function of the same program that has a joint claim of its own (`callJointSome`). The claim allows two answers, and the proof goes on from both. Joint claim |
| [cell](examples/cell) | `int *p = do_malloc(4); if (p) *p = v; return p;` ([cell.c](examples/cell.c)) | new memory from a function whose address stands in a variable of the program. Joint claim, a shared library, which Linux loads at any address. The result is CONDITIONAL, see [joint-claim.md](joint-claim.md) |
| [swap_at](examples/swap_at) | `int old = p[i]; p[i] = v; return old;` ([swap_at.c](examples/swap_at.c)) | an array of which the function is not told the length: the result holds for every length above i. Joint claim, a shared library, which Linux loads at any address |
| [view_at](examples/view_at) | `return i < v->size ? v->base[v->begin + i] : -1;` ([view_at.c](examples/view_at.c)) | an array that begins at a pointer plus a number from a field (`.plus`). The pointer itself may point to memory of somebody else. Joint claim, a shared library, which Linux loads at any address |
| [pick_next](examples/pick_next) | `last += v; return twice(v) + 1;` with `v = table[i & 3]` ([pick_next.c](examples/pick_next.c)) | a function that signs its return address, reads a constant table, changes a variable and calls another function, in a file that Linux can load at any address, with the joint claim |
| [read6](examples/read6) | a number of 2 bytes plus the next one of 4 bytes, in assembly ([read6.c](examples/read6.c)) | two loads at any address, named in the header (`unalignedLoads`). In the example call both addresses are odd. Joint claim, a shared library, which Linux loads at any address |
| [clear2](examples/clear2) | `s->have = 0; s->next = 0;` ([clear2.c](examples/clear2.c)) | one store of 8 bytes for two fields of 4 bytes, at an address that is no multiple of 8, named in the header (`unalignedStores`). Joint claim, a shared library, which Linux loads at any address |
| [take4](examples/take4) | the number in the four bytes at `p + i`, and two pairs of bytes set to 0, in assembly ([take4.c](examples/take4.c)) | a load with an index register and two stores of 2 bytes at any address, named in the header (`unalignedLoads`, `unalignedStores`); a length that nobody tells the function. Joint claim, a shared library, which Linux loads at any address |
| [keep](examples/keep) | `double x = *from; f(); *to = x;` ([keep.c](examples/keep.c)) | a call through a pointer to a function that nobody knows, while a double waits in `d8`; and a claim about `*to` that is false. The result is CONDITIONAL, see [vector-registers.md](vector-registers.md#pointer) |
| [ask](examples/ask) | `return f();`, a double ([keep.c](examples/keep.c)) | the same with a jump at the end in place of a call, and a double as the result. The result is CONDITIONAL |
| [down](examples/down) | `return n ? n + down(n - 1) : 0;`, in assembly ([down.c](examples/down.c)) | a function that calls itself, proved by induction, and a stack that depends on n. Joint claim, a program that Linux loads at any address |
| [combine](examples/combine) | a `switch` with six cases ([switch.c](examples/switch.c)) | a jump to an address that the code computes from a table in the program file, checked with `--constant`. Joint claim, a shared library, which Linux loads at any address |
| [has](examples/has) | `for (; p; p = p->next) if (p->number == number) return 1; return 0;` ([has.c](examples/has.c)) | a list linked by pointers, of any length, that is only read (`lists`), and the walk along it. An empty list is covered. Joint claim, see [joint-claim.md](joint-claim.md) |
| [table_get](examples/table_get) | a search in a hash table whose slots lead to chains ([tails.c](examples/tails.c)) | linked memory of any shape that is only read, here a node with an array of links and a second kind of node, for a table of any size. See [shapes.md](shapes.md) |
| [soft](examples/soft) | `int r = step(fd); if (r != 0 && errno == 13) errno = 1; return r;` ([soft.c](examples/soft.c)) | a call that makes a system call and can fail, and `errno`. The result is CONDITIONAL, see [system-calls.md](system-calls.md) |
| [copy_text](examples/copy_text) | a copy of a text in new memory, or NULL ([heap.c](examples/heap.c)) | calls of `strlen`, `malloc` and `memcpy`; the new block that belongs to the caller at the end. The result is CONDITIONAL, see [joint-claim.md](joint-claim.md) |
| [more](examples/more) | `return realloc(p, 8 * sizeof *p);` ([more.c](examples/more.c)) | `realloc` of the C library, with a block that the caller hands over: the new block begins with the old bytes and the old one is gone, or the answer is NULL and the old one is still there. `Wrong.lean` shows what such a proof can't do. The result is CONDITIONAL, see [joint-claim.md](joint-claim.md) |
| [more_array](examples/more_array) | `return reallocarray(p, 8, sizeof *p);` ([more_array.c](examples/more_array.c)) | as [more](examples/more), with `reallocarray`: the new size is a product |
| [resize](examples/resize) | a text gets room for `n` bytes and keeps what fits ([resize.c](examples/resize.c)) | the program's own allocator, behind three pointers in a struct: one function hands out a block, one makes it larger or smaller (`.moves`), one takes it back. What happens when there is no memory: the old block is still there. The result is CONDITIONAL, see [joint-claim.md](joint-claim.md) |
| [node_new](examples/node_new) | a new list node, or NULL ([node_new.c](examples/node_new.c)) | `malloc` is called inside a helper, and the helper is proved along with its caller. The result is CONDITIONAL, see [joint-claim.md](joint-claim.md) |
| [node_must](examples/node_must) | a new list node, never NULL ([node_must.c](examples/node_must.c)) | the helper `xmalloc` may end the program instead of coming back (`mayEnd`), so the function needs no test for NULL. The result is CONDITIONAL, see [joint-claim.md](joint-claim.md) |
| [enlarge](examples/enlarge) | makes a buffer larger, two times ([enlarge.c](examples/enlarge.c)) | the helper `grow` puts a new block in the place of the old one and gives the old one back. The second call gives back the block that the first one gave. What `grow` does with blocks stands in its description (`.dealing`). The result is CONDITIONAL, see [joint-claim.md](joint-claim.md) |
| [size_of](examples/size_of) | the size of an item that `find` knows, or -1 ([lent.c](examples/lent.c)) | the helper `find` answers the address of memory that was there before, and the function reads it (`lends`). The result is CONDITIONAL, see [joint-claim.md](joint-claim.md#memory-that-a-helper-lends) |
| [length_of](examples/length_of) | the length of its name, or 0 ([lent.c](examples/lent.c)) | as [size_of](examples/size_of), and then through a pointer that stands in the item |
| [copy_size](examples/copy_size) | a new block with the size and the key, or NULL ([lent.c](examples/lent.c)) | lent memory beside a helper that hands out a block (`.dealing`): the item is read after the block is there. The result is CONDITIONAL |
| [session_end](examples/session_end) | `explicit_bzero(s->key, 32); s->open = 0;` ([wipe.c](examples/wipe.c)) | a call into the C library with a description from the library's reviewed list. [wipe16.c](examples/wipe16.c) is a wrong program beside it, see [joint-claim.md](joint-claim.md#a-description-that-asks-too-little). The result is CONDITIONAL |
| [read_code](examples/read_code) | `unsigned long code = 0; memcpy(&code, from, n);` ([read_code.c](examples/read_code.c)) | a called function fills a local variable, and the result is made from it. The description of `__memcpy_chk` is from the library's reviewed list. [read_code4.c](examples/read_code4.c) is a wrong program beside it. The result is CONDITIONAL, see [joint-claim.md](joint-claim.md) |
| [drop_pair](examples/drop_pair) | `free(p->text); free(p);` ([heap.c](examples/heap.c)) | the pair and its text, two blocks that the caller hands over and that are given back; the pointer to the text may be NULL. The result is CONDITIONAL, see [joint-claim.md](joint-claim.md) |

[bytefar](examples/bytefar/False.lean) is not one of the sixty-three. It is a wrong program, and the proof that the claim is false for it, see [stack-guard.md](stack-guard.md#a-wrong-program-that-the-guard-misses).

Pages for one subject each:

| Page | For |
|---|---|
| [stack-guard.md](stack-guard.md) | functions that check the stack guard of the compiler, and a wrong program that the guard misses |
| [memory.md](memory.md) | Structs, arrays, pointers, constant tables and [global variables](memory.md#variables-of-the-program) with the command `memory`: it writes the statement and proves the loads and stores. The way without it: [followed-pointer.md](followed-pointer.md) |
| [loops-in-pieces.md](loops-in-pieces.md) | functions with several loops, or loops inside loops: `cuts` proposes where to cut, and `join` writes one small goal for each way |
| [followed-pointer.md](followed-pointer.md) | pointers and arrays whose address stands in a struct |
| [lists.md](lists.md) | lists and search trees whose nodes are joined by pointers: general facts for a proof by hand, with four examples |
| [shapes.md](shapes.md) | linked memory of any shape that is only read, such as rings, trees and hash tables, with a claim of its own |
| [assumed-functions.md](assumed-functions.md) | a called function that nobody has proved: write down what it does, and prove yours under this condition |
| [program-data.md](program-data.md) | tables and addresses in the program file |
| [vector-registers.md](vector-registers.md) | functions that load or store vector registers, clear memory through them, or add whole numbers in them |
| [any-address.md](any-address.md) | programs and shared libraries that Linux loads at any address, and programs with fixed addresses that use shared libraries |
| [every-run.md](every-run.md) | from "there is a run" to every run, and to calls that Linux interrupts |
| [single-steps.md](single-steps.md) | one proved step for each instruction |
| [slow-proofs.md](slow-proofs.md) | Lean needs minutes, or does not come to an end |
| [joint-claim.md](joint-claim.md) | one claim for several things at once: for example texts, memory that is reserved or given back, and calls of functions of the C library |
| [system-calls.md](system-calls.md) | a function that calls something with a system call, and `errno` |
| [real-calls.md](real-calls.md) | does your statement cover the calls that your program really makes? Three questions, and a script that counts |
| [false-claim.md](false-claim.md) | how to show that a claim is wrong |
| [Words.lean](Words.lean) | ten shared words for the contracts of several functions, for example what a text is or what a callback may change. Nobody has to use them |
| [program-map.md](program-map.md) | a list of all functions of a program and all calls between them, for whoever divides a program among several authors |

The tool itself accepts `total` and `sum_ab`. They are here because they are easy to read. For such a function use the tool. For `set_b` it gives a provisional result, see chapter 1. The example is here to show a store by hand, for functions that the tool does not take.

## 1. Is it really refused, and why?

Run the tool with the closest `certify` line in [MATRIX.md](../MATRIX.md). If it passes, stop. A pass has more than your theorem will. A separate program builds the expected statement itself and compares it with the one proved. And a pass holds for every run without interruption, not only for one, and it tries a second theorem for calls that Linux interrupts.

For a function that writes one struct the tool can answer `PROVISIONAL`, with exit code 3. That is not a pass: the tool's check of this form is not fully reviewed. Stop there too. A proof by hand does not make up for the missing review, and its theorem says less: it is about one run, and nobody but you compares its statement with the code's purpose. Give the person the whole message, and say that the result is provisional. See [Functions that write one struct](../MATRIX.md#functions-that-write-one-struct).

If it refuses, **read the reason first.** There are two kinds.

- **A gap:** no `certify` line fits, or the message says that this kind of code isn't supported. Example: `scalar code with a loop needs a loop clause`. Go on with chapter 2: for a function on numbers it ends in a real pass. Take the long way only if chapter 2 doesn't fit.
- **A protection:** the refusal is there to protect the person. Examples: a constant that doesn't fit its type, code that is writable or shares a page with other data, a function below 0x8000. **Never go around these by hand.** Change the program, or stop and say why. The branch protection that compilers add (`paciasp`, `autiasp`, `bti`) is not meant here: that refusal is a gap, see [Branch protection](../MATRIX.md#branch-protection). A program without a fixed address is a gap, too, for functions that use nothing but their arguments, the memory that these point to, and their own stack: see [any-address.md](any-address.md). A function that reads or changes a global or `static` variable is a gap, too: see [Variables of the program](memory.md#variables-of-the-program).

Don't change a check in the tool or in the library. If a command below refuses your function, don't stop at once: go through [Before you stop](#before-you-stop).

If Lean can't use a name, write `--function 'quorem_isra from "quorem.isra.0"'`. If two functions share a name, say which one you mean with `--function 'step_1 from "step" in "left.c"'`. Use the source file as the table of symbols gives it. In place of `in "left.c"` you can write `at 0x660` for this build only. Even when Linux chooses where to load the file, give the number from `readelf -Ws`. Check the address, size and file that the command prints. Say in the letter which function you chose. A copy that the compiler made can take different arguments from the original.

For a call, use the same words after `--callee` in `paths`, `listing` or `memory`. In the memory description write just `calls step_1`. Write the files for `step_1` first. If the same code has several names, use any one of them throughout. The commands stop if their sizes disagree. `--assumed` also takes `from` where the check supports it. A function assumed by a memory description still needs its own unambiguous name.

If the function has no name, find both ends in the instructions. Write `--function 'total_1 at 0x7e0 to 0x80c'` or give the same choice after `--callee`. The first address belongs to the function. The second is just past its last instruction. Both must be multiples of four.

The commands compare the range with the names that are left in the file and with its unwind table, a list of its pieces of code that most compilers write. If one of them contradicts the range, it is refused, and no option changes that. The last instruction must leave the function, unless the unwind table confirms the end.

The function may call another library: use the [joint claim](joint-claim.md) and give `--library NAME`, as for a function with a name. If it calls or jumps to a function without a name, describe that one with `--assumed 'step at 0x7f0'`, or give its range after `--callee`. `check` takes a range only with `--joint`.

The answer says that a person chose the range, and what in the file confirms it. Nothing says which function of the source it is: say that in your letter. Check both ends again for every build.

**If the function calls others.** Without further options `paths` leaves out every way that comes to a call. Its first lines name each such way, the branches on it and the called function. There is no theorem for a way that is left out. So your statement needs a condition that excludes the inputs that go there, or your proof must show that no input does. Say in your letter which calls are left out, and for which inputs your theorem therefore says nothing.

- **You need the call, and the function has a name:** give `--callee NAME` to `paths` and `check` for each function that is reached, also through others. Each of them needs its own proof by hand, or `--assumed`, see the next point. Then a call that you do not name is refused. For one that never comes back, for example `__stack_chk_fail`, give `--never NAME` too, to both commands: the ways to it are left out. `memory --elf` takes the same word, but in no file that Linux loads at any address and not beside `assumes`.
- **You need the call, but can't prove the called function:** If `memory` writes the files of your function, describe the called function, too, and write `assumes NAME`, see [assumed-functions.md](assumed-functions.md). `check` still refuses some code of the called function, see there; for the rest it only prints what a look at it shows. The rest of this point is for a statement that you write yourself. Give it to `paths` with `--callee NAME` as before, and to `check` with `--assumed NAME`. Write what you assume about it as a premise of `result`: one of the eight claims of [chapter 11](#11-the-last-step-and-what-to-tell-the-person) about its code. The result is then CONDITIONAL. Say so in the first line to the person, with the name of the function: if the assumption is false, your theorem says nothing. For now `result` must be `Scalar`, `Calls` or `ArrayCalls`. For memcpy, memset and memcmp see chapter 13. An assumption promises more than the returned value, for example that V0 to V31 (with the two vector claims only the lower halves of V8 to V15) and the registers from x`kept` on are as before. `check` reads the code of the assumed function and of all functions that it reaches. It refuses the assumption if it finds an instruction that can break such a promise, or if it can't follow the code; the message names the instruction. It can't see everything. A wrong value, a register from x19 to x30 that is restored from the wrong place or only on some ways, a `frame` that is too small, or a pointer to data that the claim leaves out also makes the assumption false, and then no message comes. You must judge that yourself.
- **You want to write an assumption about a called function yourself,** in a definition of your own: use `--assumed` instead, if one of its eight claims fits, or `assumes` in a description for `memory`. **An assumption that can't be true makes every theorem true.** Lean accepts the proof, and it says nothing. This has happened to agents, and none of them noticed. If you must write one:
  - **Read the code of the called function,** and of all that it reaches. `Recorded` and `RecordedContract` say that the library knows every instruction that runs. If every way through one of these functions meets an instruction that the library has no name for (`Listing.Op`), or a system instruction such as `mrs`, such an assumption is false. `listing` names the candidates. It also names some that are allowed here, for example `clz`.
  - **Look for the worst state that your assumption allows.** Examples: the vector registers hold other values, vector instructions are switched off, a pointer leads into the stack that the called function uses. If the function goes wrong there, exclude the state in the assumption, and prove that your call isn't in it.
  - **Try to refute it.** Run the real function from states that meet the assumption, unusual ones too. One wrong result refutes it. Many right ones don't prove it.
  - An example with a small function of your own in place of the called one shows only that some code meets the assumption. It doesn't show it for the code in the program.
  - `check` says CONDITIONAL and prints the assumption. It refuses it only if none of the called functions can come back in such a run. Otherwise it names those that can't in lines that begin with `ATTENTION`, also functions further down, as far as it finds them. It does not notice a wrong value, a wrong register, too little stack, or an instruction such as `mrs` on only some of the ways.
  - Tell the person in the first line: the result is CONDITIONAL, on which function, and that nobody has proved the assumption.
- **You need only the part before or behind the call:** `--cut N`, where the call is instruction N. One way ends there and the next starts behind it. The step over the call is yours to prove.

For memcpy, memset and memcmp of the C library see chapter 13. (The tool itself also accepts some calls, see [Several functions](../MATRIX.md#several-functions-and-calls-between-them).) A function may also end with a plain jump (`b`) into another function. Give that function with `--callee` and prove it first. It returns to the caller of your function, so its end is your end: the step is `PathCall.jumpWorksAll` in `JointJumpArrays.lean`. Before the jump, x30 must hold the return address again, and the stack must be given back. Neither of the two functions may use vector registers. Not supported here: with `--callee`, recursion, a branch with a condition into another function, and a call for which you have neither a name nor a range; such a jump together with `--assumed` or `--library`, except into a function given with `--never`; and in every case vector instructions other than [loads, stores and MOVI](vector-registers.md), and an instruction that the library has no rule for. `listing` or `paths` refuses these and says so. The [joint claim](joint-claim.md) takes some of them, such as a jump at the end into a function of the C library. For a call or a jump through a register see [Before you stop](#before-you-stop).

### Before you stop

A refusal closes one way, not all of them. If it is a protection (see above), stop. Otherwise go through this list first, in this order. In our own trial, the four proofs by hand that showed all that was asked took an agent between 20 and 60 minutes.

1. **Is the request true?** Choose a few inputs, also 0, the largest value, NULL and an empty array. Work out by hand what the function returns, and run the program with them if you can. If one result is not what was asked for, you are done: report the input, what was asked for, and what came out. If it goes wrong only for an input that no caller is meant to pass, such as NULL, the request is not false: make that a condition, and say so.
2. **Does the message only ask for something?**
   - `add --cut 6`: run `paths` again with it. Every loop needs a cut.
   - `more than 64 ways from cut N`: add a cut behind N where several ways meet.
   - `more than 400 ways in the function`: cut where many ways meet, or take out cuts that you don't need.
   - `LEFT OUT: the way ...`: no theorem is written for that way to a call. If no input that you were asked about can take it, prove that the branch is not taken. Otherwise exclude it by a condition in your statement, and say in the letter for which inputs nothing is shown.
   - `add --callee X, or --never X`: prove `X` first, then name it. If `X` calls others, begin with the one that calls nothing. If `X` never comes back, name it with `--never`.
   - An address need not be a multiple of the size: `--any-address`, see [chapter 5](#loads-at-any-address).
   - No claim text fits: write a statement of your own, see [chapter 4](#4-which-claim-text-fits). Not together with `--callee`, see [chapter 11](#11-the-last-step-and-what-to-tell-the-person).
3. **What exactly is refused?** Run `listing` and `paths` ([chapter 5](#5-from-the-program-file-to-lean)) before you decide anything. `listing` names the instructions for which `paths` writes no step. Look at all of them, not only at the first. If the person can compile again, other [compiler flags](../MATRIX.md#compiler-flags) often avoid them. That is another program: ask first, and name the file that you proved.
   **A call or a jump through a register** (`blr`, `br`) is no reason to stop yet. Ask where the address comes from. The [joint claim](joint-claim.md) takes it if the address already stands in one of these places when your function is called:
   - in an argument, or in a field of a struct behind an argument, also of one that is reached through another struct, such as an object's table of functions: [keep](examples/keep) (a call), [ask](examples/ask) (a jump at the end);
   - in a variable of the program that your function doesn't change: [cell](examples/cell);
   - in the table of a `switch`, in the program file: [combine](examples/combine). Here nothing is assumed about another function. Not in a file that is built for BTI: `readelf -n FILE` names BTI then.

   In the first two cases you usually assume what the called function does, and the result is CONDITIONAL. The address counts as it stands when your function is called. So neither your function nor one that it calls before may change that place, and the description of an assumed function must say that it doesn't.

   `check` refuses it if the address stands in an array of pointers, in a struct behind a variable of the program or in the loader's table, or if your function gets it only while it runs, for example from an earlier call. `paths` says for each of these calls where the address comes from, and what to write for `entry` if the joint claim has a form for it.
4. **Can you prove a part?** For example only the calls in which the pointer is not NULL, or a function that this one calls. The condition must stand in the statement: `Works` has `allowed` for it, for the other claim texts write a statement of your own (again not together with `--callee`), see chapter 4. This helps if the proof is too hard. It does not help against a refused instruction, because `paths` then refuses the whole function. A call is different: `paths` leaves out the ways that come to it, and a condition that excludes them is enough. Say in the letter what is missing compared with the request. The person decides whether that is enough.
5. **Is it only Lean that says no?** An error in your proof is not a refusal. See [chapter 12](#12-when-lean-is-stuck).

**Good reasons to stop:** a protection. An instruction without a step, in a program that can't be compiled differently. A call or jump through a register that the joint claim doesn't take either. A called function that is far too large to prove. The time that the person gave you is over.

**Then report,** the first point in the first sentence: what is not proved; which instruction or message stopped you; what is proved instead, with the name of the theorem, or "nothing"; what you tried; what you only tested. With a `sorry` left, nothing is proved.

**Never make a result sound larger so that you need not stop.** "Not shown, because the function calls X" is a good answer. A theorem about something else, given as the answer to the request, is not. "I found no proof" does not mean that the function is wrong, and passed tests do not mean that it is right.

## 2. Numbers only: let the tool ask the questions

Take this way if the function takes numbers in registers, returns one number, calls nothing, and loads and stores nothing. It may have any number of loops. There are more limits, for example for a branch that uses a condition from before the loop. The tool names each when it refuses. The result must have 64 bits (`returns x0`), and the function must not use the stack (`frame 0`).

An argument can be narrower, such as `(n : (BitVec 32) @ x1)`. Your model then gets only its low bits. In `From0` it is still the whole register, and its upper bits can hold anything, so your proof must hold for every value of them.

1. Write the author file as always: the request after `--|`, the model, the `certify` line, but **no** `loop` line. End it with `models m`, **without `by`**.
2. Run the tool with `--by-hand`, in the CertiFFI folder:

```
python3 -B -m tools.walk_gen.safety.matrix --head "$(git rev-parse HEAD)" --by-hand --elf F --author NAME.lean --out OUT
```

`OUT` must be a folder that doesn't exist yet, outside the checkout. It answers `NO PROOF YET` and prints questions. The message also lists the tactics that a proof may use. All others are refused. Such a run checks nothing, also not theorems that are already in your file. So an answer NO PROOF YET says nothing about them. For `power`, which computes `x ^ n` by squaring, the main one is `Demo.power.From0 image (m x n) x n`.
- **`FromN image v x0 x1 …`** says: a call that stands at instruction N, with these values in these registers, returns `v`. There is one for the start and one for each loop.
- **`wayK`** are theorems that the tool proves for you. Each goes along one way through the code. `(next : From4 …)` leads to a loop, `(result : … = v)` to the return, `when…` are the branch conditions.

3. Prove `From0` for your model, above the `certify` line. For each loop write one theorem of your own, by induction, **for every start of a round, not only the first.** Say what holds in every round, what gets smaller in every round (the induction runs over that), and why a 64-bit counter does not wrap. In [power.lean](examples/power/power.lean) it is `rounds`: from any `r` and `x` and any `n` except 0 the loop returns `r * x ^ n`. For `n = 0` the function never enters the loop. If a loop does not end for some input that the certify line allows, the claim is false and has no proof. Don't change the model to get around that. Say so in your answer, and name the input.
4. Change the last line to `models m by`, write `exact` and your theorem after it, and run the same command again with a new `--out` folder.

The proof is about `BitVec` and `Nat` only. No machine state appears. Tactics that change what Lean reads, new axioms, `sorry`, `native_decide` and `bv_decide` are refused by name.

A pass here has the tool's normal message with one more line: "The proof came from outside and was checked. The model was not judged." Give the person the whole message, not a summary. Then you are done. The other chapters are for the long way.

If the tool answers `Tool limit or tool fault`, your proof was not judged. Don't change a claim that is right in order to get past it. Send the message and the log that it names to the owner of the tool. Then you may take the long way.

## 3. What a claim says, and what it never says

A claim text is a Lean definition in `CertiFFI/Card/Entry/CallSafety/Claim.lean`, `StructClaim.lean`, `Works.lean` or `Guarded.lean`. Most have this form:

> **If** the code is loaded at its address, the processor and the system are as the library's model wants them, and the caller supplies the memory that the text names, and x30 holds a return address below 2^55 outside the code, **then there is** a run without interruption that takes this many instructions, returns to that address, touches only the named data, and leaves this value.

`NumberLoop` and `ArrayLoop` give no number of instructions, only that there is one.

A claim text never says:
- that **every** run goes this way. For many claims two lines more prove that, see [every-run.md](every-run.md),
- anything about a call that an interrupt, a page fault or a signal stops,
- anything about the condition flags afterwards,
- that your model is what the person wanted.

**Conditions that the statement does not show.** `Called` stands for four things: the code is loaded (`Loaded`), nobody writes to it and the return address lies outside (`Env.Safe`), each address holds one instruction (`CodeDet`), and the processor is about to run the first instruction in the state that the library expects (`At`). `At` contains the most: the program runs in 64-bit user mode, no interrupt is pending, the system does not pass interrupts on to a guest (so programs inside a virtual machine are not covered), debugging is off, the processor has LSE2 but not MTE2, and alignment checking is off. That is not all of it. The words "What a pass means and assumes" in [MATRIX.md](../MATRIX.md) are the full list. Name the conditions in your letter, also those that the statement hides behind these four names.

## 4. Which claim text fits?

```
python3 -B -m tools.open_door.listing --elf F --function NAME --out work
```

It prints the claim texts that it knows with `possible`, `possible if`, `weaker` or `no`, and why. After `possible if` stands what you must check yourself. A `no` rests on a rough reading and can be wrong. It does not know every text of the library. Read the definition of each `possible` one in the library. The two that you need most:

| Claim text | For a function that |
|---|---|
| `Claim.Scalar bits code [] kept result steps value` | takes numbers in registers, returns a number, and touches no data |
| `Claim.ReadsBlocks bits code blocks kept result steps value` | reads structs behind pointers, returns a number, and stores nothing |

- `bits`: the width of the result, 64 for `uint64_t`.
- `kept`: registers from this number on are as before when the function returns. It must be larger than the number of every register that is different then. A register that the code saves and puts back doesn't count. At most 18. `check` refuses a larger number.
- `result`: the number of the result register, normally 0. `check` refuses a number above 30. For 2 to 30 it prints a line, for C returns integers and pointers in x0, or in x0 and x1.
- `steps`: how many instructions run, with the return. It may depend on the input.
- `value`: your model, applied to the input.

**Loops are fine.** The text says nothing about how the code works. `draw` uses `ReadsBlocks` with a loop.

**If the function calls `malloc`, `free` or `strlen`, or needs several of these things at once,** take the joint claim: [joint-claim.md](joint-claim.md).

**If no text fits, write a statement of your own.** First send it to the person in plain words, and ask. If you can't ask, you may go on. Then the first paragraph of the letter gives this statement in plain words, says that nobody has agreed to it, and says what the request asks for and this statement does not say. Never call the result agreed, or a pass.

A statement of your own must say all of this. What is missing must be named in the letter:
- what the function returns or writes,
- that all other memory is unchanged,
- which registers are kept,
- that it returns,
- every condition on the caller.

[set_b](examples/set_b/Proof.lean) shows one, built only from words of the library (`Claim.Called`, `Claim.Returns`, `atState`).

### Pointers that are read from memory

There are two ways. You can try the command `memory`: it writes the statement and proves the loads and stores, see [memory.md](memory.md). Or do it by hand: `listing` names `Works` for this, with `possible if`. How to fill it in and prove it by hand, with NULL and with stores through the pointer: [followed-pointer.md](followed-pointer.md), examples [ahead](examples/ahead) and [touch](examples/touch). If `Works` doesn't fit, write a statement of your own, as in [set_b](examples/set_b/Proof.lean), see chapter 4.

If the function writes, say also which blocks must not overlap. If a pointer may be null, or a size may be too small, and the code tests this before the load, write the condition on the memory as `test passed → ...`. Otherwise your theorem says nothing about the calls that the test is there for.

## 5. From the program file to Lean

```
python3 -B -m tools.open_door.listing --elf F --function NAME --out work
python3 -B -m tools.open_door.paths --elf F --function NAME --out work
```

The first writes `work/OpenDoor/NAME.lean` with `OpenDoor.NAME.code`. **Your theorem must be about this `code`.** Don't type instructions yourself, and don't edit these files.

The second writes `work/OpenDoor/NAME/Paths.lean`: one theorem `pathK.body` for each way through the code. It prints the list. For `draw`:

```
path0: from 0 to return at 6, instructions 0 1 6; 1 -> 6
path1: from 0 to cut 2, instructions 0 1; 1 -> 2
path2: from 2 to cut 2, instructions 2 3 4 5; 5 -> 2
path3: from 2 to return at 6, instructions 2 3 4 5 6; 5 -> 6
```

Instructions are counted from 0. A loop needs a **cut**, an instruction that every round passes. Without it the command stops and says which one to add: `add --cut 2`. Run it again with that option.

Each `body` theorem looks like this (`sum_ab`):

```lean
theorem body … (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) (t : StateSnap) (lo0 hi0 : BitVec 64)
    (span0 : SpanAt P (baseOf t.g t.sp 0 + BitVec.ofInt 64 0) 16 8)
    (perm0 : ReadOK s t.V (baseOf t.g t.sp 0 + BitVec.ofInt 64 0) 16 (SvebM1b.pair16 lo0 hi0)) :
    RecordedContractN plan E P 2 (site img 0) (site img 2) (atSnap s t) (atSnap s (out img t lo0 hi0))
```

- `t` is a snapshot: `t.g` the registers, `t.sp`, `t.fl` the flags, `t.V` the memory. `out …` is the snapshot at the end of the way, `afterI …` the one after instruction I.
- `spanI`: the bytes that instruction I touches lie in the allowed data `P`.
- `permI`: these bytes can be read and hold this value (or can be written).
- `guardI`: the branch at instruction I goes this way.
- The last instruction, the return, is **not** in it. `Finish.atRet` adds it, so the number of steps is one more.

You prove the `span`, `perm` and `guard` conditions and say what `out` holds. The generator has done the rest.

**Let `plain` say what each instruction does.** `out` and `afterI` are written in terms of the processor model, which are hard to read. Run `paths` first, then this command with the same options:

```
python3 -B -m tools.open_door.plain --elf F --function draw --cut 2 --out work
```

It writes only `work/OpenDoor/draw/Plain.lean`, with theorems in ordinary values. Lean checks them. Don't edit the file. If you ran `states` before, run `paths` again first: `plain` and `states` can't be used together. Write `public import OpenDoor.draw.Plain` into your `Proof.lean`.
- `pathK.afterI_g`, `_sp`, `_fl` and `_V` give the registers, the stack pointer, the flags and the memory after instruction I, from those before it. For `draw`, `path2.after3_g` says: `(after3 img t).g = (after2 img t).g.setIfInBounds 1 ((after2 img t).g[1] - 1#64)`.
- `pathK.guardI_iff` says the same about the condition `guardI` of a branch.

At the end it counts the different instructions, for `draw`: `6 plain, 0 not plain`. Behind that it names those that it did not write: `NOT PLAIN` if the term of the model stays, with the comment `-- No plain form` in the file, and `NOT HERE` if the file has no line for them at all, such as the return. Returns, calls and vector steps have no such theorems. What the function should do, and the proof of it, are still your work. Chapter 8 shows a proof with `plain`; more in [the page of the tools](../../tools/open_door/README.md).

**Let `steps` turn each path into ONE step.** With `body` you still go through all the states in between. After `paths` and `plain`, run:

```
python3 -B -m tools.open_door.steps --function draw --out work
```

It writes `work/OpenDoor/draw/Steps.lean`. Lean checks it like every other file. Compile it after `Plain.lean`, and write `public import OpenDoor.draw.Steps` into your `Proof.lean`.
- `pathK.step` is `body` in ordinary values. Its conditions and its result speak only of the start `t` and of the values that were read (`d5` is what the load at instruction 5 gives). For `draw`, path 2 is one round of the loop. Its only condition is `t.g[1] ≠ 1#64`. If the function signs its return address, `step` has the same conditions on the key and the link register x30 as `body`, and `lr0` stands for the return address after instruction 0, if that one signs or checks it; the number is that of the instruction.
- `pathK.regs` is the register file at the end. `regs_J` gives register J, here `(regs t)[0] = (t.g[0] + (t.g[0] <<< 2)) + 1#64`. `regs_other` says that all other registers are as before. `memI` is the memory after the store at instruction I.

You use it like `body`. Two paths are joined with `.seq`.

**Steps belong into the proof, never into the statement.** What your theorem says about the function must be there in your own plain words. A reader can't judge `regs` or `memI`.

The last line says how many paths have a step. If it isn't all of them, the exit code is 3, and the lines above name the instruction that stopped it; for those paths use `body`. If the new `Steps.lean` differs, the one before is kept as `Steps.lean.old`, only one step back. The command takes only function names of letters, digits and `_`. The file allows itself 2,000,000 heartbeats. If you copy a step into a file of your own, Lean's normal limit of 200,000 counts there, unless you set another.

**Compile in this order,** because each file needs the one before: `NAME.lean`, `NAME/Paths.lean`, `NAME/Plain.lean` and `NAME/Steps.lean` if you made them, `NAME/Proof.lean`, `NAME/Example.lean`. A further file (see chapter 11) comes before the files that import it. The command in chapter 11 does all of it. While you work on one file, compile only that one:

```
L=$(lake env printenv LEAN); P=$(lake env printenv LEAN_PATH)          # once, in the CertiFFI folder
cd work && LEAN_PATH=$P:$PWD $L OpenDoor/NAME/Proof.lean -o OpenDoor/NAME/Proof.olean
```

Measured: `Paths.lean` took 10 to 250 seconds (the long ones have loops), `Proof.lean` 4 to 10, `Example.lean` 14 to 30. Lean needed up to 6 GB of memory. `check --library` for `put` needed 6.8 GB, much of it for files of the library. Lean's option `-M` counts both. In its seal `check` has a limit of its own, which does not count the files of the library (chapter 11). If you set `-M` in your own runs, take `-M 12000`. We have not tried a computer with only 8 GB.

**Compile less often.** In our trial, most of the computer's time went into compiling the same file again after an error, in one case 23 of 36 runs failed.

- Compile `NAME.lean` and `Paths.lean` once. Don't use `check` to look for errors: it compiles everything again.
- Compile the statement first, with `sorry` as its proof. A mistake in it then costs one run.
- Make many small theorems, for example one for each register that you need. Lean goes on after an error, so one run shows you an error in each of them, not only the first. Repair all that you understand before the next run.

You don't need to write a step for each instruction yourself. The library has about 100 step theorems (`step...Timed` in `CertiFFI/Card/Walk`), and `paths` puts the right ones together for each way through the function.

**An instruction that `paths` does not take.** `listing` says at once: "`paths` does not write the step proof for this instruction with these operands". The same instruction can be fine with other operands. `ldr x2, [x0, #8]` is, `ldr xzr, [x0, #8]` is not. Don't edit the generated files to get around it.

**`brk`.** Compilers write it for `__builtin_trap()`, and often behind a call that never comes back. `listing` names it, but it has no step, so no proof can go through it. There are three cases:

- It stands behind a call that never comes back. Name that function with `--never`, or with `--exit` if the statement ends there. An ordinary call counts as one that comes back.
- A way leads to it, as in `if (!p) __builtin_trap();`. `paths` then leaves out every way that ends at the `brk` (`LEFT OUT`) and prints a line `TRAP`. Your statement must exclude the calls that come there, here by a condition that `p` isn't NULL, or your proof must show that the branch is never taken. `check` prints the line `TRAP`, too: a reader must know that the result doesn't say that the function never stops at a trap.
- The same, but the statement is to say when the call gets there. Give the number of the instruction with `--trap`, and use the joint claim: [A function that can arrive at a trap](joint-claim.md#a-function-that-can-arrive-at-a-trap).

None of the three works yet if the function, or one that it calls, uses vector registers: Lean then refuses the file of `paths` at `theorem keeps`.

`paths` still refuses a `brk` that it meets in a called function, one to which a jump through a register could lead (for the jump of a `switch`, give its whole table with `--constant`), and a function in which every way comes to a `brk`.

### Loads at any address

`listing` and `paths` ask for an address that is a multiple of the size. That is right for fields of a struct. Code that reads files or messages often loads a number from any address, for example with `memcpy`. Then give `listing`, `paths` and `check` the number of the instruction that loads or stores, as the listing counts them:

```
python3 -B -m tools.open_door.listing --elf F --function NAME --any-address 0 --out work
```

It works for loads of 16, 32 or 64 bits with a constant offset (`ldr`, `ldrh`, `ldrsh`, `ldrsw`, and `ldur`, `ldurh`, `ldursh`, `ldursw` for an odd distance such as `memcpy(&v, p + 1, 4)`), for the same loads with an index register (`ldr w0, [x0, x1, lsl #2]`), for `ldr` with post-increment, for `ldp` with a constant offset, and for the stores `str`, `stur`, `strh` and `sturh` with a constant offset. With the joint claim it works for `ldrh` with post-increment, too, but `ldrh`, `ldrsh` and `ldrsw` with an index register, and `ldp`, are refused there. Every other kind of load or store is refused with this option, for example `strh` with an index register and a store with post-increment. Compilers also join two byte reads into one `ldrh` or `ldurh`, sometimes at an odd distance. Without the option, `listing` asks for an alignment that C doesn't promise. If two such loads start from one pointer, at an even and at an odd distance, no call meets both conditions. `listing` and `paths` then print a WARNING with the two instructions. That way can't be proved with these files. The listing's theorem about alignment is then called `aligned_except` and names the exceptions.

**With the joint claim (`--joint`)** the header names these instructions, too: the loads in `unalignedLoads`, the stores in `unalignedStores`. The claim then says itself which instructions ask for no multiple, and `check` prints each with its place in the file. The memory in the header keeps its own conditions: see [joint-claim.md](joint-claim.md#loads-and-stores-at-any-address). If header and option name different instructions, `check` refuses.

Don't leave the alignment condition in when a caller can pass any address: the proof is then right, but it says nothing about those calls.

### The stack

`paths` reads loads and stores of one register of 32 or 64 bits on the stack: `str` and `ldr` with a constant offset, `stur`, `ldur`, and a register that is saved with write-back, as in `str x19, [sp, #-32]!` … `ldr x19, [sp], #32`; also pairs with `stp` and `ldp`. For 1 and 2 bytes on the stack it writes the steps of `strb`, `ldrb`, `strh` and `ldrh` with a constant offset, and of `sturb`, `ldurb`, `sturh`, `ldurh`, `ldursb` and `ldursh`. It also writes the step of `str` that moves SP afterwards, and `str` with write-back may store `xzr`. Refused on the stack: `strb`, `ldrb` and `strh` that move SP, `strb` and `ldrb` with an index register, `ldr` that moves SP before, and `ldr xzr, [sp], #16`. Each one adds a condition `stackOK … 31` to the path: SP is a multiple of 16 there. If a distance is no multiple of 16, the proof gets stuck at the next access on the stack: that is the program, not you. Say in the letter how many bytes below SP must be there and writable, and that SP is a multiple of 16. A proof doesn't show that the function lowers SP before it writes below it. C's calling rules forbid such writes, because a signal handler can overwrite these bytes at any time. Our claims don't cover signal handlers. So look at the code yourself.

## Try it first

A mistake in a model can cost a day of proof. Give the compiled function and your model the same calls first. One difference tells you where to look. Many agreements prove nothing.

Use a little-endian AArch64 Linux machine with gcc, Python 3 and Lean on the path. **Only use files you trust.** This runs the program's own instructions and your Lean text. A separate process and a time limit help with crashes and loops. They do not protect you from hostile code. Loading a shared library can run its constructors.

The trial needs a description for `memory`. It cannot take a statement of your own.

Suppose `mid` adds two unsigned numbers of 32 bits and halves the sum. Write `mid.mem` as in [memory.md](memory.md).

```
struct Pair size 8 align 4 [a : U32 @ 0, b : U32 @ 4]
memory (pair : roStruct Pair @ x0) returns U32 @ x0
```

Write `Model.lean` with just your definitions. Leave off the imports, namespace and proof. The command supplies the same structures as `memory`. Use the very `model` you mean to give to `Claim`.

```lean
def model (m : Mem) : BitVec 32 :=
  BitVec.ofNat 32 ((m.pair.a.toNat + m.pair.b.toNat) / 2)
```

```
python3 -B -m tools.open_door.try_model --elf F --function mid --memory mid.mem --model Model.lean --dir work --calls 20000 --seed 1
```

For `a = 1` and `b = 4294967295` the machine can give 0 where this model gives 2147483648. The sum in the program wraps **before** the division. Now look at the request, not at the program. If the average was asked for, the program is wrong: say so. Only if the request wants the sum to wrap, change the model.

| Exit | Meaning |
|---|---|
| 1 | A difference. The command tries shorter arrays and smaller numbers before it prints the call. A fault or a call that does not return in two seconds counts too. If a smaller call hangs or the trial runs out of time, you get the best difference so far. Look at the description as well as the program and the model. |
| 0 | For example, `20000 calls, no difference. This is no proof.` Then come the greatest array length tried (in elements), the number rejected by `requires`, and counts for empty arrays, NULL and the most frequent results. Numbers print as unsigned bit patterns. If every call gave one and the same result, the command says so. Exit 0 here has nothing to do with exit 0 of `check`. In the letter these calls do not count as a proof. |
| 2 | Could not try, or too few candidates met the conditions. The command tries up to 50 times the requested count and reports how many qualified. For a typing error in `Model.lean`, look for Lean’s message and the line in your file. |

**Never change the model only because the program gives something else.** Then the proof would only say that the program does what it does.

The defaults are 2000 calls and seed 1. The first calls include limits of the types, equal arguments, short lengths and positions at either end. For variable arrays the command also offers lengths around 16, 32 and 64, both in elements and in bytes. For eight-byte elements it tries 7, 8 and 9 around 64 bytes. A short run can stop before these cases. Conditions may rule them out.

Then come random calls. One in four draws counts up to 200 before multiplication, limited by the space and field width. Shorter counts are more likely. The other calls use 0 through 16. Signed lengths can also be negative. Fixed lengths stay fixed. On about half of the random calls with arrays, plain fields and arguments come from zero through one past an array length in that call. Use an array of `U8` for bytes of text. Include a terminating zero in its length if the function can read that far. The generator does not promise a zero byte.

Lean runs once. It computes `requires` and the model. A condition must be decidable by computation. A long enumeration can time out. For each accepted call the command places every area just before an inaccessible page, then just behind one. Addresses can change. Both placements must meet the conditions. The command compares the requested result bits, fields, arrays, unnamed bytes, x19 through x29, sp and d8 through d15. It puts arbitrary bits in unused argument registers and above narrow arguments. Before each call it fills a separate stack below sp with a changing nonzero byte. This stack has at least 65536 bytes and covers the declared `stack` size.

**A difference that says nothing.** `requires` cannot speak about single elements. If your request needs a sorted array or a zero at the end, the trial cannot be told so: a difference on such a call says nothing. Look at the call first.

**What can slip through.** A read can jump over a guard page. A store of the same value leaves no trace. This compares the final contents. It cannot tell whether an `outArray` was read before it was filled, or how much stack was used. Areas always lie apart in the trial. A statement may allow read-only areas to overlap. The trial never tries that. Other memory and other lengths may behave differently. A seed does not fix the addresses chosen by Linux. The command does not list unexecuted instructions. Tracing individual steps would cost too much time.

Use a fixed static program, a shared library or a dynamic program. The last runs the trial before `main`. Give direct calls in the same file with `stack … calls …`. Give tables of a fixed program with `constants`. In a file that Linux loads at any address, the trial refuses `constants` and a function that ends with a jump to another function. The trial takes the load address from the file and loader. It does not decide whether you need `signed` or `anywhere` for the proof. It refuses unknown instructions (for example loops that the compiler turned into vector code, usual from `-O3` on), indirect calls, stubs, system calls, `tpidr_el0`, recursion, `assumes`, variables of the program, arguments at `sp`, an array that ends at a pointer, a pointer picked from a table by an index, and a function that both makes a call and takes a table address itself. An area has room for 65536 bytes. The limits are two seconds for one native call and 55 seconds for the trial.

## 6. One load and one return

Copy [sum_ab/Proof.lean](examples/sum_ab/Proof.lean) and change it. Its three parts are the same in every proof. Begin each file of yours as it does: `module`, then `public import` for each import, then `@[expose] public noncomputable section`. Without `module` Lean also loads all proofs of the library, 2.9 GB more for each file. A file with `module` can only import files that have it. So a proof with the joint claim (example `text_size`) can't begin like this yet. If Lean says so about a `Memory.lean` from an older version, run `memory` again.

**1. The statement.** Describe the struct, write the model, apply the claim text.

```lean
/-- x0 points to a struct of 16 bytes at a multiple of 8. Field a: 8 bytes at 0. Field b: 8 bytes at 8. -/
abbrev block : Claim.Block := ⟨0, 16, 8, [⟨0, 8, 1⟩, ⟨8, 8, 1⟩], false⟩
def model (a b : BitVec 64) : BitVec 64 := a + b
theorem result : Claim.ReadsBlocks 64 code [block] 2 0 (fun _ _ => 3) (fun _ x => model x.1.1[0] x.1.2.1[0])
```

A block is ⟨register, size, alignment, fields, may be null⟩, a field ⟨offset, size in bytes, number of elements⟩. **List every field of the struct.** The contents `x.1` are nested pairs: field 0 is `x.1.1[0]`, field 1 `x.1.2.1[0]`, field 2 `x.1.2.2.1[0]`, field 3 `x.1.2.2.2.1[0]`.

**2. Registers** (chapter 8).

**3. The proof.** For a struct, `given : Claim.BlockGiven block s x.1` supplies everything about memory:

| You need | You write |
|---|---|
| field K holds its value | `given.holds.1 0 (by decide)` for field 0, `given.holds.2.1 0 (by decide)` for field 1, `given.holds.2.2.1 0 …` for field 2, `given.holds.2.2.2.1 0 …` for field 3 |
| `permI` for one field at offset `off` | `given.load (by decide) field` |
| `permI` for `ldp` of two 8-byte fields | `given.load (by decide) (Claim.pairX a b)`; for 4-byte fields `Claim.pairW a b`. `a` and `b` are the two fields that hold their values, in any place of the struct: for fields 2 and 3 at offset 16, `given.holds.2.2.1 0 (by decide)` and `given.holds.2.2.2.1 0 (by decide)`, and the address ends in `BitVec.ofNat 64 16` |
| `spanI` | `given.span inside (by decide) (by decide) (by decide)` |

Both talk about the address `Claim.arg 64 s 0 + BitVec.ofNat 64 off`. `Paths.lean` writes `baseOf t.g t.sp 0 + BitVec.ofInt 64 off`. So prove first that they are equal (`addr` in the example) and `rw [addr]`. If an earlier instruction has written a register, show that the address register is unchanged: `same0` in [total](examples/total/Proof.lean).

Then `path0.body …` gives the run up to the return, and `Finish.atRet (i := index of ret) …` adds the return.

### Two errors that we met several times

- `rw [addr]` inside the arguments of `path0.body` can fail with "Did not find an occurrence of the pattern", although the term looks the same. State the condition before it as a `have` with the words `path0.after0 image ...`, as in the examples.
- `maximum recursion depth` with a value that an instruction computes, for example the page of an `adrp`: don't use `congr` or `simp` on the whole register file. State the value as a theorem of its own, for ALL registers and SP, and put it in with `congrArg`:

`PAGE` stands for the value that the `adrp` computes in your program. Write it in hexadecimal, with `#64` at the end. The other numbers in this block are those of our example.

```lean
theorem pageValue (g : Vector (BitVec 64) 31) (sp : BitVec 64) :
    KitL1.addrRelU true (AddressRelative.Adrp.operands ⟨0, 0, 1⟩) (snapRegs (site image 1) g sp 0#4) = PAGE :=
  (show _ = Sail.BitVec.updateSubrange (site image 1) 11 0 0#12 + 0#64 from rfl).trans (by decide +kernel)

have w1 : (path0.after1 image t).g = (path0.after0 image t).g.setIfInBounds 1 PAGE :=
  congrArg (fun z => (path0.after0 image t).g.setIfInBounds 1 z) (pageValue _ _)
```

The same error, or `excessive memory consumption`, comes from `rfl` for an equation such as `(path0.after0 image t).g = t.g` after an instruction that moves SP: Lean compares the whole states first. `dsimp only [path0.after0, ByteAccess.savePair]` ends in the same `rfl`, so it fails in the same way. `rw [path0.after0, ByteAccess.savePair]` does not: in one proof Lean was stopped at 12 GB of memory before, and needed 4.6 GB after. `simp only` with the same names can fail in this way, too. Never let Lean compare two whole states. State one small equation for each state and each part (registers, SP, memory), for any SP, and rewrite with them: `snap_regs` and `snap_memory` in [one](examples/one/Proof.lean).

## 7. Find lemmas

1. The table in chapter 8 and the file [Values.lean](Values.lean).
2. The core list and the search:

```
python3 -B -m tools.open_door.index build --out index
python3 -B -m tools.open_door.index find index WORD --core
```

3. In Lean: `#check @Finish.atRet` prints a statement.

Look at the statement, not only at the name. Don't invent names. If a search finds nothing, look in the examples for the same instruction.

## 8. From registers to the model

**Use `plain` first (chapter 5).** It has done the step from the processor model to ordinary values for most instructions. You need the tables below for the others, and for a proof without `plain`. One round of the loop in `draw`, with `Plain.lean`:

```lean
theorem after0 (t : StateSnap) : (path2.out image t).g[0] = next t.g[0] := by
  change (path2.after5 image t).g[0] = _
  simp [path2.after5_g, path2.after4_g, path2.after3_g, path2.after2_g, next]
  bv_omega

theorem after1 (t : StateSnap) : (path2.out image t).g[1] = t.g[1] - 1 := by
  change (path2.after5 image t).g[1] = _
  simp [path2.after5_g, path2.after4_g, path2.after3_g, path2.after2_g]
```

`after5` is the last state of this way; `out` is another name for it. [draw/Proof.lean](examples/draw/Proof.lean) proves the same two theorems by hand. We put these two in their place, and `others` and `again` in the same way: `check` gave exit 0. This way has only four instructions. On a long one, use `rw` with only the steps back to the last write of your register, as [the page of the tools](../../tools/open_door/README.md) shows.

`Paths.lean` writes each result as a term of the processor model, for example `(AddSubShift.result false false ⟨1, 0, 0, 0, 1, 0⟩ (KitL1.onGpr g)).1`. One library lemma turns it into an ordinary value, here `g[1] + g[0]`. [Values.lean](Values.lean) has one checked line for each of the common instructions. Copy the line and change the register numbers.

| Instruction (64 bits) | Lemma | Value |
|---|---|---|
| `add x, x, x{, lsl #k}` | `Scalar.addLslX` | `g[n] + g[m] <<< k` |
| `add x, x, x, lsr #k` | `addLsrX` in [room/Proof.lean](examples/room/Proof.lean), copy it | `g[n] + g[m] >>> k` |
| `sub x, x, x` | `Scalar.subRegX` | `g[n] - g[m]` |
| `add` / `sub` with a constant | `Transfer.addImm` / `Scalar.subX` | `g[n] + c` / `g[n] - c` |
| `mul`, `madd` | `Scalar.mulX`, `Scalar.maddX` | `g[n] * g[m]`, `g[a] + g[n] * g[m]` |
| `and`, `orr`, `eor` | `Scalar.andX`, `.orX`, `.xorX` | |
| `mov x, x` | `Transfer.copyX` | `g[m]` |
| `ldr x`, `ldr w` | `Transfer.loadX`, `Transfer.loadW` | the value; for `w` extended with zeros |
| `str x` | `Versions.storeReg` | `g[r]` |

For a lemma that you copy, take the `import` and `open` lines at the head of `Values.lean` too.

| Instruction (32 bits / halfword) | Lemma | Value |
|---|---|---|
| `add w, w, w{, lsl #k}` | `Values32.addRegW` / `addLslW` in [Values.lean](Values.lean), copy it | `(g[n].setWidth 32 + g[m].setWidth 32 <<< k).setWidth 64` |
| `sub w, w, w{, lsl #k}` (also `subs` value) | `Values32.subRegW` / `subLslW` in [Values.lean](Values.lean), copy it | `(g[n].setWidth 32 - g[m].setWidth 32 <<< k).setWidth 64` |
| `add` / `sub` / `subs` `w, w, #c` (value), without `lsl #12` | `Values32.addImmW` / `subImmW` in [Values.lean](Values.lean), copy it | `(g[n].setWidth 32 ± c).setWidth 64` |
| `and w, w, w` | `Values32.andRegW` in [Values.lean](Values.lean), copy it | `(g[n].setWidth 32 &&& g[m].setWidth 32).setWidth 64` |
| `and w, w, #mask` | `Values32.andImmW` in [Values.lean](Values.lean), copy it | `(g[n].setWidth 32 &&& mask).setWidth 64` |
| `movz w, #0` / `movz w, #c` / `movn w, #c` | `Scalar.zeroW`; `Values32.movzW` / `movnW` in [Values.lean](Values.lean), copy it | `c#64` / `(~~~c#32).setWidth 64` (upper 32 bits 0); `c`: the constant, already shifted if the instruction has `lsl #16` |
| `movk x, #c` / `movk w, #c` | `Values32.movkX` / `movkW` in [Values.lean](Values.lean), copy it (`movkW` needs `read32`, too) | 16 bits are new, the others stay. If the value before is known, `decide +kernel` computes the result. Not with `change` or `rfl`: [slow-proofs.md](slow-proofs.md), cause 7 |
| `cmp w, w` / `subs w, w, w` (flags) | `Values32.cmpRegW` in [Values.lean](Values.lean), copy it | `FlagValue.arithmetic true (g[n].setWidth 32) (g[m].setWidth 32)` |
| `cmp w, #c` / `subs w, w, #c` (flags), without `lsl #12` | `Values32.cmpImmW` in [Values.lean](Values.lean), copy it | `FlagValue.arithmetic true (g[n].setWidth 32) c` |
| conditions after 32-bit `cmp` / `subs` | `CompareValue.sub_eq`, `.sub_ne`, `.sub_hs`, `.sub_lo`, `.sub_hi`, `.sub_ls`, `.sub_ge`, `.sub_lt`, `.sub_gt`, `.sub_le` with `(.inl rfl)` | `decide (a = b)`, `a < b` (unsigned), `a.toInt < b.toInt` (signed), … |
| `ccmp w, w` / `ccmp w, #c` | `CompareValue.compare_eq`, then `CompareValue.both` (`&&`) or `CompareValue.either` (`\|\|`) | `decide (p ∧ q)` or `decide (p ∨ q)` |
| `csinc w`, `cset w`, `cinc w`, `csel w` | `FlagValue.select_eq`, then `CompareValue.csincW`, `.cset … false`, `.cincW`, `.cselW` | widened `BitVec 32` choice; `cset`: `if p then 1#64 else 0#64` |
| `csinv w`, `csetm w` | `FlagValue.select_eq`, then `CompareValue.csinvW`, `.csetm … false` | widened `BitVec 32` choice; `csetm`: `if p then 0xffffffff#64 else 0#64` |
| `ldrh w`, `ldurh w` | `Transfer.loadW _ (by decide)` | `d.setWidth 64` (zero-extended) |
| `ldrsh w`, `ldrsh x` | `Transfer.loadSW _ rfl`, `Transfer.loadSX _ rfl` | `(d.signExtend 32).setWidth 64`, `d.signExtend 64` |
| `cmp` write to `wzr` / narrow 32-bit or 16-bit result | `Claim.Memory.set31`, `Claim.Memory.narrow32` (`MemoryValues`); `BitVec.setWidth_setWidth_of_le`; `CompareValue.lowWord`, `WordResult.low_widen` | `g`, `x`, `d.setWidth 32` |

**The method.** State what one register holds afterwards, and prove it from the last write back to the first:

```lean
theorem after1 (t : StateSnap) : (path2.out image t).g[1] = t.g[1] - 1 := by
  change (((t.g.setIfInBounds 0 _).setIfInBounds 1 (…)).setIfInBounds 0 _)[1] = _
  rw [Scalar.kept _ (by decide) (by decide), Scalar.written _ (by decide) rfl, …]
```

- `change` writes out the list of writes. Take it from `after…` in `Paths.lean`. Put `_` for what doesn't matter.
- `Scalar.written`: the register was written just now. `Scalar.kept`: the last write went to another register.
- A lemma such as `Transfer.copyX` can leave `(path2.after7 image t).g[0]` in the goal. The next `rw` doesn't find its pattern there. Write the list of writes out again with a second `change`.
- Use `bv_omega` for equations with `+`, `-` and constant factors or shifts. `bv_decide` is not allowed, because it adds an axiom.

**Name a late state first. This is the normal way, not a repair.** As soon as the goal names a state such as `(path1.after42 image t).g`, write this line before every `change`, `show` or `exact`:

```lean
  -- h : (path1.after42 image t).g[6] = n
  generalize (path1.after42 image t).g = v at h ⊢
  change condHolds 13#4 (FlagValue.arithmetic true (v[6].setWidth 32) 0#32) = false
  rw [h]
```

Without it Lean may unfold all 42 states before this one. In one proof, Lean stopped after 119 s without this line and needs 4 s with it. For a fact about the memory of a late state, unfold by name instead: `simp only [path1.after42, path1.after41, …]`.

**A line that takes more than one second: write it in the fast form before you go on.** The next line like it, some steps later, can take several times as long (1.7 s, 13 s, 44 s in one proof). `set_option profiler true in` in front of the theorem shows the slow lines. More causes, each with its cure: [slow-proofs.md](slow-proofs.md).

**All arithmetic wraps.** `a + b` in `BitVec 64` is the sum modulo 2^64. Put this into the letter.

### Memory

`wordView V p n d` says: in the memory `V`, the `n` bytes from `p` on hold the number `d`, lowest byte first. The names stand in `CertiFFI.Card.Entry.CallSafety.Versions`, except where the table says otherwise.

| You have | You want | Lemma |
|---|---|---|
| single readable bytes | one readable number | `joined` in [read32](examples/read32/Proof.lean), made from `View.packWord` |
| two neighbours of any size | one number | `Claim.Memory.wordView_join`, import `CertiFFI.Card.Entry.CallSafety.WorksRules` |
| one number | a part of it | `wordView.lane` |
| a store | the place holds the value | `wordView.ofPatch` |
| a store | every other byte is as before | `Effect.ofWord`; for one byte `outside` in [mark](examples/mark/Proof.lean) |
| a value, then a store elsewhere | the value is still there | `(Effect.keep ... apart)` with `wordView.carry`, import `CertiFFI.Card.Entry.CallSafety.VersionSnapshots` |
| two places at fixed distances from one address | they are apart | `Apart.offset` |
| two blocks that don't overlap | parts of them are apart | `Apart.subranges` |

## 9. Branches, stores, loops, the stack

Example: [draw/Proof.lean](examples/draw/Proof.lean).

**Branches.** Each way has its `guard`. Prove what the test means in values, then split with `by_cases` and use the way that fits.
- `cbz`: `CompareValue.cbzX`. `Paths.lean` writes `= true` for the branch taken.
- `cmp` or `subs`, then `b.ne` and so on: the flags are `FlagValue.arithmetic true a b`, and `CompareValue.sub_ne`, `.sub_lo`, `.sub_lt` … say what the condition means (`again` in the example). First bring the number into the form `1#4`: `change condHolds 1#4 _ = _`.

**Loops.** Say what holds before each round (`Inv`), with `k + 1` rounds left:
- the counter holds `k + 1`,
- the result register holds the model after the rounds done so far,
- every register that a round reads but doesn't write still holds its value,
- the stack pointer and the registers that the loop doesn't write are as they were when the loop began, and so is the
  memory, if the loop writes nothing. If it writes: say what the rounds done so far have written, and that the rest is
  as it was.

Then prove three things: the way into the loop gives `Inv` for the first round, a round leads from `Inv (k+1)` to `Inv k` (`back`), and the last round leads from `Inv 0` to the result (`last`). `RecordedContractN.dowhile` puts the rounds together and `.seq` puts the entry in front.

`dowhile` wants the last round to have as many instructions as the others. `paths` shows whether that is so: count the instructions of the two ways. The return at the end of the last way doesn't count. If the numbers differ, copy this lemma and use it in place of `dowhile`:

```lean
/-- `k` rounds of `D` instructions each, then a last one of `L`. -/
theorem roundsThen {plan : AccessPlan} {E : Env} {P : BitVec 64 → Prop} {pc next : BitVec 64} {Q : State → Prop}
    (inv : Nat → State → Prop) (k D L : Nat)
    (back : ∀ i < k, RecordedContractN plan E P D pc pc (inv (i + 1)) (inv i))
    (last : RecordedContractN plan E P L pc next (inv 0) Q) :
    RecordedContractN plan E P (k * D + L) pc next (inv k) Q := by
  induction k with
  | zero => simpa using last
  | succ k ih =>
    rw [show (k + 1) * D + L = D + (k * D + L) by rw [Nat.succ_mul]; omega]
    exact (back k (Nat.lt_succ_self _)).seq (ih fun i hi => back i (Nat.lt_succ_of_lt hi))
```

A model for "do this `n` times" is `Nat.repeat step n.toNat start`. `Nat.repeat f (n+1) x` is `f (Nat.repeat f n x)` by `rfl`.

If zero rounds are possible, there is a separate way that skips the loop. Prove it too. Its number of steps mostly doesn't fit the formula of the loop. Then write both into the statement:

```lean
def stepCount (n : BitVec 64) : Nat := if n = 0#64 then 4 else 5 + 3 * n.toNat
```

Split with `by_cases none : n = 0#64`. Prove the run up to the return in both cases, each with `stepCount n - 1` steps, and use `Finish.atRet` once at the end. Its last condition is then `by unfold stepCount; split <;> omega`. In the example, say what `stepCount` is with `by decide +kernel` and rewrite with it.

**The letter must say:** Linux interrupts a program many times per second. A call with many rounds will almost surely be interrupted, and then the theorem says nothing about it.

**Stores.** The condition is `WriteNormalOK E s address size`. After the store the memory is `patch …`. `Versions.wordView.ofPatch` says that the place holds the value, `Versions.Effect.ofWord` that every other byte is as before. Example: [set_b](examples/set_b/Proof.lean).

With several stores the memory is one `patch` around the other, the last store outside. Go from the outside in: the last store with `ofPatch`, each earlier one with `ofPatch` and then `carry` over the later stores. Example: [mark](examples/mark/Proof.lean).

**The function's own stack.** The claim is `Claim.Frame`. Go in four steps, as [one](examples/one/Proof.lean) does: SAVE (the slot holds the caller's register after its store), USE (the slot of the local number holds it), KEEP (a store beside a slot leaves it as it is), RESTORE (the last load brings the old value back, and SP is as at the start). The lemmas are in `CertiFFI.Card.Entry.CallSafety.FrameSlots`. The caller promises nothing about what the stack bytes hold, so a slot is known only from its store on.

**Tables in the program file:** [program-data.md](program-data.md).

Not shown here, because we have not tried it: 8-byte loads at any address except those named in chapter 5.

## 10. The example state

A theorem of the form "if …, then …" says nothing if its conditions can never hold together. So build one start state that meets **all** of them, and apply `result` to it. No condition may be left.

Copy [sum_ab/Example.lean](examples/sum_ab/Example.lean) and change:

| Part | What to write |
|---|---|
| `page` | the memory: your code words at their address, your struct at 4096 as a list of 32-bit words, lower half first. For `Certified` all data must lie at 4294967296 (2^32) or above |
| `sites` | the address of every instruction, as a decimal number |
| `args` | the start registers: x0 = the address of your struct, x30 = `back` |
| `start`, `entered` | the address of the first instruction |
| `value` | the result for these numbers, computed by Lean with `decide +kernel` |
| `runs` | the number of steps and the result, written out |
| `can_hold` | the theorem that all conditions can hold together. Its proof is mostly the line of `runs` that applies `result`, with `bad` in place of `result`. If it is missing, `check` prints its type. If your statement uses `Claim.Returns`, two more conditions stand inside that word and belong to the type of `can_hold`: the return address is below 2^55, and x30 holds it |

Readable memory in an example comes from `Platform.Linked.readElement`, writable memory from `Platform.Linked.Mapping.outputWindow`. The two stand in different namespaces.

- Use small numbers that are different from each other, so that a mix-up of two fields shows.
- With a loop take at least 2 rounds. Compute the number of steps yourself: `draw` with 3 rounds takes 15.
- Struct with 3 or more fields: `contents.2.2.1[0]` and so on.
- For a store use `mappingFor … [1]` and `outputEnv`, as in [set_b/Example.lean](examples/set_b/Example.lean). The `[1]` names the page that is written: the address divided by 4096. For data at 2^32 it is `[1048576]`.
- For `Works`, start from another file, see below.
- For `ReadsBlocks`, and with `--assumed` for a statement that you wrote yourself, also prove `satisfiable`. That is the library's own form of this check.
- `can_hold` shows this for one call only. So take an ordinary one: no null pointer, and at least two elements in each array. With an empty array nobody sees that the conditions on its elements contradict each other.

**For `Works`** copy the `Example.lean` of [ahead](examples/ahead) (structs that are only read), [touch](examples/touch) (structs that are written) or [sum](examples/sum) (an array whose start and length stand in a struct). They were written by hand. Those of `log_add`, `zero_count` and `reset_count` were written by the command `memory` and use names from its `Memory.lean`, for example `blocks`. Without that file they don't compile. Two theorems in them that you may want, `arg_64` and `apart_sorted`, are in the library: `import CertiFFI.Card.Entry.CallSafety.MemoryValues`.

`Certified` asks for `satisfiable`, one call that meets all conditions and is an ordinary one. Choose it like this:

- No pointer to a struct is NULL, and no array is empty. An array that can have two elements has at least two.
- All data lies at 2^32 or above and has less than 2^32 bytes together.
- All structs and arrays lie apart from each other and from the stack, also those that are only read.
- The stack pointer is a multiple of 16, also if the function uses no stack. If it uses some, this call uses the largest number of bytes that the statement names, and they can be written.
- The return address is below 2^55, and x30 holds it.

This state is built from page tables that we chose. It is a state of the library's model, not a measurement on a computer.

## 11. The last step, and what to tell the person

```
python3 -B -m tools.open_door.check --elf F --function NAME --dir work
```

If the function, or one that it calls, uses vector registers, `check` also asks what the function returns: add `--result none`, `--result integer` or `--result pointer`, see [vector-registers.md](vector-registers.md). For the examples `copy4`, `clear8`, `next4` and `fill4` it is `none`, for `copy4_ok` and `bigger` `integer`.

The check command needs 6.5 to 8 GB of memory, even for small functions, which is more than compiling needs. On one slow core it took 2.5 minutes for a function with one way through it and 5.5 minutes for one with four. If it stops for lack of memory, it has neither accepted nor refused your proof.

For a long proof you can add `--cores 4`: then Lean's kernel checks the theorems of the proof at the same time, on up to four cores. For a function of 1,000 instructions without a branch, the whole command took 9.4 minutes instead of 13.1, one run each. It needed 14.6 GB of memory both times. Your files are still compiled on one core, so a shorter proof gains less. More cores can need more memory. With this option `check` prints a line that begins with `IN PARTS`: our own code in `judge.lean` then makes sure that each theorem is checked, in place of Lean's own.

The command first asks `lake` whether the whole library is built and up to date, and stops if it is not. In that case build it again, see [Building](../BUILDING.md#building). If you can't use `lake` there, add `--lean COMMAND`, a command that runs `lean` with the library and with `work` on its search path. The command then can't know whether the library is up to date, and says so.

Without `--joint`: with `--callee` every function, also a leaf, needs one of the nine claims `Scalar`, `Calls`, `ArrayCalls`, `Memory.Works`, `Memory.WorksSigned`, `Memory.Chained`, `Memory.Certified`, `Memory.WorksVector` and `Memory.CertifiedVector`, for example `Calls ... f [] ...`, without premises. Take `Memory.WorksSigned` for a function that signs its return address, and for one that reaches such a function. The caller's list must be written out and name every function that it reaches, except those that you give with `--never`. `Frame`, `Guarded` or a statement that begins with `∀` is refused. With `--joint` the called function needs no claim of its own: `check` compares its code, and your proof goes through it, see [joint-claim.md](joint-claim.md).

It compiles your files. Your folder stays as it is: `check` leaves no compiled files in it. Then a program of its own reads the compiled result as a text, without your macros and notations: a new Lean kernel checks every declaration of your files again, on top of the library, and the program compares the instructions with those in the program file. It compares the instructions of your function and, with `--callee`, those of the functions that you name. It compares data that the function reads from the file only if you name it with `--constant`, see [program-data.md](program-data.md). It does not compare the code of any other function that they call. If your statement names such code, it is refused. The command prints your statement, the definitions that it uses, the example and the axioms, then a line `CHECKED, NOT A PASS: …`, and at the end what the proof does not cover. That part belongs in your letter. Without a line that begins with `CHECKED, ` nothing is checked, and the message says why. If it goes on with `CONDITIONAL`, the statement rests on an assumption. The lines behind it say whether somebody has proved it. For scripts: look at the exit code and at the last line. They must agree:

| Code | Last line | Meaning |
|---|---|---|
| 0 | `VERDICT: checked`, with nothing behind it | Lean accepts the proof of one of the library's claims |
| 4 | `VERDICT: conditional` | the same, but it rests on an assumption |
| 6 | `VERDICT: statement by the user, checked` | you wrote the statement yourself, not with one of the library's claims; Lean accepts its proof for the compared code |
| 7 | `VERDICT: can arrive at a trap, checked` or `VERDICT: no covered call returns, checked` | the statement says that the function can arrive at a trap (`--joint --trap N`) |
| 1 | `VERDICT: refused` or `VERDICT: not judged` | not accepted, or there was no answer |
| 2 | no line with `VERDICT` | wrong options |

With 6 and 7, the line ends with `conditional` in place of `checked` if the statement rests on an assumption. None of these codes means a pass. `VERDICT: not judged` says nothing about your proof: Lean or the judging program ended before there was an answer, for example at a limit of memory, and the message says how it ended. With anything else, nothing was checked.

If your code has `adr` or `adrp`, one more line comes before that part: `The code takes addresses in the program file (…). No data bytes were compared.` With `--constant` it ends with `Of the data there, only the constants named above were compared.` This line can be missing although the code reads such data, for example when the address comes in a register or is built from numbers. Allowed are only the axioms `propext`, `Classical.choice` and `Quot.sound`. `sorryAx` means that something is not proved. `Proof.lean` and `Example.lean` may import only the library, `OpenDoor.NAME`, its `Paths`, its `Proof` and further files as described below. Words such as `macro`, `#eval` or `axiom` are refused, also in a comment.

**Lean runs code in a file while it compiles it. So `check` seals Lean off before it reads your files.** What runs there has no network, can't start another process, can read only a copy of this proof, Lean, the library, the system's own program libraries (`/usr/lib`) and a few files that describe the computer, and can write only into a new empty folder. If it knows the path of a file, it can find out that the file exists, how big it is and when it was changed, but not what is in it. This needs Linux 6.2 or later; there is no seal for the Mac yet. With Lean we have tried the seal on one computer only, a 64-bit Arm machine with Linux 7.0, also inside Docker; on Intel only its own tests have run, in an emulated machine. Before each start `check` tries to break out itself. If that works, or if this computer can't seal, it stops and says so, and Lean does not start. If you trust the files, for example because they are your own, add `--not-sealed`: then their code runs with all your rights, and the answer says so. In the seal, `check` stops Lean if one file takes more than 60 minutes, or more than 12,000 MB of memory or of disk space; `--most-minutes` and `--most-memory` change that.

**What the seal does not do.** It protects your computer. Whether the proof is right is decided by Lean's kernel, and by the comparison with your program file. It is no protection against a fault in the kernel of your operating system. And it protects only while `check` runs: if you open a proof file in an editor or compile it yourself, its code runs without the seal.

**Refused words.** `check` also refuses words that make Lean run an author's code, for example `macro`, `elab` or `#eval`, and every attribute except ordinary ones such as `simp`, `instance` and `ext`. This helps against mistakes and simple tricks, not against somebody who looks for a way around it. The message names the word that it found. Take it out of your file, also from comments. A name of your own can be refused, too, for example `my_parser`: rename it. What a file adds to Lean and nothing uses, for example a notation, is not reported: it changes no statement and no proof.

**A long proof can stand in several files.** Besides the files above, the command takes further files in `OpenDoor/NAME/` if `Proof.lean` or `Example.lean` imports them, also through each other. So several authors can work at once, and while you work, a repair does not make you compile everything again.

- Each further file is treated like `Proof.lean`: the same words are refused, the command compiles it from its source, and it may import only the library and files of this check. One exception, for `Paths.lean`, too: the line `local macro_rules …` that `paths` writes into the step proofs is passed over, if it stands there exactly as `paths` writes it, followed by a line that begins with `open`. It only lets Lean prove array bounds by calculation. A second exception, only in `Paths.lean`: the line with the tactic `flat_NAME` that the command `states` writes (chapter 12), if everything behind the heading of `states` stands there exactly as the command writes it.
- Its name has only letters, digits and `_`, and is not `Paths`, `Memory`, `Model`, `Proof` or `Example`, also not with other capitals.
- Files that import each other in a circle are refused, and so are two files that declare the same name, unless it is the same theorem.
- `Paths.lean` must still be there. `Paths`, `Memory` and `Model` import no further file.
- With `--callee`, a called function can have further files, too. A function that is only assumed can't have any.
- The answer names the further files. A file that nobody imports is not refused, but the answer names it as `NOT CHECKED`.

Only the theorem `result` counts. A block that it does not use says nothing about the function. And several files don't make a long proof small: the last step still reads the whole proof in one run. For a function of 340 instructions that run needed 7.2 GB of memory, in a proof that checks the instructions in pieces of 64 and not all at once.

**The check protects against mistakes, not against an author who wants to deceive you.** It is made for honest authors, also careless ones. If you don't trust the author, the last line is not enough: read the printed statement and all definitions below it yourself, and compare them with what you asked for.

**What the printed text leaves out.** `⋯` stands for a proof. Nothing else is cut: a statement that can't be printed whole is refused. Types and arguments that follow from the rest of the text can be missing. If the `fun` at the beginning of a definition doesn't say the types of its variables, they stand in the type of the definition, before `:=`. A number without a type is in `Nat`. `↑x` is `x` in another type: a number from `Nat` goes into `Int`, one from `Fin 7` into `Nat`. A sign such as `≤` has its usual meaning from the library, or the one that is bound in `[ ]` nearest to it; any other is printed. If a field of one of our structures isn't printed, it has its default value.

**Then read the statement that it prints, not your comments.** Is it about `code`? Does the model say what the person asked for? If the model calls itself, it is printed in Lean's inner form, with names such as `List.brecOn`, `_f` and `match_1`. Then compare the model in your `Proof.lean` instead: the command has compiled that file itself. The parts of `Works` have no names there. In this order they are:

| Part | For example | It says |
|---|---|---|
| 1, 2 | `code []` | the function, and the functions that it reaches by a call |
| 3, 4 | `blocks arrays` | the structs and the arrays |
| 5 | `[]` | limits for bits of the argument registers. They can leave out calls, as limits for fields in part 3 can |
| 6 | `[]` | which of these pieces of memory may share bytes, beyond pieces that are only read |
| 7, 8 | `false 18` | may x18 change? The first register that keeps its value |
| 9, 10 | `(.bits 0 0 32) []` | where the result stands (here the lower 32 bits of x0), and limits for bits of registers at the end |
| 11 | `allowed` | one more condition on the call. Read it: it can leave out calls. `check` repeats it, and the limits from parts 3 and 5, below the line `CHECKED`, after `MAY LEAVE OUT INPUTS` |
| 12 | `fun _ _ _ => 0` | the bytes of stack |
| 13 | `none`, `some …` | the number of instructions, if it is named |
| 14 | `value` | your model |

`Certified` has three parts more. Two stand behind part 10: results of which only the range is checked, not the value, and pointers that never have the usual alignment; mostly both are `[]`. The third stands behind `stack`: the largest number of stack bytes.

**Read the example, too.** The command has checked that at least one start state meets all conditions. If the result is CONDITIONAL, read there what is not shown. Then `can_hold` doesn't show that what is assumed is true for your program file: the example can have other code in place of the called function. Only with `--assumed` for a statement that you wrote yourself has that code been compared; with `assumes` it was only looked at. It does not check what `runs` says. If `runs` rests on the same assumption, it doesn't show that such a run exists. Does it show an ordinary call, with the right result? If the printed type of `Example.runs` begins with `Certified`, it names neither the numbers of the call nor its result. Then open `Example.lean`: `page` is the memory, and `args` holds the start registers. Work out the result from your model.

**Look for conditions at the end of the statement, too:** a `→`, an `if`, a `match`, or an "or". `can_hold` doesn't cover them. If no call meets such a condition, the theorem says nothing behind it, and the command accepts it all the same.

**Do you have an older result?** Run the check again before you rely on it. Two things are often needed. If `check` or Lean refuses a file that `listing`, `paths` or `memory` wrote, it may come from an older version: run the same command again with the same options, for `paths` each `--cut`, for `memory` also `--elf`, but without `--example`. `paths` writes `Paths.lean` anew: if you had used `states`, run it again afterwards and see chapter 12. If you have changed the file by hand, keep a copy first. And if `can_hold` is missing, the check prints the theorem that you have to add. Before `can_hold`, the check also accepted theorems whose conditions no call can meet.

**Never hand in a statement that Lean hasn't compiled.** If its proof is still open, compile it with `sorry` as the proof, with the command in chapter 5. It must end with no error, only with the warning about `sorry`. Then say in the first sentence of the letter that nothing is proved yet.

Write the letter from [the letter of draw](examples/draw/letter.md). It must have these nine points. Most of them were missing or wrong in letters of earlier agents.

1. **What was asked.** Quote the request. Say that you wrote the model, that nobody else has checked it, and ask the person to compare. If the statement is yours too, say so, and say whether they agreed to it. Don't copy `You agreed to it` from an example if nobody did.
2. **"There is a run", not "it always returns".** A call that an interrupt, a page fault or a signal stops is not covered. Say also that nothing is shown about time, so not that the function is constant-time.
3. **What the caller must supply,** in numbers: the alignment, how many bytes must be readable, how many writable, that the memory is present, that nobody else changes it during the call. And that the code is in memory at its address with exactly these bytes. If the function reads data from the program file, for example a table: that these bytes stand at that address, too. The check command compares such data only if you name it with `--constant`, see [program-data.md](program-data.md). Otherwise compare the numbers in the printed statement with the bytes in the file yourself, and say in the letter that you did, or that nobody did. If the statement gives instructions of another function in any other way, for example as numbers, the check command does not compare them. Say so in the letter. For a store also: the bytes are readable at one address only, and hold no page-table entries. For an array: the alignment and the limit 2^55 of its start hold also when it has no elements. (For a source of `Writes` and `Updates` only the alignment does.) So an empty list whose pointer was never set is not covered.
4. **What is unchanged, and what is not stated.** Name the registers that the code overwrites and does not restore. The theorem says nothing about them, except for the result. Not stated: the flags and the upper bits of SVE registers.
5. **How the values are read.** Offset, size, unsigned or signed, and to how many bits the result is cut: 64, or fewer if the statement says so.
6. **Which code.** Address, number of instructions, sha256 of the program file. The file was read outside Lean. A copy of the code elsewhere, for example inlined into a caller, is not covered. Lean knows nothing of the C text.
7. **The system.** "What a pass means and assumes" in MATRIX.md lists what the processor, the system, the program and the call must be like. Name at least these: not in a virtual machine, as on many rented servers; all pages of code and data already in memory; no interrupt pending at the start; no debugger. Say whether you tested a computer against the list.
8. **The example.** Which numbers, that it is a state of the model, and that it meets all conditions of the theorem.
9. **What it is.** A Lean theorem, not a pass of the tool, with its name and the names of the axioms. The check command has checked it again in a new kernel. For a pass, a separate program also builds the expected statement itself and compares it with the one proved. That was not done here. A pass also says more: see points 2 and 7.

If you did not finish, say in the first sentence what is missing. An honest partial result is worth more than a claim that says too much. **Never write "verified", "safe" or "correct" alone.** Say what is proved.

## 12. When Lean is stuck

| Lean says | Usual reason |
|---|---|
| `Did not find an occurrence of the pattern` | the term is equal but written differently. Write it out with `change` before `rw`. Or an argument is missing: `Scalar.written _ (by decide) rfl` has the `_` for the registers first |
| the same, with `path1.out { drawPC := … }` in the goal | write `replace l : Loaded image plan E := l` at the start of the proof |
| `condHolds 1` is not found | `change condHolds 1#4 _ = _` |
| `simp` doesn't find the condition of a branch, and the condition has names from a `let` | unfold these names first: `dsimp only` |
| after `umaddl` the goal has `integer_subrange` of a sum and a product | `DivideValue.umaddl` turns it into a sum and a product of registers |
| `omega could not prove`, and `(fun …) s x` is in the message | the goal has functions that are not applied yet: `dsimp only` |
| `bv_omega` fails with a product of two variables | it can't do that. Use `rw` with `BitVec.mul_comm`, `BitVec.add_comm` … |
| `unknown tactic` | Mathlib isn't here. No `ring`, `linarith`, `norm_num`, `beta_reduce`, `nlinarith`, `set`. For `set x := e with h` write `generalize h : e = x` |
| `Ambiguous term` | write the full name, for example `IsaWitness.Forms.Impl.LdstKit.storeData` |
| `unexpected token`, or a strange error, at a name of yours or of a C function | the name is a reserved word. With the imports of our examples these are reserved in addition to the words of Lean: `allowing`, `as`, `inlining`, `keep`, `reusing`, `run`, `take`. Of Lean's own words these surprise most: `at`, `by`, `end`, `from`, `have`, `in`, `include`, `infix`, `initialize`, `local`, `match`, `meta`, `notation`, `open`, `prefix`, `postfix`, `private`, `public`, `recall`, `repeat`, `scoped`, `seal`, `section`, `show`, `then`, `until`, `using`, `where`, `with`. Take another name |
| `maximum recursion depth has been reached`, `deep recursion`, `excessive memory consumption` | Lean compares two whole states, or two different SPs. State one register, SP or the memory at a time, each as a theorem of its own, for a variable state (chapter 6). For `adrp`: the page address as a theorem for every start value |
| `(kernel) deep recursion detected` at the line of a theorem | Lean means the whole theorem, not that line, and larger limits don't help. Often the cause is a `dsimp` or `rfl` on a fact about a state. Prove that fact with `rw` or `simp only`. To find it, make the steps theorems of their own: then the message names the one that fails |
| `(deterministic) timeout at whnf` or `maximum number of heartbeats`, also at the word `theorem`; or a file takes minutes and no line is wrong | Often Lean compares two whole states, in a `rfl`, `dsimp only`, `exact` or `repeat` that can be far from the line it names. Try in this order. **1.** Run `python3 -B -m tools.open_door.states --function NAME --out work` after `paths` (not together with `plain`). It adds one small lemma for each part of a state to `Paths.lean`, and the tactic `flat_NAME` that uses them. `check` accepts both, as long as you change nothing in the part that `states` adds. Then write `by flat_NAME` for a `rfl` about one part, for example `(path3.out image a).sp = a.sp`. It doesn't follow a register or memory that the step changes. **2.** Don't unfold everything: state one register at a time, and simplify after each step. **3.** If the function has several returns and no single step is slow: one theorem for each return instead of one for all. **4.** [slow-proofs.md](slow-proofs.md): six causes, each with its cure |
| `object file … does not exist` | compile the file before it (chapter 5) |
| `sorryAx` in the axioms | an error further up. Repair the first error first |

**Work like this:** compile, read all errors, begin with the first, since later ones can follow from it, and repair all that you understand before you compile again. Put `sorry` for the parts that you do later, and see that the rest holds. The check command refuses a file with `sorry`, so compile single files while you work. If a step doesn't move for an hour, go back to the example that is closest and compare line by line. If it still doesn't move, see whether you can prove a part ([Before you stop](#before-you-stop), point 4). Then report where you are.

**If it can't be proved.** The reason can be your proof, your model or the program. Work out the result for a few small inputs by hand: from the request, from your model, and from the instructions. The model must say what the person ASKED FOR, so that a reader can compare it with the request. Don't change the model only to make the proof go through.

If the program does something else than was asked for, stop and say so: give one input, what was asked for, and what the program returns. "There is no proof, and this is why" is a good result. If somebody else has to believe that the claim is wrong, prove that: [false-claim.md](false-claim.md).

## 13. A call of memcpy, memset or memcmp: a CONDITIONAL result

The code of these functions is in the C library, and nobody has proved it here. You can still prove your own function, if the statement says what it assumes about them. The result is then **conditional**, and you must say so in the first line to the person: "CONDITIONAL on memcpy: nobody has shown that the memcpy of this program does what the theorem assumes."

What is assumed stands in `CertiFFI/Card/Entry/CallSafety/LibraryCalls.lean`: read `AssumedAt` and `memcpy` there first. In short: each call that your function really makes comes back, without a system call and without an interrupt on the way; it gives the result that the C standard describes; it keeps x19 to x29, the stack pointer, the lower halves of v8 to v15 and the page tables; in memory it changes only the target and `room` bytes below the stack pointer. So it assumes that errno and the library's own memory stay the same. The C standard promises neither. `room` can be a number that you choose. In `put` it stays open: the theorem holds for every multiple of 16 for which the assumption is true.

**When you can't use the form of this chapter.** It refuses two things that the [joint claim](joint-claim.md) takes, also for memcpy, memset and memcmp (`check --joint --library memcpy`):

- **The program is linked dynamically.** Here it must be linked with `-static`. Otherwise the first call may run the loader, and then the assumption of this chapter is false. What the joint claim needs stands under [How the program must be linked](joint-claim.md#how-the-program-must-be-linked).
- **The call is the last thing that the function does,** as in `return memcpy(to, from, n);`. With `-O2` the compiler often makes a plain branch of it (a tail call).

So first try the joint claim: often the program can stay as it is. `-static` or `-fno-optimize-sibling-calls` can also help, but each of them makes another program: ask the person first. For other functions of the C library, such as `strlen` or `malloc`, use the joint claim, too.

1. Files: `listing` as in chapter 5. For `paths` give a cut at each BL: `--cut 4` if instruction 4 is the `bl memcpy`. One way ends before the call, the next begins behind it.
2. Statement: this is a statement of your own, see [chapter 4](#4-which-claim-text-fits) first. Copy `Owes` and `Puts` from [put/Proof.lean](examples/put/Proof.lean). It must have this form, with `plan`, `E` and `s` bound by `∀`:

```lean
∀ (plan : AccessPlan) (E : Env) (s : State) (room : Nat), Called code [] plan E s <|
  room % 16 = 0 → AssumedAt Library.memcpy E room s memcpyPC [callPC] → StackGiven (32 + room) E s → … →
  EndedLibrary [memcpyPC] none plan E s (Frame 32 s) fun t => …
```

   `memcpyPC` is the address in the BL, `[callPC]` the addresses of **all** BLs to it that the code can reach, in the order in which `listing` names them. 32 is the stack frame of `put`. `Frame 32 s` is `Library.Frame`: the 32 bytes below the stack pointer at the entry. It is not the claim `Claim.Frame` of [chapter 9](#9-branches-stores-loops-the-stack). `EndedLibrary` says nothing about memory by itself: write in the last part which bytes are as before.
3. Proof: `Reached.start`, `.own (path0.body …)` up to the BL, `Reached.memcpy` for the call, `.own (path1.body …)` behind it, `.finish` for the return. At the BL you need x0 to x2 and the stack pointer; `Site.of`, `Source.ofEntry` and `Target.ofEntry` make the premises of the call from them. Behind it `Behind.saved` gives x19 to x29, `Behind.slot` a register that you saved in your frame, `Behind.same` all other memory, except the `room` bytes below the stack pointer. x1 to x18 and the flags are unknown there.
4. Example: copy [put/Example.lean](examples/put/Example.lean). At the address that is called it puts a small memcpy of the library, `Own.memcpyCode`, for which the assumption is proved (`Own.memcpyAssumed`; `Own.memsetAssumed` for memset). Besides `runs` the check asks for `can_hold`: all premises and conditions can hold together. Its type is that of `result` with `False` for what is promised at the end, and `¬` in front.
5. Check: `python3 -B -m tools.open_door.check --elf F --function NAME --dir work --library memcpy`. It compares the address and all BLs with the program file. Without `--library` it refuses the statement. The last lines begin with `CHECKED, CONDITIONAL on memcpy at 0x…, NOT A PASS`, and each assumption is printed as `ASSUMED, NOT PROVED`. This statement is your own, not one of the library's claims, so the exit code is 6 and the last line `VERDICT: statement by the user, conditional`.

If the program file has the code under another name, write `--library NAME=memcpy`. `--library` and `--callee` don't work together yet.

Tell the person, besides the nine points of chapter 11: which function is assumed, at which address, how many bytes below the stack pointer may be different when it returns, or that this stays open, that nothing is said about how much stack it uses on the way, and that the example uses our own small memcpy, not the one in their program. The theorem says nothing about calls that Linux interrupts, about how long the function takes, or about what memcpy leaves in the vector registers, except the lower halves of v8 to v15.

`examples/fill` is the same for memset; it has no letter of its own. For memcmp use `Reached.memcmp`: only the sign of the result is known. There is no example and no small memcmp in the library yet. For `can_hold` you would have to write and prove one.
