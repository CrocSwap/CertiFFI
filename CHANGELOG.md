# Changelog

## Unreleased

- **A statement may say that a call arrives at a `brk`** (`check --joint --trap N`, and `--trap N` for `paths`): exactly for
  which calls, and what stands in memory then. The result ends there, before the `brk` is carried out. `check` answers
  with exit code 7, which is not a pass. Not for a `brk` in a called function, and not where blocks are handed out or
  given back. Not yet, either, if the function, or one that it calls, uses vector registers: Lean then refuses the file
  of `paths` at `theorem keeps`. That is so for every `brk` in such a function, also for one behind a call that never
  comes back.
- **Variables that each thread has for itself** (`__thread`, `thread_local`), in programs with fixed addresses: the place
  `.thread 16`, and `check --joint --thread NAME=16:4`, which compares distance and size with the file. That the system
  has put the variable of this thread there is assumed, and printed. It is no statement about several threads at once.
  `paths` writes the step for `mrs xN, tpidr_el0`. A statement with such a variable can't name the number of instructions,
  and the function may not use vector registers, nor take or return a `double` or `float`.
- **Known defect, now named at the theorems.** Seven theorems about shared memory say in their comments which
  assumption about the chip can be false. It holds for `seqAArch64_memory_of_run_B`, too, whose comment doesn't say so
  yet. See "Known defect" in the newest `docs/TRUST-BASE.md` of IsaWitness.
- **Code in which a way leads to a `brk`,** as in `if (!p) __builtin_trap();`. `paths` leaves that way out, and your
  statement must exclude the calls that come there. `paths` and `check` say so in a line `TRAP`. Before, `paths` refused
  such a function.
- **Calculations with one floating-point number, for proofs by hand:** `paths` writes the steps of `fadd`, `fsub`, `fdiv`,
  `scvtf`, `ucvtf` and of `fcvt` between 32 and 64 bits. The steps hold only if FPCR is zero (so: rounding to nearest), and
  say nothing about the flags in FPSR. Other calculations, such as `fmul` and `fmadd`, still have no step. No finished
  example calculates with them yet.
- **Code with a `brk` behind a call that never comes back.** Compilers write `brk` for `__builtin_trap()`. `listing`
  names it, but it has no step. `paths` can take the function if it sees that no way through the code leads to the `brk`;
  give the function in front of it with `--never` or `--exit`.
- **More loads and stores on the stack:** `stur` and `ldur` near `sp` at an offset that is no multiple of the size, in
  normal memory, with `--any-address`, and `ldr xzr, [sp]`, with which compilers touch the stack.
- **If you name functions that the code doesn't call,** with `--callee`, `--assumed`, `--library`, `--never` or `--exit`,
  `paths` names them all in one message, no longer one in each run.
- **`check --joint` takes more calls to an address in memory:** through the loader's table (code compiled with `-fno-plt`),
  through a variable of another file, as in `xmlFree(p)`, and through a struct to which a variable points, as in
  `parent_class->finalize(obj)`, also if a struct behind that struct has the address. Describe the function, and name the
  variable and each struct in `blocks`. That the assumed functions change neither the variable nor the structs is an
  assumption: `check` prints it with the names. Only for a file that Linux can load at any address.
- **`check` now accepts a statement about a place in the loader's table for a function that begins at an address that is no
  multiple of 8.** Before, it refused it: `shifts` ... names a pointer in a form that judge.lean does not know.
- **`listing` and `paths` see the calls in the cases of a `switch`.** Before, a call that only a `switch` leads to was not seen:
  `--assumed` was refused with "no call of it", and without it the call was refused, too. Give the whole table of the
  `switch` with `--constant`. In a file that is loaded at any address such a call is seen even if the table could not be read.
  In a program with fixed addresses it is not.
- **If the program has several functions of the name given with `--assumed`, the message names the one that your code calls,**
  with the option to copy. If it calls several, it gives an example for one of them. Before, its example was the first one
  in the file.
- **Repaired: `check --program` could name the wrong file for a function that is only described,** if the names have
  versions. Now it names each file from which the loader may take the function. What was refused before is still refused.
  For a unique name, as C++ makes them, it did not see that a file loaded later can supply it; now it refuses if it can't
  rule that out.
- **`check --joint` takes variables and functions of a shared library whose names other files can see.** The code
  reaches them through the loader's table, and the loader takes an earlier file's variable or function of the same name,
  if there is one. For a variable give `--variable NAME`. For a function give `--assumed NAME` and describe it, or prove
  it with `--callee NAME` and its stub as a range; `JointClaimStub.lean` has the rules for that proof. That a variable
  or a proved function is the one of this file is an assumption: the result is conditional, and `check` prints it.
  `--program FILE` looks whether an earlier file of one program has such a name. Still refused: `malloc` and its family,
  variables of the C library, a name that the file has twice, and a variable with a second name.
- **`paths` says where the address comes from when a function calls or jumps through a register.** For each such place a
  line `ADDRESS IN A REGISTER` names the source: an argument, a field of a struct behind one, a variable of the program,
  the table of the loader, the answer of an earlier call, an array. Where the joint claim can assume what the function
  there does, the line says what to write for `entry`. The line only reads the code: `check` decides, and nothing is
  proved by it.
- **`check --joint` says what holds for a pointer to an assumed function if the pointer is 0:** nothing is assumed then, so
  the proof had to show that no call goes there, or `allowed` leaves the case out. This was so before; now it is printed.
- **Code may use the address of a function as a number in two more cases.** One is a function of the same file that has
  no name there, as after `strip`: the unwind table must say that a function begins at this address. The other is an
  address that the loader writes into the table of the file, such as that of `free`; give the function with `--outer`.
  The statement then names the place in the table and can say that a field holds the number that stands there. It can't
  say which function that is, and nothing behind the address is compared. If an assumed function may get such an
  address, a line says what that adds to what you assume.
- **Code may also store, compare or hand on the address of a variable of its own file that other files can see.** Give
  the variable with `--outer`. The address is a number, as for a function. For code that reads or writes the
  variable give `--variable` in place of `--outer`, see "Names that another file can take over" in the handbook.
- **Changed: `check` has an exit code of its own, 6, for a statement that you wrote yourself** and that is not one of the
  library's claims. The last line is then `VERDICT: statement by the user, checked`, with `conditional` in place of
  `checked` if the statement rests on an assumption. Before, these ended with code 0 and 4, like the library's claims.
  What is checked is the same. A script that asks for code 0 must allow for 6.
- **Changed, for proofs that go beyond the handbook:** `Place` and `Root` have one more case, `.thread`, so a proof of your
  own that goes through all cases needs one more. `Caller` has one more field, `threadKept`. `works_plain`, `works_vars`,
  `works_guarded` and `ofListArg_sound` ask for one more premise: that no block lies at a variable of the thread (for the
  last one, no start of the list either).
  `ofVars`, `ofGuarded` and `Alone` ask for the same about the blocks, too; if your header is written out, Lean fills it
  in. `Alone` has four fields as before; `Alone.vectors` now says both: no vector registers, and no variable of the
  thread. So the claim of a function with a variable of the thread can't be used in the proof of its caller yet.
  `sound_old` asks for two: that `threadsSound` and `trapsSound` are true for the
  header. Both are, if it names no variable of the thread and no trap. `Header.sound` has these two conditions, too, in front
  of the others: a proof that takes it apart by position must allow for them.
  `OwnRun`, a piece of our own run in the joint claim, may also be the one read of the thread register. A proof of your own
  that builds it by hand or takes it apart must allow for that.
- **`check --joint` takes a helper that shows your function memory which was there before,** such as `find(table, key)`,
  which answers the address of an item. Write `lends` in its entry and name it in `listed`. Your function may read what
  was lent, but not write there. Assumed, and printed under `MEMORY THAT find LENDS`: that the memory was there before
  your function was called, and that no later call changes or frees it.
- **`check --joint` takes `reallocarray`,** with `--library reallocarray`. All that holds for `realloc` holds for it; the
  new size is the product of its second and third argument, and a product that doesn't fit into 64 bits leaves only NULL
  as the answer.
- **`check --joint` takes a list of calls (`listed`) beside a helper that deals with blocks of memory (`.dealing`).** The
  list may name other functions, such as one that prints a warning, but not the helper itself. `check` says what that
  leaves open: when the helper was called, what it answered, and so also whether the function makes use of a success.
- **`check --joint` takes variables and exits that have no name in the file.** For a function that ends the program
  write `--exit 'NAME at 0xADDRESS'` with a name of your own. A variable given by address may now hold addresses that
  the loader writes before the program starts. Name, address and size are then the word of a person, and `check` prints
  that.
- **`listing`, `paths` and `check --joint` take a function without a name in one more kind of file:** a program with
  fixed addresses that uses shared libraries. Give its first address and the address just past its end, as before.
- **`memory` writes proofs that Lean reads much faster when a way through the function is long.** They now say at each
  register what Lean had to find out again at every instruction. Claims, models and the statements of the ways are the
  same. You need not write an older proof again for this.
- **Changed: some older proofs need a small change.**
  - An `Assumption` has a new last field, `lends`. Who wrote one as a bare list `⟨...⟩` adds `[]` at its end. With field
    names, as in the handbook, nothing changes.
  - In a proof about all programs, not about one: `Known` has a new case for `reallocarray`. The bytes that the steps
    may touch are now called `Header.scopeAll`, and what is assumed of a called function is now `Assumption.HoldsLent`;
    `scopeAll_own` and `HoldsLent.holds` lead back to the old forms. The version before had already added the cases
    `Place.start` and `Root.file`, and this changelog didn't say so.
  - Other proofs about one program should need no change: we tried the examples of the handbook as they were, not the
    work of other people.
- **Repaired: `check --joint --form-only` printed two of its notes with one letter on each line.** They are
  `MAY LEAVE OUT INPUTS` and `AREAS MUST LIE APART`. What it judges is the same.
- **Repaired: `memory` wrote a step that Lean refused** if the code stores a fixed number of 32, 16 or 8 bits on its own
  stack. No accepted proof was wrong.
- **Repaired: Lean could refuse a statement that `check` offers you to copy.** If a theorem such as
  `Example.gives_malloc` is missing, `check` prints its statement. It began with `∃ c, ...`, without the type of `c`. Now
  the type stands there, too, as in `∃ (c : Unit), ...`. What `check` accepts is the same as before.
- **Repaired: `check` could leave out a part of the statement that it prints,** and it gave its verdict all the same.
  In place of a part that was nested very deeply, or that came very late in a very long definition, it printed `⋯`, as
  for a proof. Where Lean couldn't print a part, it printed `failed to pretty print`. Some types, and some arguments in
  other brackets than `( )`, were missing, and nothing marked that. Now `check` cuts nothing but proofs, and it prints
  such a type or argument if it doesn't follow from the rest of the text. If it can't print a statement whole, it
  refuses it and says why. So it can refuse a very long or very deeply nested statement that it accepted before. Lean
  has always checked the whole statement, so no false proof was accepted because of this. But a reader could miss a
  condition. If you rely on an older answer, run `check` again and read the new text. In the handbook's examples it is
  12 % longer in all, and 31 % at most. [The handbook](docs/by-hand/README.md) says what is still left out, under "What
  the printed text leaves out".
- **Repaired: the command `index`.** `index build` stopped with an error about names that the library doesn't have. It
  works again. And in the statements that it lists, `⋯` could stand for a part that was nested very deeply or came very
  late. Now it stands only for a proof. Some types and arguments are still left out in this list, and nothing marks
  that.
- **`listing`, `paths` and `check` follow an address in the program file along every way through the code.** Until now
  they judged only the first instruction that uses such an address. Now they judge each one, also behind a branch or a
  call, and `ADDRESS ALONE` stands for each. If they can't follow what the code does with the address, they refuse the
  function and name the instruction. No accepted proof was wrong because of this: Lean reads the code itself.
- **`check --joint` takes functions that use `stderr`, `stdout` or `stdin`.** Give them with `--outer stderr`. A program
  doesn't know where these variables lie; the loader writes their addresses into a table of the program. The statement
  now names this place in the table and the variable behind it, and `check` compares the place with the program file.
  Other variables of other files work, too, if the code only reads them and their symbol isn't weak. Next to an assumed
  function that may change the memory of the C library, only these three are supported.
- **Code may store, compare or hand on the address of a function of its own file.** Until now `listing`, `paths` and
  `check --joint` refused such code if Linux may load the file at any address. No option is needed: `check` finds the
  address and prints `ADDRESS OF A FUNCTION`. The statement doesn't know the load address, so by itself it can't say
  which function it is. If an assumed function may get the address, a second line says what that adds to what you assume.
- **`check` warns when a condition uses `sizeOf`.** In Lean that is not a number of bytes, and a limit on it can leave
  out more calls than its author means. `check` accepts and refuses what it did before.
- **`check --joint` takes a function that never comes back,** because each of its calls ends in a function such as
  `exit`. Give those functions with `--exit` and write `.never` in place of `.back`. The result says that for
  every covered call there is a run that gets there, with which arguments and with what in memory. That `exit` does
  not come back stays assumed.
  `paths` takes such a function, too, also if the call is its last instruction, and prints `NO END` for a place from
  which no way leads to an end.
- **New: `check --joint --form-only` reads a statement before there is a proof.** It says whether `check` can judge a
  proof of this statement. Write `sorry` in place of the proof. It proves nothing and prints no verdict; the exit code
  is 5.
- **Repaired: `paths` wrote a check for vector registers that was false** if the function signs its return address and
  uses vector registers. Lean refused the file. No accepted proof was wrong.
- **`check --joint` takes `new`, `new[]` and `delete[]` of C++.** Plain `delete` was possible before. Give the names
  in the file, for example `--assumed _Znwm`. What they do is assumed by their names; nobody has compared it with
  their code. The result speaks only of calls in which memory was found: without memory `new` throws an exception, and
  the statement says nothing of such a call, also if the function catches the exception and returns. If blocks of
  `new` may go to `delete[]`, or the other way round, `check` prints `A PAIR THAT DOES NOT FIT`. Every other `new` and
  `delete` is still refused, such as `new (std::nothrow)`, if it doesn't belong to a class.
- **An exit (`--exit`) may be a function that the loader looks up only at the first call.** Until now the file had to
  be linked with `-z now` for that. The statement ends before the loader's code runs, and `check` says so.
- **`steps` takes functions that sign their return address.** Ubuntu builds nearly all its programs that way (`paciasp`,
  `autiasp`), and `steps` refused each of their paths with "unsupported body signature". Now `pathK.step` has the same
  conditions on the key and the link register x30 as `pathK.body`. For functions without a signature it writes the same
  file as before.
- **`memory` proves two more kinds of access itself.** One is a load of two registers that also moves its address
  (`ldp x2, x3, [x0], #24`), forwards or backwards, in an array or a struct that may be read. The other is a load whose
  index register picks one of 2 to 16 neighbouring fields of the same width in a struct; the goal then asks you to show
  that the index is in range. A store with such an index is still refused.
- **Two theorems for `movk` to copy: `movkX` and `movkW`,** in the handbook's `Values.lean`. Without them it was easy
  to write a step that Lean accepts at once in a file with `module`, but that `check` doesn't get through.
  The handbook now says how to find such a theorem (`slow-proofs.md`, cause 7), and `check` names that page when the
  judging program ends without an answer.
- **Eleven more functions of the C library have a reviewed description:** `strncmp`, `strncpy`, `memchr`, `strrchr`,
  `strstr`, `strcspn`, `__strcpy_chk`, `__strcat_chk`, `__strncpy_chk` and `__memset_chk` in
  `CertiFFI/Card/Entry/CallSafety/LibraryDescribedText.lean`, and `close` in `LibraryDescribedClose.lean` beside it.
  They are assumptions: compared with the C standard, the LSB and POSIX, and tried on 1,200 different real calls each of
  glibc 2.39, each made twice. Nobody has read glibc's machine code for this; `check` prints that with every result that
  uses one of them, and what the caller owes. No pointer may be NULL, also for 0 bytes. `memchr` wants all n bytes to be
  there, which is more than the C standard asks. The description of `close` doesn't say whether the number is free
  afterwards or whether the data reached the file.
- **Repaired: `check --joint` could print a comparison that it had not made.** If the code loads an address that the
  loader writes, the header has to name it in `links`. If it didn't, `check` accepted the proof all the same and
  printed under `PLACES OF THE LOADER` that the kernel had compared this address. The proved statement was right. This
  could happen only if the statement covers no call that comes to this load. Now `check` refuses such a header and
  says what to add.
- **`paths` and `check --joint` no longer refuse the address of a record that the loader fills.** Rust functions that
  check an index need this. When the index is out of range, such a function hands over the address of a record with
  file name, line and column, and the loader writes a part of that record. The tools refused this address. Now they
  take it and print `ADDRESS ALONE`. Give the function that reports the error with `--exit`: the statement ends there
  and says nothing about what it does. We tried it on two small functions of our own.
- **A function that loads the address of a constant table from a place that the loader fills now needs only
  `--constant`.** Until now `paths` and `check --joint` took such a load only if some `--variable` was given, too, and
  the message didn't say so.
- **`check --joint` takes a function without a name,** given by its first address and the address just past its end,
  also if it calls another library. The range is compared with the names left in the file and with its unwind table. A
  range that they contradict is refused.
  - **Changed:** a jump to a function that you only describe is refused if the unwind table shows that a part of
    another function stands there. This can also refuse a function with a name that was accepted before.
- **`memory` takes a byte table that gcc reaches through the address of another table.** If a table of bytes stands
  behind one of wider entries, gcc often computes only one address for both. `memory` refused such a load ("names
  nothing at this address"); now it takes it, at a fixed address and in a file that Linux loads at any address. It
  still refuses the load if the index stands first in the addition, as in `add x1, x1, x2` with the table in `x2`.
- **New: `cuts` and `join`, for functions with several loops.** `cuts` reads the listing and proposes a line of `--cut`
  options for `paths` and `memory`. `join` reads the `Memory.lean` that `memory` wrote, and writes the frame of the
  proof: you fill in a model, for each cut a condition and a number that gets smaller, and one small goal for each way.
  The goals speak of lists and numbers, not of machine code. So far it is for functions at a fixed address that return
  one number of 64 bits; for others it says what it can't do yet. Both only help with the writing: `check` judges the
  result as before. See [loops-in-pieces.md](docs/by-hand/loops-in-pieces.md).
- **`check --joint`: a description of a called function can stand once for a whole project.** Until now each proof needed
  its own copy, and nothing said when two copies differed. Now put it into `OpenDoor/Shared/NAME.lean` and import it from
  each proof; there is no new option. The answer names the file, its sha256 and that of each shared file it imports, and
  what only this statement says. If two answers show the same names for description and model, the same sums and the same
  library, they use the same words. The description is still the author's own, and nobody has reviewed it. See
  [One description for several proofs](docs/by-hand/joint-claim.md#one-description-for-several-proofs).
  - The new command `shared` lists which proofs import which shared file, and what their statements say differently beside it.
  - If a proof uses a shared file, no other file of the proof may declare a name under `OpenDoor.Shared`.
  - A description with an argument counts as the author's own, not as shared.
- **The processor model is now v13: SVE loads and `LDNP` no longer have more ordering than Arm guarantees**, as we
  read its manual (IsaWitness v0.34).
  - **Who is affected:** you have a theorem about a program with several threads, and the program or a library in it
    contains SVE or SME loads or stores, `LDNP`, `LDNT1`, or ordinary vector loads in streaming mode. The C library on
    our GB10 contains SVE loads. With an older version such a theorem did not cover the program on a real chip.
  - **What to do:** check the proof again with this version. A proof that used the extra ordering now fails, and
    rightly so. The theorem `coherence_rr_ext` in IsaWitness, about two reads of one place, now asks that neither read
    comes from an SVE load, an SME load or an ordinary vector load in streaming mode, and that the later write doesn't
    come from an SVE or SME store.
  - **Still wrong:** a compare-and-swap that fails and a few more cases. A program that contains one of these
    instructions counts as affected. See
    [Known defect](https://github.com/CrocSwap/IsaWitness/blob/064b14e366a03d9fbb12078fea59bc7260644889/docs/TRUST-BASE.md#known-defect-more-ordering-than-arm-guarantees).
  - The recorded run of the signing program was replayed with model v13, with the same result as before, and the
    evidence of all four claims about this program now names the new replay. The replay doesn't test the changes.
- **Locks are hardly covered, and we hadn't said so.** The theorem that replays the steps in the recorded order
  (`seqAArch64_memory_of_run_weak`) has a condition with two parts. First, no data race between the recorded accesses.
  This also counts accesses to the lock itself, which is not the usual meaning, so it fails in general if a thread
  waits for a lock. Second, the order that the lock enforces must agree with the recorded order. This can fail even if
  nobody waits: if two threads take a lock one after the other and the values don't show who was first, Arm's rules
  allow both orders. If you use this theorem for a program with a lock, look at both parts.
- **Proofs by hand about linked memory of any shape:** lists, rings, trees, hash tables with chains, and nodes that end
  with an array. The new claim `Memory.ShapeCertified` covers functions that only read such memory, for any number of
  nodes. You describe the kinds of nodes and their links with numbers. `check` prints this in words, and beside it your
  condition on the nodes, which it does not judge. The complete example `table_get` searches a hash table. See
  `docs/by-hand/shapes.md`.
  - **Not covered yet:** functions that write memory, call others or use the stack, programs that Linux loads at any
    address, and links that are not plain addresses.
  - Nothing changes for the other claims.
- **New option `check --cores N`: a long proof is checked faster.** Lean's kernel then checks the theorems of the proof
  at the same time, on up to N cores. For a function of 1,000 instructions the whole command took 565 seconds with four
  cores instead of 788, one run each. More cores can need more memory. What you trust changes a little: our own code in
  `judge.lean` makes sure that each theorem is checked, in place of Lean's own, and `check` prints a line that says so.
  Without the option nothing changes. See chapter 11 of `docs/by-hand/README.md`.
- **`check --joint` says more about C++ exceptions.** An assumed function has always had to come back to its caller,
  unless its description says that it may end the program. Now `check` says in plain words what that means: no C++
  exception leaves it. If a compared function would go on in a `catch` block or a cleanup after an exception, `check`
  names the place and says that the result doesn't cover this. A function that throws, by its name, such as
  `__cxa_throw`, is now refused with `--assumed`; until now `check` accepted it. Give it with `--never` or `--exit`. The
  claim is the same as before.
  - **What to do:** if you have a result about C++ code with assumed functions, look whether one of them can throw. The
    result never covered such a call.
- **A call that is never reached no longer stops `paths` and `check --joint`.** g++ writes such calls in a `catch` block
  and in a cleanup after an exception. No way through the code of the function leads there; only the C++ runtime jumps
  there. Until now `paths` refused such functions. Now `paths` and the check skip these calls in a file that can be
  loaded at any address, and print `NOT REACHED` with each one that they skip. `listing` prints it only with some of
  them. The result says nothing about what happens there. A call to which some way leads must be named as before. So
  must every call of a function in which some way leads to a jump through a register. The older claims still refuse such
  calls.
- **The command `memory` takes a constant table also in a file that Linux loads at any address:** write `anywhere` behind
  the tables. It is for functions that don't sign their return address and call no other function; for the rest use the
  joint claim. The new module `MemoryMasks` has seven small theorems for masks and rotations, such as
  `masked_lt` for the index in `table[x & 15]`. The claim itself and `check` stay as they are.
- **Four examples of the handbook stand there a second time, with `memory`:** `touch`, `sum`, `pick` and `hexdigit`, in
  `docs/by-hand/examples/short`. The new section "The same function by hand and with `memory`" in `docs/by-hand/memory.md`
  compares the lines and says what the short form does not promise.
- **`check --joint` takes files that are linked without `-z now`,** for calls of functions in other libraries. The first
  call of such a function runs code of the loader, the part of glibc that joins a program with its libraries. That code
  is assumed to do what the handbook says, for glibc 2.39-0ubuntu8.9; nobody has proved it. The new field `slots` names
  the places in the loader's table that a first call fills. They stay open for writing while the program runs; it is
  assumed that nothing but the loader writes to them. For `malloc` and `calloc` it is assumed that they never hand out
  memory that holds a byte of these places; nobody has checked that. Still refused there: `realloc` and helpers of your
  own that hand out or move blocks. Files linked with `-z now` are checked as before. Finished proofs stay as they are,
  unless you proved a theorem of your own about the start states of any header. If your proof uses a theorem of
  `JointClaimOwnGives.lean` by its name, look at its new arguments. See "The loader at a first call" in
  `docs/by-hand/joint-claim.md`.
- **New command `steps`: each path of the code as ONE step.** It reads what `paths` and `plain` wrote and makes a file
  `Steps.lean`. There each path has one theorem that speaks only of the start and of the values that were read, no longer
  of the states in between. Lean checks it like every other file. Use it in the proof, not in the statement. The command does
  not know every instruction; then it says for which path it wrote nothing, and why. See chapter 5 of `docs/by-hand/README.md`.
- **Repaired: `plain` wrote a wrong line for a pair load that moves its base register afterwards** (`ldp x1, x2, [x0], #16`),
  if the base is not the stack pointer: it gave the new address to the stack pointer. Lean refused such a file, so nothing
  false could be proved with it.
- **A function that signs its return address can have constants and variables.** Almost every function of an Ubuntu
  package signs. In a file that Linux can load at any address, `listing`, `paths` and `check` refused such a function
  as soon as you gave `--constant` or `--variable`. The joint claim always had room for it, so they take it now with
  `--joint` and `signs := true`. The older claims still refuse it.
- **A called function without a name can be described by its address.** In a stripped file most functions and variables
  have no name. For the joint claim give `--assumed 'helper at 0x5a0'` to `listing`, `paths` and `check`. For a symbol
  that is no name in C, such as `part.0` from gcc, give `--assumed 'part_0 from "part.0"'`. What such a function does is
  assumed: the result is conditional, and `check` says that a person chose the name or the address. It can't tell
  whether the function at an address is one that it refuses by name, such as `setjmp`. The name that you choose can't be
  one that the file gives to something else, nor that of a C library function that CertiFFI describes.
  - A variable without a name can be given by its address, too, but only in a file that Linux can load at any address:
    `--variable limit=ADDRESS:4`, with its number of bytes.
- **`check --joint` takes a function that gives blocks back through two functions,** such as `free` and a `release` of
  your own, if you say that both belong to one heap (`oneHeap := true`). Nobody checks that, and `check` says so.
  - Plain `delete` of C++ can be described, too, by its name in the file: `_ZdlPv`, or `_ZdlPvm`, which gets the size in
    x1: say in `allowed` which size it must be. Still refused: `new` and every other `delete`, if they don't belong to a
    class. A class's own `new` or `delete` counts as a function of the program.
  - **Repaired:** `new` and `delete` with an alignment or with `nothrow` could be described until now. Such a result was
    always called conditional. Now `check` refuses it.
- **`check --joint` takes a called function that fills a table whose length stands in memory,** as in
  `int fill_names(struct names *l)` with the number in `l->n`. The number must lie in a block that the description names
  as only read and that is never NULL. Then it is the same after the call. Otherwise `check` still refuses the
  description.
- **A store straight into a variable (`adrp`, then `str`) is no longer refused** in a file that Linux can load at any
  address. gcc writes `last = x;` like this. Until now only a load or an `add` could follow the `adrp`.
- **`check` could print an author's own sign or number like the ordinary one.** An author can give `+`, `7` or another
  sign or number a meaning of their own. `check` warns of it below the statement and names it. The printed statement and
  example mark such a place. Until now two cases were not marked there:
  - A number of the author's own was printed like the ordinary number.
  - A sign was printed like the ordinary one in a rare case: it was `private`, and another file of the same proof had a
    private name that was the same.
  - **What was not affected:** what `check` accepts and refuses, and what a theorem says.
  - **What to do:** if an older version warned you with "The author has given signs or numbers a meaning of their own",
    run `check` again with this version and read the statement again.
  - `check` still says under ATTENTION that the text may not show where, for we can't promise that it marks every
    place.
- **The processor model is now v12: the memory ordering of atomic instructions is repaired in part** (IsaWitness
  v0.33). Our model gave some instructions more ordering than Arm guarantees: atomic instructions with only acquire or
  only release (such as `LDADDA` and `LDADDL`), some that throw the value away, and `LDIAPP`.
  - **Who is affected:** you have a theorem about a program with several threads, and the program or a library in it
    contains one of these instructions. With an older version such a theorem did not cover the program on a real chip.
    Read two lists in IsaWitness: the one in the older version's own `docs/TRUST-BASE.md`, and
    [the one of v0.33](https://github.com/CrocSwap/IsaWitness/blob/v0.33/docs/TRUST-BASE.md#known-defect-more-ordering-than-arm-guarantees).
    The older lists do not name all of it.
  - **What to do:** check the proof again with this version. A proof that used the extra ordering now fails, and
    rightly so.
  - **A load barrier after an atomic instruction** (`DMB ISHLD`, `DSB ISHLD`) no longer orders the read of that
    instruction if the register for its result is `WZR` or `XZR`. With another register it still does. A counter of
    references that counts down with `LDADDL`, takes the result into an ordinary register and then uses `DMB ISHLD`
    needs this ordering. We have not proved such a program.
  - **One thread that is alone in using its memory:** such a theorem doesn't rest on this ordering, unless the memory
    is mapped in two ways, see "Known defect".
  - The recorded run of the signing program was replayed with model v12 and today's runtime, with the same result as
    before, and the evidence of all four claims about this program now names the new replay. The replay doesn't test
    the changes. Up to now this evidence named a replay from before the runtime changed in IsaWitness v0.32, and we
    hadn't said so. That is why `C-fidelity`, one of the checks that `tools/gates.py` runs only with `--release`,
    failed in that version. If you have a proof of your own by hand, run `check` again with this version.
- **`check --joint` takes exits beside a function of the program's own that makes a block larger or smaller
  (`.moves`).** Until now it refused such a statement. If the program stops after that function
  returned NULL, the old block isn't lost by that. If it is a new block of this function and still given out, the
  statement must name it, and `check` says so at the exit. Blocks from the caller only with `handedAt`. `realloc` of the
  C library beside an exit is still refused.
- **In a file that Linux can load at any address, `check --joint` takes exits beside functions of the program's own that
  give out, move or take back blocks.** With `malloc`, `calloc`, `realloc` or `free` of the C library it still refuses
  them there.
- **`paths` and `memory` cut long code without a branch by themselves.** If more than 150 instructions follow each other
  without a branch, a call or a cut, they now set cuts of their own, about 100 instructions apart, and print them. If you
  don't use `memory`, give `--only-my-cuts`: there a cut is only more work. Before, `memory` wrote one theorem for
  the whole piece, and for 400 instructions Lean did not finish it within 14 minutes. Such a cut asks for no
  condition: one way is applied to the next. Files that exist stay valid. If you let the tools write the files of such
  a function anew, it has more ways, with other numbers; `--only-my-cuts` gives the old ones.
- **`paths` and `memory` take functions with up to 400 ways.** Until now they stopped at 64 ways in the whole function, though
  the message spoke of the ways between two cuts. Now at most 64 may start at one cut, and at most 400 in all; each
  message says what to do. A function with 72 ways took 11.8 minutes on our machine.
- **Repaired: a set of our own trials could stop early on some disks.** `tricks_memory.py --prepare` took the first of
  several files in a folder, and disks list a folder in different orders. Now it names the file. The step ended with an
  error and never passed anything wrong; `check` and the claim are not touched.
- **Repaired: the example that `example.py` begins didn't fit a function with a stack guard.** At the place where the
  claim asks that the guard lies outside the code it wrote `nofun`, which Lean refuses as soon as the header has `guard`.
  Now a line of its own computes it, and the comment at `guard` says what to put there. Files that are already filled in
  stay valid.
- **`check --joint` accepts a function that you describe also if its address stands in a variable of the program,** as in
  `int run(int x) { return hook(x) + 1; }`. Until now it took only `malloc`, `calloc` and `free` there. Nobody proves
  what stands in the variable: `check` prints it as a condition on the caller. The variable must stay as it is during
  the call. Shown is that your function doesn't change it, and assumed that no assumed function does. Still refused: a
  variable that your function changes itself, and a description that deals with blocks (`.dealing`). The claim is the
  same as before. New in the library for such proofs: `Rest.blrThrough` in
  `CertiFFI/Card/Entry/CallSafety/JointQuietVariable.lean`, the rule for a call through a pointer or a variable of a
  function that makes no system calls. Our own example is in `CertiFFI/Card/Tests/JointClaim/Hook`.
- **Three sentences that `check --joint` prints about called functions are theorems now, for the calls and forms named
  here.** (1) The memory that a description names is there at each call. (2) It can be written where the function may
  change it. (3) A pointer in x2 leads to the one text that the description names, with a zero byte behind it.
  `fromWorksJoint`, `results` and `listedS3` in `CertiFFI/Card/Entry/CallSafety/SaidListed.lean` show this for the calls
  that a statement lists and that came back, in a run that came to its end; (1) and (2) only if none of the structs is
  missing that may be missing. The head of the file names the forms of a description that are not covered, for example a
  place counted from a pointer at which no block is described. For other calls, other forms and other registers the
  sentences are still our argument, and so are the two on blocks that a function takes back. No claim and no verdict
  changes, and `check` doesn't use the theorems.
- **`check --joint` accepts a jump through a pointer into the same file (`lands`) also after a call of a function that
  may make system calls, such as `free`.** Until now it refused that. Such a result rests on one more assumption about
  each of these functions, which `check` prints: if the page of a landing place was not guarded (BTI) at the call, it
  is not guarded when the function comes back. Together with `exits` it is still refused. A list (`lists`) may now
  stand beside `points`, too, if the function may change its nodes and `meet` is empty. If you have a proof of your
  own by hand: where it writes out a `Caller`, the new last field is `lands`, `[]` without such places. Where it
  builds a `QuietView`, the field `gives` has one more premise, about the page tables. Where it shows itself what an
  assumed function gives back (`Gives`), one step can be missing: `PagesStay.of_walks`. A proof that uses only the
  library's theorems for this stays as it is.
- **`check` now says which pointer it means by "or 0 if that pointer is NULL".** The words stood behind the length of an
  array, but meant the struct that holds the length, not the array. A call with a NULL array and a length above 0 is not
  covered, and never was. `check` now names the pointer, also for a block that may be missing. In two places it said
  nothing about NULL and does now: a length worked out from a number in memory, and a pointer moved by one. No claim and
  no verdict changes.
- **New in the library: a quicker check of the words of a code listing.** `Platform.Linked.valid_of_quick` in
  `CertiFFI/Card/Entry/CallSafety/StaticQuick.lean` answers the question that every example asks about its code, with a
  faster test for each word. It is a lemma only: no claim changes, and `check` accepts nothing more. Write
  `theorem checked : Platform.Linked.valid ... = true := Platform.Linked.valid_of_quick (by decide +kernel)`. If your
  theorem asks for `valid ... && outputOK ...`, keep both in one `decide`, with `validQuick` in place of `valid`: in two
  questions Lean works out the common part twice. Measured on `Example.lean` of the handbook's `sum`: Lean took 23.3
  instead of 27.7 seconds for this file, the average of three runs each on one core.
- **`check --joint` takes less time if it asks for more example theorems,** such as `Example.gives_malloc` or
  `Example.hands_0`. For each of them it went again through everything that the theorem rests on, to find its axioms.
  Now it goes only through what it has not seen in the same run. It asks the same questions and refuses the same things.
  How much time that saves depends on the certificate. Measured on three examples of the handbook, only the step that
  reads the whole proof again: 105.6 instead of 125.5 seconds for `copy_text`, 69.2 instead of 89.7 for `more`, 95.4
  instead of 132.9 for `enlarge`, the average of three runs each on one core. For maintainers: `tricks_examples` is a new
  set of trials. In each trial one of these theorems rests on an axiom of the author's own, and `check` must refuse it by
  name.
- **`check --joint` takes exits (`--exit`) also in a program or library that Linux can load at any address.** Until now
  it refused them there. An exit may be a function of the same file or of another library, such as `exit` of the C
  library. For a finished proof without exits, or with exits at fixed addresses, the claim says the same as before. For
  any address the example must show in addition that no exit is the return address and that none lies in memory that the
  statement names. Still refused there: exits together with `malloc`, `calloc`, `realloc` or `free` of the C library. If
  a proof of your own takes `exits` out of `Example` by hand, one step can change: write `.stands` behind it. If it
  builds `Example` by hand from a `Header.Ready`, here called `r`, for a file that Linux can load at any address, Lean
  now refuses `r.exits` there: write `nofun` instead. Such a proof has no exits, for until now `check` refused them.
- **`check --joint` warns of a pointer that may lead to an exit.** Your statement ends at a function (`--exit`), and a
  function behind a pointer is assumed to come back. If the pointer leads to that same exit, and the function there
  doesn't come back, the assumption is false, and the result says nothing about such a call. Until now `check` said only
  in general that coming back is assumed, and didn't name the exit. If you have such a result, look where the pointer
  can lead.
- **`tools/gates.py` also says NOT RUN when a program, a package or the downloaded files are missing altogether.** Until
  now the checks that need them said FAILED. The line says what is missing and which command brings it. If nothing
  failed, such a run now ends with exit code 3 and no longer 1. If a script of yours reads it, look at it again. A check
  that finds something damaged still says FAILED.
- **`tools/prebuild.py` no longer keeps silent when it can't prepare OSWitness.** Until now it ended with exit code 0 and
  said nothing. Now it says what is wrong and ends with 3 if the package is missing, and with 1 if it is damaged or
  incomplete.
- **`check` refuses a function without a length in clear words.** If the program file gives the size 0 for a function, it
  now says so. Before, it stopped with another message.
- For maintainers: **two sets of trials now also have a case that must be accepted.** `tricks_library` and `tricks_codes`
  held only wrong statements, so they could not show that `check` still accepts a right one. The first now begins with the
  example as it is, the second with the finished handbook example `reset_count`; the second set needs `--elf` and `--dir`
  for that.
- For maintainers: **two long sets of trials can run in pieces.** `tricks_signed_calls` takes the names of single trials,
  as other sets already did, and `tricks_memory --prepare` the names of single steps. If only some trials of
  `tricks_signed_calls` or `tricks_guard` were asked for, the last line says how many of how many, and no longer that all
  are as expected. The trials themselves are the same.
- **`tools/gates.py` now says NOT RUN when a check needs something that a normal build doesn't make.** Until now eight
  checks said FAILED on another computer after a good `lake build`, because the rest of IsaWitness wasn't compiled, and
  a ninth because it needs the kernel of our own computer. A tenth, `C-split`, was wrong in the other direction: it
  said OK there although it had looked at nothing. Now the line says what is missing and which command brings it, and
  the last line counts what is OK, failed and not run. An OK that covers less than the whole check says "ran only in
  part". With `--no-semantic`, four checks said OK although they had looked at nothing, among them `G-exec`, which
  looks for extra axioms and for `sorry`; now they say LEFT OUT. If you relied on `--no-semantic` for that, run the
  checks once without it. New exit code 3: nothing failed, but some checks did not run. If a script of yours reads the
  output or the exit code of `gates.py`, look at it again.
- **What `check` prints from your files now gives every `private` name in full.** Until now such a name was printed
  short, with a small cross behind it, as in `step✝`. Two private definitions with the same last name then looked like
  one, and where a public definition had this name, too, the printed text seemed to point to the public one although
  the statement uses the private one. No verdict of `check` rests on this text, so none changes. But whoever compares
  the statement with the request reads it. If you compared a statement in which a name with ✝ stands, compare it
  again.
- **`check --joint` takes `realloc` of the C library** (`--library realloc`). The form was in the claim before; now the
  check opens it, and says in words what is assumed: NULL, and the old block is still there, unchanged; or a block of
  at least the new size that begins with the old bytes, as many as fit in the new size, and the old block is gone. The
  new one may stand at the old address. What stands behind the old bytes is unknown. The proof owes that the size is
  not 0: with size 0 glibc frees the block and answers NULL, so such a call is not covered. As for `malloc`, a call in
  which Linux first has to bring in the new memory is not covered either; for a block that grows by a lot that is the
  usual case. One more theorem is asked for, `Example.moves_realloc`: a call with a real old block, in which a new one
  fits. The description has been compared with glibc 2.39 of Ubuntu only. Still refused: `realloc` through a pointer or
  a variable, beside an exit, beside a function that may end the program (`mayEnd`), beside a helper with `.dealing`,
  and beside an allocator of the program's own; and `reallocarray`. A whole example is `more` in the handbook.
- **`check` refuses a statement that compares nothing of a result.** If a statement named 0 bits of a result, or only
  bits above the 64 of a register, it was true whatever the function returns there. `check` accepted it, and no line
  said so. This concerns only claims in their plain form, such as `Claim.Scalar` or `Memory.Works`; the Certified
  forms and `check --joint` refused it before. Now all refuse it. They also refuse an answer that names bits above the
  64 beside real ones, and a number of bits that is not one fixed number, as in a theorem for every n. No theorem was
  false. If you have a result of `check` for a claim in its plain form, look in its statement at the number of bits of
  each result.
- **`check` says more often when a length is counted with all 64 bits of a register.** If the C type is shorter, such
  as `int`, a caller may leave anything in the upper half. Until now only `check --joint` said so, and not for every
  kind of length. Both have a line of their own for a register that gives only the greatest length of a text. If
  `check` can't read how an array is counted, it says that, too. `check --joint` already refused a length that Lean's
  kernel can't compute; now it also refuses one if the number that it is computed from, or a limit inside it, can't be
  computed. This changes no other verdict. If your letter rests on such a result, look whether it says this.
- **The handbook's tool no longer calls a file checked that `check` has not read.** With `--whole`, a file that
  neither Proof nor Example imports got the verdict of the example. Now it is compiled, and its line says so.
- **`__explicit_bzero_chk` has a reviewed description in the library:** `explicitBzeroChkSays` and
  `explicitBzeroChkModel` in `CertiFFI/Card/Entry/CallSafety/LibraryDescribedErase.lean`, for a function that is given
  with `--assumed __explicit_bzero_chk`. gcc calls it for `explicit_bzero` with `-D_FORTIFY_SOURCE`. The bytes are 0
  afterwards. The caller owes that the pointer is not NULL, also for 0 bytes, and that the length is not above the room
  in x2. It is an assumption, read against glibc 2.39 of Ubuntu only. It doesn't say that no copy of the old bytes is
  left in registers or on the stack; `check` prints that. A whole example is `session_end` in the handbook.
- **`__memcpy_chk` has a reviewed description in the library:** `memcpyChkSays` and `memcpyChkModel` in
  `CertiFFI/Card/Entry/CallSafety/LibraryDescribedCopy.lean`, for a function that is given with `--assumed
  __memcpy_chk`. gcc calls it for `memcpy` with `-D_FORTIFY_SOURCE`, the default of Ubuntu, if it knows the size of the
  target but not that the length fits. The caller owes that both pointers are not NULL, also for 0 bytes, that the
  areas share no byte, and that the length is not above the room in x3. It is an assumption, read against glibc 2.39 of
  Ubuntu only. A whole example is `read_code` in the handbook. For a larger length the real function ends the program.
- **`__vsnprintf_chk` has a reviewed description in the library:** `vsnprintfChkSays` and `vsnprintfChkModel` in
  `CertiFFI/Card/Entry/CallSafety/LibraryDescribedFormat.lean`, for a function that is given to `check --joint` with
  `--assumed __vsnprintf_chk`. gcc can call it for `vsnprintf` with `-D_FORTIFY_SOURCE`, for example in a function of your
  own that takes a format and more arguments. The description is for one format, which your statement names. It says
  what is written, cut to the room, and that the answer is the length of the whole text; or that the call fails, with a
  negative answer. It knows ordinary characters, `%%`, `%s`, and `%d`, `%u` and `%x`, these three also with `0` and one
  digit for the width. It was read in glibc 2.39 of Ubuntu only.
- **The joint claim takes bytes that say themselves where they end (`coded`) also right behind a struct**, as in a list
  whose head the function writes while it only reads the entries. The struct must always be there, and the distance must
  be its size. For a described function the old rule stays. No statement that was accepted before is refused.
  `codedSound` has one more argument, the first: a proof by hand that names it must add `true`.
- **`check --joint` no longer says of `strtod` that nobody has looked whether it makes system calls,** if the statement
  uses the library's reviewed description. Another AI agent has looked, by a script, in the machine code of glibc 2.39
  of Ubuntu. The new line says that nobody has proved it, and that for another library somebody has to look again.
  `__explicit_bzero_chk` and `__memcpy_chk` have the same line; for these two an agent has read the code. For all other
  functions nothing changes.
- **The guide's runner, `walk_gen.safety.matrix`, now removes what it compiled.** It left the compiled files of its
  generated module in `.lake/build`, and `tools/gates.py` then said FAILED at `C-generic`, although nothing was wrong.
  Now it removes them at its end, also after an error or Ctrl-C. What was there before the run stays, and the runner
  names the folder: if an older version left it, delete it.
- **Repaired: with Python 3.11 `check --joint` and `memory` stopped with a SyntaxError before they did anything.** The
  documentation promised Python 3.11 or later at first, but some lines used a form of f-string that Python knows only
  since 3.12. What the tools write is the same, and a new unit test looks for such lines. We had no Python 3.11 here:
  the files were read by the rules of an older Python, not run with 3.11.
- **`check --joint` takes a function of the program's own that makes a block larger or smaller**, as `realloc` does for
  the C library (`.allocator` with `.moves`). The header says which argument holds the old block, which the new size,
  and at a multiple of what a block begins. If it answers NULL, the old block is still there; else the new one begins
  with the old bytes, as many as the old block has, but no more than were asked for, and the old one is gone. One
  function that hands out blocks and one that takes them back may stand beside it. All of this is the author's word,
  and the answer says so in its first lines. It also says what the function gets in its other arguments, for example
  the old size, or that nobody has shown it. A second theorem is asked for, `Example.moves_...`: a call in which the
  function gets a real block and a new one fits (`Header.ExampleMoves`). `both_moves` shows that both answers are
  possible there. Still refused: such a function beside an exit (`exits`) or beside a helper with `.dealing`, and one
  that may end the program instead of coming back (`mayEnd`).
- **`check --joint` claims less in five sentences.** They said more than the certificate shows. (1) Beside a function
  that is named by its place, a function behind a pointer was called "really reached"; shown is only that it is reached
  if the other one may answer anything. (2) and (3) "For some calls the function does not come back": with several
  answers, listed calls, a type `Choice` of the author's, or a called function that may end the program, `value` only
  allows such an end. (4) and (5) With several answers `fresh` and `gone` name the blocks of each answer. No verdict
  changes, and no theorem was false. If you have such a result, look whether your letter repeats one of these sentences.
- **`check --joint` also says when the code takes addresses in the program file,** and what of the data there was compared.
  `check` without `--joint` already prints this line; in the joint answer it was missing. No verdict changes, and nothing
  that was printed was false. If your letter rests on a joint answer, look whether the function reads a table or a variable
  of the program that the letter doesn't name.
- **`check --joint` prints for which answers of the assumed functions a statement holds.** Until now it said for every
  `Choice` but `Unit` that the statement holds "whatever such a function computes". That was too much if the type or
  `models` leaves something out, for example by a condition on the function. Now `check` prints the type and says that the
  statement holds only for its members. No verdict changes, and no theorem was false. If you have such a result, look at
  both and at what your letter says.
- **`check --joint` names more of what a statement asks or leaves open.** What it asks: the number of which the address of
  each block and array must be a multiple, a pointer that is never aligned (`shifts`), a length that counts with all 64
  bits of its register, and bytes that are complete by the author's own rule (`coded`). What it leaves open: bytes of the
  caller that may hold anything afterwards (`loose`, `.scratch`), a value in one of the cases of the result (`anyOf`), the
  other bits of a result of fewer than 64, x0 without a result, x18 with `free18`, and in the list of calls the address of
  a pointer. None of these conditions is new, and no verdict changes.
- **`check`, the plain look at the code of an assumed function:** it called the assumption false if the answer of the
  function depends on data in the program file, also where the statement allows that, for example for a counter that the
  function keeps for itself. The sentence now says what would really make the assumption false. No verdict changes.
- **Joint claim, a pointer into a file that Linux may load anywhere (`points` with `.anywhere`):** a statement could
  name the address of the example's own load as a number, in `allowed` or in the header. Then it held at that one load
  address and said nothing about any other, but `check` still printed FOR EVERY LOAD ADDRESS. No theorem was false. If
  you have a result with `points` for such a file, check it again with this version. Now the header may not name such a
  number, and the example must show that the call is allowed at every load address. A proof with `points` in a file with
  `.anywhere` needs one more line in its example, see "A pointer into a file that Linux may load anywhere" in
  `docs/by-hand/joint-claim.md`. For claims without `points` the example must show the same as before but for the size
  limit: in a file that Linux may load anywhere the blocks that the caller hands over (`handed`) count, too. The
  condition has a new name in the library. If Lean stops there in an old proof, also in one at fixed addresses, with
  "don't know how to synthesize placeholder", write out the call, for example `(allowed_ (H.seen first))` in place of
  `(allowed_ _)`, with the names of your proof. Claims at fixed addresses stay as they were.
- **`check --joint` takes helpers that replace a block of memory or give one back**, such as `grow(&buffer, n)`, which
  gets a new block, copies the old bytes and frees the old block, or `drop(&buffer)`. You describe the helper yourself
  (`.dealing` with `.told`): which places may hold the address of a block that it gives back, and for each way that it
  can end, which blocks are new and which are gone. Nobody proves its code. The answer names everything that is assumed
  about it, and what is proved at each of its calls: the block that it may give back is still given out then. If two
  functions deal with blocks, each description must say that both belong to the same allocator (`oneHeap`); the claim
  knows only one heap. The example file needs one more theorem, `Example.told_` with the helper's name. It shows a call
  in which the function really comes to the helper, and that an answer with a new block fits there or, if the helper
  never gives one, an answer in which a block is gone. Still refused beside such a helper: exits, a list of the calls,
  buffers behind the fields of structs, a list linked by pointers, an allocator with `.allocator`, a second function
  that takes back the block in a register, and a call of the helper through a pointer. No whole proof has gone through
  `check` yet with such a helper that may also end the program (`mayEnd`). A whole example is `enlarge` in the handbook.
- **Proofs by hand: the example call of a long function needs less memory.** For a function with more than 256
  instructions `memory --example` now writes the instructions in blocks of 64 and lets Lean look at one block at a time,
  with the new library file `PlatformWords.lean`. Not for functions that sign their return address or that call others;
  there, and for shorter functions, the text is as before. For a function of 300 instructions the whole `check` took
  7.4 GiB. The statement of the example doesn't change. Finished examples stay as they are.
- **An example that has to reach a call can take the way from the proof:** `JointReached.lean`. `Header.ExampleGives` and
  its like, and the clause of `Example` about a function behind a pointer, ask for one call in which our function really
  comes to its call of an assumed function, with all that it owes. `Header.reached` gets that from the lemmas that prove
  `works`; `Header.reached_behind` does the same for a call that lies behind other calls, for example a `free` after a
  `realloc` that has answered NULL. `Header.reached_with` also keeps a fact about the call, such as the number of bytes it
  asks for, without which nobody can say that a new block fits. No claim changes.
- **`check` now also prints that the memory of the statement and the return address must lie below address 2^55.** The
  condition is not new: until now it stood in the claims and in the documentation, and `check` printed it only for one
  kind of block. It also says how to read 'as before' if another thread changes other memory during the call.
- **`write` has a reviewed description in the library:** `writeSays` and `writeModel` in
  `CertiFFI/Card/Entry/CallSafety/LibraryDescribed.lean`, for a function that is given with `--assumed write`. The answer
  is -1 or a number from 0 to the number of bytes given. It is an assumption, not a proof: it holds only under three
  conditions, which `check` prints: the call comes back, the descriptor does not lead into the program's own memory, and
  nothing in between gives an answer above the number of bytes given.
- **`check` refuses two misleading numbers in the library's plain claims:** `kept` above 18, which from 20 on lets a
  function destroy registers that C protects, and a result register above x30, which doesn't exist. This holds for every
  claim of the library that the statement uses, also in a definition of your own, in a premise and in the statement of a
  callee. For a result in x2 to x30 `check` prints a line, for C returns nothing there, and also for `Kept` with 20 or
  more in words of your own. Earlier versions accepted all of these without a word. No theorem was false, but the
  statement could be misread. If you have an old certificate, look at these two numbers.
- **Rules for a function with vector registers that also gets memory from an allocator:** `JointHeapVector.lean`. Until now
  the rules for vector registers (`HeapVec`) left out headers with an allocator, and those for an allocator (`HeapRest`)
  left out vector registers. `VecHeap` has both: own steps, calls of the program's own functions, calls of assumed ones,
  also through a pointer, and `allocator`, `allocatorMove` and `takes` in the words of `LibraryHeap.lean`. No claim changes.
- **A command begins the example call of a joint claim:** `python3 -m tools.open_door.example` writes `Example.lean`
  from a short text that says how the machine stands at the call: registers, stack, bytes in memory. What follows from
  this text is proved in the file; 31 marked places stay for the author. See "Begin the example with the tool" in
  `docs/by-hand/joint-claim.md`. With it comes `Header.aligned_everywhere` in
  `CertiFFI/Card/Entry/CallSafety/JointExampleFacts.lean`: alignments that are right at load address 0 are right at
  every one.
- **NEW CLAIM: an array may begin at a pointer plus a number from memory.** In the joint claim the new place
  `.plus p q offset size` stands for the address `p` plus the unsigned number that lies `offset` bytes behind `q`, as in
  `v->base[v->begin + i]`. Memory at `p` itself may belong to somebody else. Only for the statement's own arrays, with
  elements of 1 byte. `check` prints the pointer and the number, and that calls are left out in which their sum with the
  length is more than 2^55. One example: [view_at](docs/by-hand/examples/view_at). Finished statements mean what they
  meant. A proof that goes through all kinds of `Place` has one more case.
- **`check --joint` takes a function that asks for memory and ends the program if it gets none.** A header can now name
  exits (`exits`) beside `malloc`, `calloc` or an allocator of the program's own. Condition: `listed` names every
  function that hands out blocks. So the statement sees each answer and can say that the function leaves only if there
  was no block. New blocks that are still given out at the exit must be named there. Not supported yet: exits together
  with blocks that the caller hands over (`handed`), so also exits in a function that only calls `free`. In the claim, a
  way of the function now ends at the first instruction of an exit, too, if there is an allocator (`Header.fars`): what
  the code behind the exit does with memory is no part of what is assumed. For every header that was accepted before,
  the claim says the same.
  - Proofs by hand: `HeapRest.ends_exit`, `leave` and `leaveCall` (`JointHeapExit.lean`) begin and end such a proof;
    `HeapRest.mallocView` and `mallocStays` (`JointHeapView.lean`) are for a new block that is handed on unfilled, and for
    a block that is there already when `malloc` is called again. A whole example with two calls of `malloc` is in
    `CertiFFI/Card/Tests/JointClaim/TwoBlocks`.
- **`check --joint` takes one list linked by pointers.** A header can describe a list (`lists`): where its first
  pointer stands, the size and the fields of a node, and at which byte the pointer to the next node stands. The answer
  says all this, that a list which runs in a circle is not covered, and, for a statement without `steps`, that the
  result gives no bound on the number of steps. If `allowed` demands that each node points back to the one before it
  and that a pointer to the last node is right (`ListOrder.holds`, as a part of its own joined by "and"), the answer
  names this condition; if `check` doesn't find it, the answer says so and asks you to read `allowed`. A function may
  also give one node back to `free`, or to one function behind a pointer that you describe: the first node in which a
  field holds a given number (`.node` in `handedFrom`). Beside it blocks may be handed over that are named by one
  pointer each (`.at_`).
  Refused by name: two lists, a link into the middle of a node, a node as the result, and a list together with new
  blocks, with an allocator of the program's own, or with `structs`, `coded`, `points` or `vars`.
- **The examples assume that `malloc` and `free` may use 4608 bytes of stack; until now most said 512.** The `malloc` and
  `free` of glibc 2.39 (Ubuntu 2.39-0ubuntu8.9) can need up to 1,568 bytes, in a rare case about 4,400, so a result with
  512 says nothing about such calls. No proof was wrong: the number is an assumption, and `check` prints it. If you
  copied it, raise it in your proof. [joint-claim.md](docs/by-hand/joint-claim.md) says how to choose it.
- **Saved registers in proofs by hand:** `CertiFFI/Card/Entry/CallSafety/SavedRegisters.lean` has one rule for each
  instruction that saves x19 to x30 on the stack or loads them back. Each rule gives what the step proof of `paths` asks
  for at this instruction, and at the return that x18 to x30 and SP are as at entry, or all of them but x18 for a claim
  with `free18 := true`. There the frame begins with `stp x, y, [sp, #-F]!` and ends with `ldp x, y, [sp], #F`.
  `SavedFrames.lean` beside it has the rules for a frame that begins with `sub sp`, for a stack pointer that is lowered in
  two steps, and for values of the function's own in the frame, of 4 or 8 bytes, also across a call. So far these rules
  are tried only in the small examples beside them, not in a whole proof through `check`. There is no rule yet for d8 to
  d15. The proofs that `memory` writes do not use these files. Small examples with wrong versions are
  `Tests/JointClaim/SavedRegisters.lean` and `Tests/JointClaim/SavedFrames`.
- **NEW CLAIM: loads and stores at any address, named in the header of the joint claim.** Code that takes numbers out of
  a file or a packet reads them wherever they stand, and compilers clear two fields with one store that begins at no
  multiple of its size. Two new fields at the end of `Header`, `unalignedLoads` and `unalignedStores`, name these
  instructions, also in called functions. If a list is not empty, every load or store that states less than its full
  alignment must be named. `check` prints each with its place in the file and refuses if `--any-address` names others.
  Beside them it prints for each block, array and list node of the header where it may begin: naming a load does not
  lift the condition that an array of 4-byte numbers begins at a multiple of 4.
  Both lists are empty unless you write them, and then the claim is the old one (`empty_as_before`). `paths` takes
  `ldrh` with post-increment at any address, too. Two examples: [read6](docs/by-hand/examples/read6) and
  [clear2](docs/by-hand/examples/clear2).
- **Rules for buffers behind the structs of an array: `BufferRules.lean`.** From the premise of the claim to what a
  loop needs: is buffer `k` of struct `i` there and how long is it (`StructsGiven.buffer`), may bytes `j` to `j + n -
  1` be read and with which value (`BufferHere.word`), do they lie in the areas of the claim
  (`StructsGiven.buffer_span`), and what is left of them after a store elsewhere (`BufferHere.after_store`).
- `check` accepts registers that an assumed function leaves alone although the calling convention lets it change them
  (`keeps` in an entry of `assumed`). A compiler that has seen the code of a called function can keep a value in such a
  register across the call, and if the called function is assumed and not proved, the proof about its caller needs this.
  It is an assumption: `check` prints it in a line of its own. It also looks at every instruction of that function in
  the file and refuses if one of them writes the register, if it can't tell what an instruction writes, or if the
  function calls another one, makes a system call or jumps out of itself. This look proves nothing; a jump through a
  register it can't follow, and then the line says so. Only x0 to x15 without the registers of the result, only for a
  function given with `--assumed`, called by its name, whose code stands in the same file. The claim is unchanged.
  Example: [priced](docs/by-hand/examples/priced).
- **`ldr` with an index register, `strh` and `sturh` at any address.** A header can name these three as well, in the same
  two lists, and a forgotten one is refused in the same way. `listing` and `paths` take `strh` and `sturh` with
  `--any-address`, which they refused before. Not among them: `strh` with an index register or one that moves its
  register, and `ldrh` with an index register. One example has all three: [take4](docs/by-hand/examples/take4).
- **Two library files compile much faster, without a raised limit:** `JointOfVars.lean` in 4 seconds instead of about
  100, `JointOfGuarded.lean` in 5 instead of 76. They say "there is no such assumed function"
  with `fun _ m => absurd m List.not_mem_nil`.
- **`check --joint` takes an assumed function that may end the program instead of coming back**, as `xmalloc` or
  `die_if(...)`. Write `mayEnd := true` in its description, or, for an allocator of the program's own, `true` as the
  last word of `.allocator`: then it also never answers NULL, and your function needs no test for it. It is not assumed
  that a return comes, only that each one that comes is as described; for what your function does before the call and
  after each return all is asked as before. The answer says so for each such function, and that the statement doesn't
  tell when the program ends. Its other sentences about the return, the exits and x30 name such a call, too. Only
  together with system calls (`outside`); for a function that never comes back write an exit, as before. An own example
  is [node_must](docs/by-hand/examples/node_must).
  - Proofs by hand: a `Far` has one more part, `mayEnd`; `Sure` has two more cases, `farEnd` and `lastEnd`; the
    assumption of a function gives `Answers` in place of `Behaves`, and `Answers false` is `Behaves`.
- **`check --joint` ends with NOT CHECKED if the judging program leaves out any field that it was asked for.** Before,
  some fields could be missing without a word.
- **`nofun` is fast for an empty list of assumed functions.** Lean's own `nofun` first takes an assumption apart into
  all its fields, and each new field makes that dearer: one of our finished proofs used 198,025 of the 200,000 steps
  that Lean allows. Where `CertiFFI.Card.Entry.CallSafety.Claim.Joint` is open, `nofun` now looks first whether the list
  is empty. If no list is empty, it is Lean's own `nofun`, with the same messages. No statement changes. Where the
  namespace is not open, `nofun` is Lean's own, and in this version it needs more steps than before, because an
  assumption has more fields: in one example 185,000 in place of 67,000. If a finished proof of yours reaches the limit
  there, write `open scoped CertiFFI.Card.Entry.CallSafety.Claim.Joint` in front of it. The file is
  `CertiFFI/Card/Entry/CallSafety/NoMember.lean`; `JointClaim.lean` imports it.
- **`check --joint` takes buffers behind the fields of an array of structs.** For an array that the function only
  reads, a header can say which field of each struct is the address of a buffer and which its length in bytes, if
  wanted only for structs in which a third field has certain values (`buffers`). The answer names all these fields,
  says that the length is read without a sign, and when a NULL pointer is covered. Own examples are
  `Tests/JointClaim/Zeros` and, for a function that also writes memory, `Tests/JointClaim/SecondPiece`. Still refused:
  buffers in a statement that also speaks of blocks of the heap.
- **Rules for STRH and STURH with a fixed offset at any address:** `stepStrhUNormalTimed` and `stepSturhNormalTimed` in
  `CertiFFI/Card/Walk/StoreAnyAddress.lean`, with a use of each across the end of a page.
- **Two messages named the wrong thing.** When the part that `states` adds to `Paths.lean` was changed, `check` told you
  to run `states` again on a folder of its own that is gone afterwards. Now it names the folder of `--dir`. And `memory`
  advised `--never` for a file that is loaded at any address, although it does not take this option there. Now it says
  so first, and what to do in its place.
- **The claim assumes more of a function that may take a block back and leaves it alone.** After the call everything can
  still be used that did not belong to the library before it, but for the blocks that it took. The claim said this in
  two pieces, the block and everything else, and at the end of your function that wasn't enough for a store that crosses
  the border of the block. This is about `realloc` when it answers NULL (`.moves`) and about helpers that say which blocks
  they take (`.told`). `check` took neither before, so no earlier result changes. For `malloc`, `calloc` and `free`
  nothing changes. How the end follows is in `CertiFFI/Card/Entry/CallSafety/JointHeapEnds.lean`.
- **`check --joint` takes a function that is assumed several times, and knows two more library functions.** Each entry
  has lines of its own in the answer, with the places of its calls: what was assumed there, and whether that
  description is the library's reviewed one. If the author has written one of them, `check` adds that nobody has
  compared the descriptions with each other. All entries of a function must name the same stack and the same system
  calls and say the same about the C library's memory and `errno`, and `listed` names all of them or none. New in the
  reviewed list, for glibc 2.39 of Ubuntu: `fputc`, and `__fprintf_chk` with one fixed format for each entry. In the
  format may stand ordinary characters, `%%`, `%s`, and `%d`, `%u`, `%x`, these three also with `0` and one digit,
  with at most five arguments. That description with any other format is refused. Both hold only if the stream does not
  lead back into the program's own memory, as one from `fmemopen` does; `check` prints this condition with the others.
- **The joint claim: one function may be assumed several times, at different calls.** A header may name the same
  function in several entries if each names it by its place in the program, describes it and only calls it, if it
  neither takes nor gives back memory of the heap, and if no place of a call stands twice. An own example, `two_ways`,
  assumes `tenfold` once for 1 and once for 2. Lean can't tell you whether two descriptions of one function fit
  together: if they don't, the result says nothing. If you have a proof of your own: `Header.Distinct`, which your
  example call must meet, has a new form. An old proof stops there, for example at `List.nodup_nil`. Try
  `by unfold Header.Distinct; decide`. For no or one assumed function it is now `.nil` or `List.pairwise_singleton _ _`;
  for two see `Tests/JointClaim/SetText/Machine.lean`.
- **`check` accepts the tactic that `states` writes (proofs by hand).** The handbook recommends `by flat_NAME` for a
  proof that stops at a time limit, but `check` refused every `Paths.lean` with the line that defines this tactic, and
  its advice did not help. Now it lets this one line through, if everything behind the heading of `states` stands there
  exactly as the command writes it. In every other place the word `macro` is refused as before. If you have taken the
  line out of a `Paths.lean`, you don't have to put it back.
- **Handbook: two examples with a function that calls another one of the program.**
  [choose](docs/by-hand/examples/choose) calls a function that has a joint claim of its own, whose claim allows two
  answers; it is checked. [node_new](docs/by-hand/examples/node_new) gets new memory from a helper that calls `malloc`,
  and the helper is proved along; the result is CONDITIONAL on `malloc`.
- **Rules for proofs about lists linked by pointers.** New in `CertiFFI/Card/Entry/CallSafety`: `ListWords.lean` has
  words for "the list is in order at the call" and "this list stands there afterwards", `ListClaimRules.lean` and
  `ListTakeOut.lean` rules for searching a list and taking a node out, `JointGoneRules.lean` the memory at the end when
  a block was given back on the way, and `ListLink.lean` a write onto the link of a node. Lean has checked our own
  example with the first four: `forget` finds an item, takes it out of the list and frees it
  (`CertiFFI/Card/Tests/JointClaim/Forget`). What `free` does is assumed there. No function has been proved with
  `ListLink.lean` yet. `ListOrder.lean` says "the list is in order at the call" by numbers and places alone, the form
  that `check` looks for in `allowed`.
- **Handbook: an example with a list linked by pointers, [has](docs/by-hand/examples/has).** Is an item with this number
  in the list? It only reads, for a list of any length, and assumes nothing about another function. The proof shows how
  to walk along the list with `given_load` and `given_next`.
- **The example `forget` stands in the form that `check` takes.** In `CertiFFI/Card/Tests/JointClaim/Forget`, `Named.lean`
  ends with the certificate in which the node that may be given back is written out (`handedFrom`), and with the
  example call that `check` asks for beside it (`Example.hands_0`). The example assumes 4,608 bytes of stack for
  `free`: by a count from the machine code of glibc 2.39 a rare case can need 4,368.
- **`plain` puts more instructions into ordinary values (proofs by hand).** New are AND, BIC, ORR, ORN, EOR and EON with
  every shift and those that set flags (`tst`, `ands`, `bics`), sums with a carry (`adc`, `adcs`, `sbc`, `sbcs`), long
  products and multiply-add (`umulh`, `smulh`, `umull`, `smull`, `madd`, `msub`), `extr` and `ror`, shifts by a
  register, division, `csinv` and `csneg`. Lean checks each of these equations, as before.
- **`plain` says what it did not write.** Its last lines name the instructions without a plain form, and those that have
  no line in `Plain.lean` at all: with vector registers, calls, the return, and ways that `paths` left out. Before, it
  could say `2 plain, 0 not plain` for a function of eight instructions. The number counts different instructions, not
  places.
- **Proofs by hand: call a function that has a proved joint claim.** `callJointSome` in
  `CertiFFI/Card/Entry/CallSafety/CallJoint.lean` takes the claim of the called function (`WorksJoint`) and leads the run
  of the caller from the BL to the instruction behind it. If the claim allows several ends, the proof has to go on from
  each. `callJointKeepKey` in `KeepKey.lean` beside it is the same for a caller that signs its return address. Only for
  called functions that assume no other function themselves, leave at no exit and work without vector registers.
- **`check --joint` takes a stack guard in a program with fixed addresses** (`-static -no-pie`). So far it refused every
  such function. `check` finds the place that holds the guard's address in the program file and compares it with your
  header. It refuses if that isn't certain: no table of symbols, more than one such place, a place outside the part that
  is closed for writing after the start, or shared libraries. What the start code of the program does with the place is
  trusted, not proved, and `check` says so. See [stack-guard.md](docs/by-hand/stack-guard.md#with-the-joint-claim).
- **`check` takes a function name with `from` in a file that is loaded at any address.** Some functions have a name that
  Lean can't use, such as `f.constprop.0`, and some share their name with another function of the file. For such a one
  you write `my_name from "f.constprop.0"`, or `my_name from "f" in "file.c"`. `listing`, `paths` and `memory` did so
  already, and now `check` does, for `--function` and `--callee`, with and without `--joint`. Two readers choose the
  function separately, and `check` stops if they differ. The answer names the function as the program does, with address,
  size and source file. Still refused in such a file: a name with `from` behind `--assumed`, and a range of addresses.
- **`check --joint` prints one more condition for an assumed function behind a pointer or a variable.** The address must
  not lie in the code that was compared: neither in the function itself nor in a called function that is proved with it.
  For a call with such an address the result says nothing. The claim always demanded this, and nothing else is accepted
  or refused because of the new line. If you have such a result, look whether your answer says it.
- **Handbook: does your statement cover your real calls?** [real-calls.md](docs/by-hand/real-calls.md) has three questions
  for each statement and a script for gdb. The script stops your program at each call of the function, looks up your
  conditions, and counts how many calls meet them. `check` can't tell you that.
- **Handbook: new memory from a function whose address stands in a variable.** The example
  [cell](docs/by-hand/examples/cell) proves a function with `do_malloc(4)`, where `do_malloc` is a variable of the
  program. What the function there does is assumed, so the result is CONDITIONAL. The rule for such a call is in
  `CertiFFI/Card/Entry/CallSafety/JointHeapVariable.lean`.
- **Handbook: an array whose length the function isn't told.** The example [swap_at](docs/by-hand/examples/swap_at) proves
  `p[i] = v` for every length above `i`.
- **Proofs by hand: the short form of `StructArray` needs a fifth part.** If your statement writes an array of structs
  as `⟨first, count, texts, gone⟩`, add `[]` at the end: `⟨first, count, texts, gone, []⟩`. Without it Lean refuses the
  file. The same holds for one struct of the array, `StructRow`: write `⟨fields, texts, []⟩` in place of
  `⟨fields, texts⟩`. If you write the names of the fields, nothing changes. The new field, `buffers` in both, is for
  structs that hold the address and the length of a buffer, see the entry on buffers behind the fields of an array of
  structs. Proofs of `StructsGiven` need a sixth part, for the buffers, and a proof about the example call says of each
  array of structs that it shows its buffers, too; `nofun` does that if there are none.
- **`check --joint` sees one answer in more statements.** It printed `SEVERAL ANSWERS` for every `value` that was not
  written with `exactly`. Now it also sees one answer in `fun choice arguments contents answer => answer = ...`, with or
  without more conditions joined to it by `∧`. Nothing else is accepted or refused because of this.
- **The joint claim takes functions with more callees and tables.** For a file that is loaded at any address, at most 17
  things could move with it: the function, those it calls, tables, variables, assumed functions. Now the number of pairs
  counts: the things that move times the areas that stay (stack, structs, arrays, each node of a list, each block that
  the caller hands over, return address), at most 1,139. The limit for the sizes is as before. An example call with more
  than 67 areas that stay, for example with a long list, can now be refused where it was accepted. Then take a shorter
  list in the example.
- **Repaired: `check --joint` could accept a statement that no call can meet.** This concerns proofs by hand for
  programs with fixed addresses (`Load.fixed` in the statement). The proof contains an example call, sometimes
  several, to show that the conditions of the statement can be met. An example could stand at another load address
  than 0, where such a program never is. So a statement whose conditions exclude each other, for example two different
  addresses for one pointer, could get `VERDICT: checked`, whatever result it promised. No theorem was false, but such
  a statement says nothing about your function. Now every example must stand at load address 0.
  - The gap is in every version with `check --joint`. In the first of them we know of no condition with which it does
    harm; from commit a4eaf58d on there is one. We tried it on 788b8105 and read the others.
  - If you have such a result, run `check` again with this version. Or look at the proof of each example call,
    usually in `Example.lean`: the first value in it, as in `refine ⟨0, ...`, is the load address and must be 0.
  - If your examples stand at 0, you probably have to change nothing, with one exception: a proof for a program with fixed
    addresses that has the theorem `Example.gives_malloc` or `Example.gives_calloc`. There write `.fixed` behind the
    last argument of `ExampleGives`, and also of `Ready` if your file uses it. `check` prints the exact line for the
    theorem itself; the example `copy_text` shows all three places.
- **The Linux rules are closer to Linux again** (OSWitness v0.32). This matters only if you have a proof of your own
  about a program that makes these calls:
  - `mremap` with an old length above 2^64 - 4096 counts it as 0, as Linux does.
  - `mremap` leaves the free space below the stack as it is, as Linux does.
  - If Linux can't write the rseq area of a program, it may end the program, even if the program has a handler for
    SIGSEGV.
  - `kill`, `tkill` and `tgkill` may remove waiting signals: SIGCONT removes stop signals, and a stop signal removes
    SIGCONT.
  - `mmap` at a fixed address in the last 4095 bytes may return this address, which a program reads as an error number.
  - `openat`, `lseek`, `fcntl`, `newfstatat`, `faccessat` and `readlinkat` may fail with every error number from 1 to
    4095. `lseek`, `newfstatat` and `faccessat` may also wait or start again. A proof that goes through the numbers one
    by one has to change.
  - New: without `MREMAP_FIXED`, `mremap` takes only a place where nothing was mapped before. So you can prove that a
    `realloc` which moves memory this way overwrites no other memory.
  - New: if `setuid`, `setgid`, `setreuid`, `setregid`, `setresuid`, `setresgid` or `setgroups` gives 0, the change was
    made, unless a seccomp filter answers in place of the call. Before, the rule left that open.
  - New: an exit prints nothing itself, and neither does a kill by a seccomp filter. So you can prove what a whole
    program prints. The output is what the program itself wrote.
- **The runtime of the Arm model comes from another source** (IsaWitness v0.32). These are the nine Lean files that the
  model needs at the start. Seven now come from the main Sail repository, most of them changed, and two are part of our
  project. All stand in IsaWitness itself; the build fetches none of them. Up to v0.31 the runtime was built from files
  of `rems-project/lean-sail`. If you have a proof of your own by hand, run `check` again with this version.
  Some names of the old runtime are gone: the case `InfiniteNondeterminisim` of `Sail.Error`,
  `Sail.bitvec_to_vecbytes`, `Sail.vecbytes_to_bitvec`, `Sail.bitvec_to_vecbool`, `Sail.vecbool_to_bitvec`,
  `Sail.Result.map`, `String.takeStr`, `String.dropStr`, and the modules `Sail.ArchSem` and `Sail.ArchSemSequential`.
  From IsaWitness itself two modules with tools for proofs are gone, `IsaWitness.ModelIface.Summary.Frame.Lib` and
  `.Sig`. Two instances of the runtime have lost `PreSail.` in front of their names. A proof that uses one of these
  names needs a change. 109 constants of the runtime take their implicit arguments in another order; that matters only
  where a proof writes them all, with `@`, or where a tactic picks an argument by its position.
- **Proofs by hand on the joint claim: most old proofs need small changes.** A result that you have stays good for the
  version that it names; the changes are needed only if you want to check it with this one. The statement stays as it
  is, unless it writes a `Reply` out in full.
  - In a file that writes an `Own` of its own, often the `Example.lean`, `comes` takes four arguments in place of
    three: `comes := fun _ _ _ _ => False`. Of our nine examples `combine` needed no change, and in `down`, `given` and
    `text_size` this was the only one.
  - A `Call`, `⟨number, first, back⟩`, has one more part, `dealt`: `⟨number, first, back, .none⟩`. In the part on what
    follows after the call (`rest`, `post`, `onNull`, `onNew`), twelve rules give you a new name for it behind the state
    after the call: `HeapRest.call`, `.callStays`, `.inner`, `.tail`, `.jump`, `.blrStays`, `.strlen`, `.memcpy`,
    `.malloc`, `.calloc`, `.realloc` and `.free`. There `intro v t dealt first ..` takes the place of
    `intro v t first ..`. If you leave it out, Lean's errors come some lines later and speak of other things. In all
    other rules that existed before, that part stays as it was. In the part `assume` the new name comes wherever
    `Returns` stands behind `∀ t`. (Corrected: this item used to say it of all rules for calls.)
  - A `Reply`, `⟨number, x0, x1, v0, errno⟩`, has two more parts, `dealt` and `left`:
    `⟨number, x0, x1, v0, errno, .none, []⟩`, with `[]` if the description of the called function names no block and no
    array; otherwise `left` has one list for each of them, see `leftBy`.
  - `dealt` is `.none` for every function but one that you describe with `.told`, and `check` takes no statement that
    reads it.
  - `Returns` takes the `dealt` of the call as a new argument in front of the `Own`: `Returns o E v t dealt own h` in
    place of `Returns o E v t own h`. Its type is `Dealt`, so a lemma of your own gets `{dealt : Dealt}`. The proof of a
    `Returns` says at the end that `dealt` is `.none`. For a function that makes no system call: `⟨⟨back, way⟩, rfl⟩` in
    place of `⟨back, way⟩`. For one that may make some: `⟨back, comes, rfl⟩` in place of `⟨back, comes⟩`. Where you take
    a `Returns` of the first kind apart, `ret.1` and `ret.2` become `ret.1.1` and `ret.1.2`.
  - `repliesOf`, `replies_listed` and `replies_other` take the assumptions of the header (`H.assumed`) as a new first
    argument. If `rw [replies_listed ..]` closed your goal before, put `; rfl` behind it.
  - `Blocks` has one more case, `told`. If your proof goes through its cases by name, add it, or close the rest with
    `| _ => ..`.
  - What the claim says about each return of an assumed function has a second part, `Fits`. Where your example proves
    it, add `trivial`: `fun _ _ _ => ⟨⟨..⟩, trivial⟩`. Where a rule for a call gives you both parts and the next rule
    asks for the first alone, take that one: `let b := callStrlen ..; exact ⟨b.1, fun t r ret => (b.2 t r ret).1⟩`.
  - In the theorem `Example.gives_malloc` or `Example.gives_calloc`, name `.c` behind the place, or places, of the size:
    `.reg 0, .c, 0x1100#64` in place of `.reg 0, 0x1100#64`. `Fitting` takes the same `.c` as its last argument. It
    stands for the alignment that C promises for a new block.
  - If you open `Header.news` with `simp`, add `Call.new` and `Call.gone` to the list.
  - `own_exists` has one more premise, `Bounded`, in front of `Distinct`. It asks something only of functions that tell
    which blocks they handed over, and `check` accepts none of them today. If the `given` of your `Own` is
    `fun _ _ _ => False`, the argument is `fun _ _ _ _ _ given _ => False.elim given`. If it is not, and your theorem
    assumes one function, `by intro a mem; cases List.mem_singleton.mp mem; intro bad; cases bad` does it.
  - The examples `text_size`, `copy_text`, `drop_pair`, `soft`, `ask` and `keep` show the new form. `left` can't be used
    in a statement yet: `check --joint` refuses it and says so.
- **The handbook names one more condition for `free`.** No block that is handed over reaches beyond address 2^55. The
  claim always demanded this; the handbook's list of conditions left it out, and `check` doesn't print it yet. If you
  have such a result, look whether your answer says it.
- **One more condition for an assumed function behind a pointer.** The address in the pointer must not lie in the code
  that is proved: neither in the function itself nor in a called function that is proved with it. For a call with such
  an address the result says nothing. The claim always demanded this; the handbook didn't say it, and `check` doesn't
  print it yet. If you have such a result, look whether your answer says it. A pointer to a function that is proved with
  it (`points`) is something else and stays as it was.
- **`check --joint` names the memory in the description of an assumed function.** For each block it prints the place,
  the size, and whether the function only reads it, may change it, or may write it. Before, it said this only for
  arrays, and you had to find the blocks in the printed statement. If you have a result with a described function, look
  whether your answer names all its blocks. This is not printed for functions given with `--library`: their contracts
  stand in the library.
- **An assumed function may fill or change an array.** Its description may now also change an array whose length is
  fixed or comes from a number that stands in a register when that function is called, for example the buffer into which
  `snprintf` writes. What the function writes there is assumed, not proved, so such a result is conditional. We have
  taken whole proofs through `check` for both, filling and changing, but so far only with single bytes and a length from
  a register. Still refused: an array that the function changes and whose length stands in memory, for example a text up
  to its zero byte.
- **`check --joint` knows reviewed descriptions of a clock and a lock.** The library has described `clock_gettime`,
  `pthread_mutex_lock` and `pthread_mutex_unlock` since the version before, but `check` called these descriptions the
  author's own. Now it says that they come from the library's reviewed list, and prints their limits, if your theorem
  uses the library's own constants. Reviewed means here: one reader, not the author, has compared them with the machine
  code of one library, glibc 2.39 of Ubuntu. Most of the work of `clock_gettime` is done by code that Linux itself puts
  into the process; the reader has read that of one Linux version only. Nobody has proved that the code keeps them, so a
  result with them stays conditional. `clock_gettime` counts as reviewed only if the code has exactly one place that
  calls it. The description holds only if your function calls it at most once; `check` says so, but can't see whether
  that place lies in a loop. The description of the unlock doesn't hold for a call in which a waiting thread takes the
  lock before `pthread_mutex_unlock` has come back.
- **`check --joint` prints one more condition for `printf` and its relatives,** such as `snprintf`, `vfprintf` and
  `__snprintf_chk`. It is assumed that no part of the program, and no library, has registered conversions of its own for
  them. If the program file names a function that does this, `check` says so. If you have a result with one of these
  functions, look whether your answer names this condition.
- **`check --joint` accepts `handedFrom`.** With it a statement can hand over blocks whose start or size the function
  works out from numbers in a struct, an array of structs that is itself a block, and the blocks behind a pointer in
  each struct of an array. For each such entry you show one call in which it names a block. If the statement doesn't say
  how large a block is, `check` prints that the function may not read or write it. There is no finished example yet. As
  far as we know, a whole proof has gone through `check` only with `.at_` and `.computed`, not with `.array` or `.each`.
  `handedAt` stays as it is.
- **Proofs by hand: called functions of your own together with assumed ones.** New rules for a function that calls other
  functions of its program and also functions that are assumed, such as `malloc`: `heapRest_own_bl`, `heapRest_own_jump`
  and `heapRest_own_ret` for the call, the last jump and the return; `readOK_filled`, `writeOK_after_system` and
  `writeNormalOK_after_system` for your own memory after a call that may make system calls. No old proof has to change
  for them.
- **`listing` and `paths` could refuse a function by mistake.** That happened if a plain `mov`, a logical operation, or
  an ADD or SUB with a shifted register stands between an ADRP and its use: they could take the shift for a register.
  This concerned only files that Linux may load at any address. Nothing wrong was accepted because of it.
- **Proofs by hand: the step proofs of a long function compile faster, and with somewhat less memory.** This concerns
  the file that `paths` writes for a function with more than 128 instructions. In one measurement each, with 301
  instructions: 74 seconds in place of 137 and 3.5 GB in place of 3.8 for a function that uses the stack; 32 seconds in
  place of 78 and 2.5 GB in place of 3.2 for one that leaves the stack pointer alone. With 1,001 instructions of the
  second kind Lean stopped before at a limit that the file sets for its computing steps; now the file compiles, in 104
  seconds with 3.2 GB. The names and statements of the theorems are the same, so this change alone asks nothing of a
  proof that you have. Other files of such a proof can still run out of memory.
- **New command `plain` (proofs by hand).** For most instructions on a path it writes theorems that say in ordinary
  values what the instruction does to the registers, the stack pointer, the flags and the memory. Lean checks them.
  Chapter 5 of `docs/by-hand/README.md` shows how to use it.
- **`check --joint` names the memory that an assumed function keeps for itself.** One paragraph, OWN MEMORY, says for
  which functions your statement leaves such memory open, and that nothing is said about its contents afterwards.
- **Proofs by hand: reviewed descriptions of `strtod`, `getpriority`, `setpriority` and `epoll_ctl`.** The library has
  them ready for the joint claim, in `CertiFFI/Card/Entry/CallSafety/LibraryDescribed.lean`. If your statement uses one
  unchanged, `check` says that it is from the library's reviewed list. It is still an assumption: the result is
  CONDITIONAL.
- **Descriptions of a clock and a lock.** `LibraryDescribedLock.lean` describes `clock_gettime` (only CLOCK_MONOTONIC,
  and only for a function that asks it at most once in each call), `pthread_mutex_lock` and `pthread_mutex_unlock` (only
  an ordinary lock of glibc). They were read against the machine code of one library, glibc 2.39 of Ubuntu. `check` does
  not call them reviewed. A theorem that uses them is CONDITIONAL. It covers only calls in which no other thread begins
  to wait for the lock or takes it before `pthread_mutex_unlock` has come back, and it does not say that the lock keeps
  other threads out. That the call of the lock comes back is assumed.
- **`check` says when there was no judgment.** If the judging program ends without an answer, if Lean's kernel gives up
  in it, or if the seal stops Lean at a limit of time or memory, the last line is now `VERDICT: not judged`, and the
  message says how it ended. Before, it was `VERDICT: refused`, as for a wrong proof. The exit code is still 1.
- **`check --joint` prints one more condition.** If an assumed function may change the memory of the C library, a call in
  which an area of your statement shares a byte with that memory is not covered. The claim always demanded this; before,
  `check` said it only in some cases. If you have such a result, look whether your answer says it.
- **`check` names the limits of a proof about a table and an index.** For a statement with `[Selection]` (`tab[idx]` in
  `memory`), the version before said only that nobody has checked what the statement leaves out, although `requires`
  leaves out calls, for example with an index that is too large. Now it prints these limits after
  `MAY LEAVE OUT INPUTS`. What `check` accepted as proved was not wrong. If you have such a result, look whether your
  answer names this limit.
- **Proofs by hand: less memory for the listing of a long function.** For a function with more than 256 instructions
  `listing` now writes its theorems for 64 instructions at a time. For 1,037 instructions Lean needs 2.0 GB for this
  file, 4.5 GB without the pieces. If your function has more than 128 instructions, run `listing` and `paths` again
  before `check`, with the same options as before (for `paths` each `--cut`): a file from an older version is refused as
  "not what `listing` writes". If you used `states`, run it again after `paths`, and then delete the line that begins
  with `macro "flat_` and the comment line above it at the end of `Paths.lean`: `check` refuses that line. Other files
  of such a proof can still run out of memory. In tests with 301 and 340 instructions that happened at one step of
  `Example.lean`, which we then wrote differently by hand; and 300 instructions on one path needed more than 8 GB for
  `Memory.lean`.
- **Proofs by hand: the joint claim is open for much more.** Until now `check --joint` took a program with fixed
  addresses, one text and calls of `strlen`. Now one statement can also have arrays and structs, tables and variables of
  the program, your own called functions, a function that calls itself, `errno`, a stack guard, a signed return address,
  and a file that Linux loads at any address. Not every two of these go together: `check --joint` refuses what is not
  open and names it. For some pieces there is no finished example yet; the table in
  [joint-claim.md](docs/by-hand/joint-claim.md) says for which. As before, a proof by hand is never a pass.
- **Proofs by hand: `malloc`, `calloc` and `free`.** A statement can now say which new blocks a function leaves to its
  caller and which blocks of the caller it gives back. What the three functions do is assumed, not proved, so such a
  result is CONDITIONAL. Two of the assumptions matter most. The heap must be in order at the call. And new memory must
  be there at once: Linux brings in most pages of new memory only when they are first touched, and such a call is not
  covered. For new memory that is the usual case.
- **Proofs by hand: called functions that make system calls.** You describe such a function yourself, with everything
  that it and Linux may write. Nobody has proved the description, and `check` can't see that something is missing in it.
  See [system-calls.md](docs/by-hand/system-calls.md). Of the C library, `check --joint --library` now also takes
  `strcmp`, `strchr`, `memcmp`, `memcpy`, `memmove`, `memset` and `__errno_location`, assumed like `strlen`.
- **Proofs by hand: an end that is no return, and calls through a pointer.** A function may end in a call of `exit`,
  for example; that the called function never comes back is not proved. And a call or jump may go through a pointer
  that the caller passes: to a function that the statement names, or to one that nobody knows and that you describe. A
  called function of the program, too, can be described in place of a proof. What you describe is assumed, so the
  result is CONDITIONAL.
- **Proofs by hand: a description may name variables of the program.** If a called function that you describe reads or
  changes a global variable, name it in `vars` of the description. The header must have the same variable, with the same
  name, address, size and fields, and the description may change it only if the header says so, too. `check --joint`
  prints which ones it reads and which it may change. That you named all of them is assumed; `check` can't see it.
- **`check --joint` says two limits more exactly.** For an assumed function the example shows only that some instruction
  stands at its start, not that it is the real code. And if your statement allows both NULL and a new block for the same
  call, `check` says that it doesn't tell when NULL comes.
- **Five new examples with the joint claim:** [given](docs/by-hand/examples/given) and
  [down](docs/by-hand/examples/down), and with a CONDITIONAL result [soft](docs/by-hand/examples/soft),
  [drop_pair](docs/by-hand/examples/drop_pair) and [copy_text](docs/by-hand/examples/copy_text).
- **Proofs by hand: steps for more instructions.** Loads with acquire and stores with release (LDAR, LDARB, LDARH, LDAPR,
  STLR, STLRB, STLRH), DMB, ISB, prefetches (PRFM), LDPSW, signed loads that move the pointer first, and UMSUBL
  ([page](docs/by-hand/single-steps.md)); loads and stores by elements, LD1 to LD4, LD1R to LD4R and ST1 to ST4
  ([page](docs/by-hand/vector-registers.md)). A function is still described for one thread, and `check` prints what your
  answer must say about that and about prefetches.
- **Proofs by hand: finished examples for more kinds of functions.** An array on the function's own stack at a computed
  place ([page](docs/by-hand/local-arrays.md), example [digits](docs/by-hand/examples/digits)); a loop that writes
  through a vector register in each round ([fill4](docs/by-hand/examples/fill4)); a `switch` that jumps through a table
  in the program file ([combine](docs/by-hand/examples/combine), with the joint claim); and a store with release
  ([publish](docs/by-hand/examples/publish)).
- **`memory` knows more forms (proofs by hand):** an array that ends at zero, an array inside a struct, loads and stores
  of a part of a field or of several fields at once, and a call that never happens (`--never`). See
  [memory.md](docs/by-hand/memory.md).
- **Two examples of a call through a pointer with doubles (proofs by hand):** [keep](docs/by-hand/examples/keep), a call
  while a double waits in a register, and [ask](docs/by-hand/examples/ask), a jump at the end. The function behind the
  pointer is described by you and assumed, so both results are CONDITIONAL.
- **If you have a proof with `CertifiedJoint` made with commit `a09882ec`, the first version that has this claim,**
  compile it again. It may have to change in a few places, as the two Lean files of the example `text_size` did. Three
  places are usual: the `intro` of your proof gets one more name before the premises (`handed`); at the end of the run,
  the registers and the memory come before the first `rfl`; and the example call has three more parts, the last of them
  `by unfold Header.Distinct; decide`. The form may still grow.
- **`check` now says which pointers must not be NULL (proofs by hand).** One line that begins with `NULL:` names them,
  also pointers that are read out of memory. The conditions themselves have not changed; they were harder to see.
- **Try a model before you prove it (proofs by hand).** The new command `try_model` gives the compiled function and your
  model the same calls and prints a call on which they differ. Many calls without a difference prove nothing. It runs the
  program's own instructions: use it only with files you trust. See
  [Try it first](docs/by-hand/README.md#try-it-first).
- **Global variables (proofs by hand).** `memory` can now describe variables that a function reads or changes, in programs
  with fixed addresses. See [Variables of the program](docs/by-hand/memory.md#variables-of-the-program).
- **`memory` knows more forms (proofs by hand):** a length given by an end pointer (`endAt`), arguments that the caller
  leaves on the stack, a pointer picked from a table by an index, and functions that copy or clear structs through vector
  registers.
- **Lists and search trees (proofs by hand).** The library has general facts about nodes that are joined by pointers. For
  whole functions on trees there is no claim yet. See [lists.md](docs/by-hand/lists.md).
- **More vector instructions have a proved step (proofs by hand),** among them most of those on whole numbers, and the
  comparison of two doubles. Other calculations with floating-point numbers have none. The list is in
  [vector-registers.md](docs/by-hand/vector-registers.md), the example is [bigger](docs/by-hand/examples/bigger).
- **Names and addresses (proofs by hand).** You can choose which of two functions with one name you mean, also in a file
  that Linux loads at any address, and give a function without a name by its first and last address. More kinds of loads,
  and stores of 4 or 8 bytes, may use an address that is no multiple of their size.
- **A few more instructions (proofs by hand).** `paths` now writes the steps of `clz`, of `ldp` with an ordinary pointer
  that it moves after the load, and of 32-bit pairs that move their pointer. `stp` that moves an ordinary pointer first
  is still refused.
- **Repaired: some small programs were refused as a whole.** If all variables of a program start as 0, the linker may
  write a load segment without bytes in the file and give it an offset behind the end of the file. Then `listing`, `paths`
  and the tool refused every function of the program with "invalid load segment". Now the offset counts only if the
  segment has bytes in the file.
- **Proofs by hand: one claim for functions that need several things at once, and calls of `strlen`.** Until now each
  claim text covered only some things, and for a function that needed two of them together there was often none. The
  new claim `CertifiedJoint` has a place for all of them. At first it was open only for a small part (for more see the
  entries above): a program with fixed addresses, at most one text that is only read, ends with a zero byte and may be
  NULL, a number as the result, and calls of `strlen`. `check --joint` refused everything else and named it. Nobody
  has proved `strlen`: what it does is assumed, so the result is CONDITIONAL and never a pass. The form may still
  grow: what you prove with it today may have to be changed and compiled again later. See
  [joint-claim.md](docs/by-hand/joint-claim.md), with the example `text_size`.
- **Repaired: with `--library` and `--assumed`, `check` did not always look at the page that holds the called code
  (proofs by hand).** In a static program a call of `memcpy`, for example, often goes to a small stub. If another load
  segment touches the page with this stub, Linux can replace the page when it loads the program. Then other code stands
  there than the file shows. For the code of your own function `check` has always refused such a file, but not for the
  stub. In our trial with `--library` it accepted such a program, with `VERDICT: conditional`, and the program crashed
  at this call. We had made that file on purpose; we have not seen a linker make one. Now `check` refuses such a file
  for the stub, for a function given with `--library` whose code stands in the file, and for a function given with
  `--assumed` that has only a description. Answers with `--library` or `--assumed` were always conditional. If you have
  one for a program that somebody else built, run `check` again.
- **Repaired: `check` did not always show every value in a condition (proofs by hand).** Nothing false was proved. But
  Lean's printer leaves out some values, so a condition could contain a fixed value that the printed line did not show,
  and the statement could look more general than it is. Now `check` prints these values, the type of a number where it
  matters, and the type of a variable behind "there is" (`∃`). If you rely on an older answer, above all for a proof
  that somebody else wrote, run `check` again and read the conditions.
- **Repaired: a proof file could put a false line into the answer of `check` (proofs by hand).** If a name in the file
  held the end of a line, the printed statement could contain a line that begins with `CHECKED, `. The exit code and the
  last line, `VERDICT: ...`, come from `check` itself and were right. Now `check` puts the mark `> ` in front of such a
  line. If you check proofs of others, look at the exit code and at the last line, as chapter 11 says.
- **Proofs by hand: `check` now seals Lean off while it reads the files of a proof.** Lean runs code in a file while it
  compiles it. Now such code has no network, can't start another process, can read only a copy of the proof, Lean, the
  library and a few files of the system, and can write only into a new empty folder. This needs Linux 6.2 or later.
  Where it does not work, `check` stops, unless you add `--not-sealed`; on the Mac that is always so for now. The
  program that judges the proof no longer loads compiled files of the author. It reads their content as a text and sends
  every declaration through a new kernel, as before. The seal protects your computer only while `check` runs, not when
  you open a file in an editor. See [chapter 11](docs/by-hand/README.md#11-the-last-step-and-what-to-tell-the-person).
- **Four smaller changes come with the seal (proofs by hand).** `check` leaves no compiled files in your folder any
  more. `--lean COMMAND` only says which Lean and which library: options, limits and variables in it have no effect on
  the run any more, and programs such as `taskset` or `nice` belong in front of `python3`. Two `Memory.lean` files may
  hold the same helper theorem. What a file adds to Lean and nothing uses, such as a notation, is no longer reported,
  for it changes no statement and no proof.
- **Proofs by hand: checking needs less memory, and a `Memory.lean` from an older version must be written again.**
  Nearly all examples, and the files that `memory` writes, now begin with `module`; `text_size` can't yet. Lean then
  needs less memory: 1.7 GB in place of 4.6 GB for a file that we measured. The last step of `check` needs less, too:
  6.4 to 8.1 GB for the examples of the handbook, before 8.1 to 9.8 GB; and 7.2 GB for a function of 340 instructions,
  before 9.0 GB with the same files. What is proved, and what the claims say, does not change. `check` refuses a
  `Memory.lean` from an older version: run `memory` again with the same options as before, also `--elf`, but without
  `--example`. Your `Proof.lean` and `Example.lean` can stay as they are. If you write `Example.lean` again, too,
  `Proof.lean` must begin as [sum_ab/Proof.lean](docs/by-hand/examples/sum_ab/Proof.lean) does: with `module`, `public
  import` and `@[expose] public noncomputable section`. The same holds for further files that it imports.
- **`check` now says which areas of memory must lie apart (proofs by hand).** If a function writes to one of several
  areas, the statement says nothing about a call in which that area overlaps another one, for example if two pointers
  are the same. That was so before, too, but `check` did not say it. Put it into your letter. Two claims, `Writes` and
  `Updates`, say this in words of their own and get no such line.
- **Repaired: a proof could not use by name the facts that `states` writes (proofs by hand).** A proof file that begins
  with `module` could not use its tactic either. Now Lean accepts both. `states` now also writes the facts after an
  instruction that saves two registers and moves the stack pointer (`stp` with write-back); before, it left this state
  out and said so. The facts stand in `Paths.lean`: to get the new ones, run `states` again. `check` still refuses the
  line that defines the tactic: [chapter 12 of the handbook](docs/by-hand/README.md) says what to do before `check`.
- **New: ten shared words for contracts (proofs by hand).** If several authors write contracts for the functions of one
  program, the contracts fit together more easily when words like "text" or "heap" mean the same in all of them.
  `docs/by-hand/Words.lean` has ten such definitions and lemmas for calls. Nobody has to use them, and no check asks for
  them.
- **New: a list of all functions and calls of a program (proofs by hand).** If several people or agents prove one program
  together, they first need to know which functions it has and which one calls which. `docs/by-hand/program-map.py` reads
  that from the program file. It proves nothing, and it doesn't say which function a pointer calls. See
  [program-map.md](docs/by-hand/program-map.md).
- **Proofs by hand: programs that use shared libraries.** `listing`, `paths`, `memory` and `check` now take such a
  program, too, if it has fixed addresses (`gcc -no-pie`; `readelf -h` shows the type EXEC). Its functions are proved as
  in a static program. A call of a function in another library is still not covered, nor is the stack guard of such a
  program. New is what you have to trust: the loader of Linux leaves this program at its addresses, and before the start
  it writes only to the places that the file itself names. The commands read these places, and refuse if one of them is
  code or if they don't know an entry. `certify` still takes only static programs. See
  [any-address.md](docs/by-hand/any-address.md#a-program-with-fixed-addresses-that-uses-shared-libraries).
- **`check` now says in every answer what other code in the same process could do (proofs by hand).** If other code
  makes the pages of the function writable and changes them, the result says nothing. That was so before, too, but
  `check` did not say it. Put it into your letter.
- **Repaired: `check` left out a limit for programs that are built for BTI and have fixed addresses (proofs by hand).**
  For such a program, too, the result covers only a direct call (`bl`), not a call through a function pointer. The
  handbook said so, but `check` printed it only for files that Linux loads at any address. If you have such a result,
  add this to your letter.
- **Repaired: `check --library` could take a stub for the wrong function (proofs by hand).** In a static program a call
  of `memcpy`, for example, often goes to a small stub, and the program picks the code when it starts (IFUNC). If the
  symbol table gave this stub a second name, `check` accepted that name, too, and then the assumption was about the
  wrong function. This needs a symbol table that somebody has changed on purpose. Now `check` takes only the name that
  belongs to the IFUNC. For every assumed function the answer now also says that the name comes from the symbol table of
  the file, and that nobody has compared it with the code. Answers with `--library` were always conditional (`VERDICT:
  conditional`). If you have one for a program that somebody else built, run `check` again, and rely on it only if you
  trust whoever built the program.
- **Repaired: `memory` wrote a file that Lean refuses, for calls in a file that Linux loads at any address (proofs by
  hand).** This happened with `anywhere` and `calls` in the description if the function does not sign its return
  address: the theorem about the call used the address of a file with a fixed load address. Nothing false was accepted,
  but you could not go on with `memory`. If you have such a `Memory.lean`, run `memory` again. A jump into another
  function at the end is still refused for these files.
- **Repaired: one rule of `check` was too loose (proofs by hand).** `check` refuses words that let a file run code
  while Lean compiles it. But a `Paths.lean` that somebody had changed could still run code of its own on your
  computer, in every public version of `check` since 26 December, when the command came. The versions of 26 December and
  of the morning of 27 December (UTC) did not search this file at all. In our trials an added axiom and a `sorry` were
  still refused. But code that runs on your computer can change what you can change there, also Lean and `check`. Now
  `check` refuses such a file. A `Paths.lean` that `paths` has written and nobody has changed is accepted as before. If
  you check proofs by others, update. If you have already used `check` on files from somebody you don't trust, don't
  rely on that result. That run could have changed Lean and `check` on your computer. So install both anew, best on
  another computer, and check the files again there, with a version of `check` that seals Lean off (see the entry
  above).
- **Proofs by hand: `check` takes a proof in several files.** Besides `Paths.lean`, `Memory.lean`, `Proof.lean` and
  `Example.lean` it now accepts further files in the folder of the function, if `Proof.lean` or `Example.lean` imports
  them. Each is checked like `Proof.lean`, and the answer names them. What must be proved has not changed. The last
  step still reads the whole proof in one run: for a function of 340 instructions it needed 10.1 GB of memory. See
  [chapter 11](docs/by-hand/README.md#11-the-last-step-and-what-to-tell-the-person).
- **Proofs by hand: adding whole numbers in a vector register.** `check` now also accepts proofs with `WorksVector`
  about functions that use the vector instruction ADD. Compilers use it, for example, when a function adds to several
  fields of a struct. `paths` writes its step. See [vector-registers.md](docs/by-hand/vector-registers.md) and the example
  [next4](docs/by-hand/examples/next4). Such a proof is not a pass.
- **Repaired: `check` accepted statements about code that it had not compared (proofs by hand).** This concerns a
  function that calls another one, or ends with a jump into it, if you ran `check` without `--callee`. The statement
  could then name any code for the called function, and the answer was still `VERDICT: checked`. No theorem was false,
  but it could be about another program than yours. Only the line "Its code was not compared" pointed to it. Now
  `check` refuses a statement that names such code: give the function with `--callee`. If you have a proof by hand
  about a function with a call, run `check` again. `--callee` takes only the eight claims of the library, so a
  statement in a form of your own that names the code of a called function can't be checked any more.
- **Repaired: `check` stopped with "no default toolchain configured" (proofs by hand).** This happened when the folder with
  your proof lay outside the CertiFFI checkout and `elan` was installed as [BUILDING.md](docs/BUILDING.md) says. Every
  file had compiled, and the last line was still `VERDICT: refused`. Now `check` uses the Lean version of the checkout
  for its last step, too, wherever your folder is.
- **Proofs by hand: calls in functions that sign their return address, and in files that Linux loads at any address.**
  `check --callee` now takes `Memory.WorksSigned`, too, for the function and for those that it calls. And `paths` and
  `check` take `--callee` for a file of type DYN: all functions of the file move by the same distance, and the
  statement holds for every load address. Calls into another library are still refused.
  `memory` writes such proofs, too: put `signed` or `anywhere` behind `returns` in the description. The function may
  save registers on its own stack, call other functions and hand them a struct or an array from there. Not together
  with a table of the file, an assumed function, or a called function that calls others itself; the handbook names a
  few more cases.
- **Proofs by hand: `Paths.lean` is checked faster for functions with several branches.** `paths` now has Lean check the
  targets of all `b.cond` and `cbz` together, not one by one. In a trial on our GB10, `Paths.lean` of three
  functions with 6 to 12 such branches took 102 to 206 seconds before and 25 to 65 after. No statement about a path has
  changed. The handbook now teaches how to avoid a time-out that we often met in proofs by hand (`change` on a late state).
- **Proofs by hand: `Paths.lean` is checked faster for long functions.** Each step of a path now clears what no later step
  needs. Before, a step late in a long path took several times as long as the first one. In a trial on our GB10, the file of
  a function with 91 instructions took 62 seconds of processor time before and 45 after, and that of a loop with 90
  instructions 133 and 63. No statement about a path has changed.
- **Proofs by hand: a few more instructions.** `paths` now takes `stur` of `xzr` or `wzr`, and `strb wzr` with an index
  register. `memory` takes `strb wzr` into an array, and `stur xzr` on the function's own stack. Functions that add or
  subtract the upper half of a product (`umulh`) work with `memory` now; before, Lean refused the `Memory.lean` that it
  wrote for them. `memory` now writes this half as `high64 x y`. An older `Memory.lean` that compiles stays valid.
- **Proofs by hand: Lean checks `Memory.lean` faster if a function reads arrays often.** If a proof in this file
  mentions loaded elements at least 100 times, each of them now gets a name. For one loop over two arrays, Lean
  stopped at its time limit before; now the file takes 22 seconds on our GB10. No statement about a function has
  changed.
- **Proofs by hand: `str` that moves its address register first.** `paths` now writes the step of a store such as `str
  x1, [x0, #8]!`, with every address register, and `memory` describes it. Compilers write this store in loops that
  fill an array from its end; until now `memory` refused them. `paths` and `memory` also take `str` with the stack
  pointer as address if the instruction moves the stack pointer afterwards. Both stores may store the zero register.
  If an instruction stores the same register that it moves, `paths` still refuses it.
- **Proofs by hand: `memory` takes functions that get and return only numbers.** Until now it stopped with "no struct
  and no array", and so it could not go on with a function that calls such a function, either. A load or store in such
  a function is still refused, because its description names no memory. An assumed function (`--assumed`) that gets
  only numbers is not supported yet.
- **Corrected: a count in the handbook (proofs by hand).** It said that `paths` can write all steps, except those of
  the calls, for at most 4,110 of the 5,883 functions that we counted. That was no upper limit: the count left out all
  vector instructions, also those that `paths` could already write. The number is 4,446 now. It also contains what
  `paths` has learned since, for example some stores of the zero register.
- **Proofs by hand: `check` says in plain words when a statement can leave out inputs.** If the statement has a condition of its own on
  the call, or limits for the values of arguments or fields, `check` now repeats them directly below its result, after
  `MAY LEAVE OUT INPUTS`. Before, they stood only in the Lean text of the statement. What `check` accepts has not changed.
- **The processor model is now v11.** It changes ten answers to choices that Arm leaves to the maker of a core. They
  now agree with what we measured on a GB10. They are about `IC IVAU` on memory that a program may execute but not
  read, traps for floating-point errors, and `DC CVAU` on an address without memory. In addition, each read of the
  register FPCR gives two of its fields either as written or as 0, because the two core types of the GB10 differ
  there. IsaWitness lists the changes under
  [Model v11](https://github.com/CrocSwap/IsaWitness/blob/main/docs/TRUST-BASE.md#model-v11). These were the four places
  where [TRUST.md](docs/TRUST.md) said that model and GB10 differ. One smaller difference is left, and it stands there
  now. The model under all our claims changes with this. The code of our three results has none of these instructions.
  The recorded run of the signing program was replayed with model v11, with the same result as before, and the
  evidence of all four claims about this program now names the new replay. The replay doesn't test the changes. If you
  have a proof of your own by hand, run `check` again with this version.
- **The Linux rules are closer to Linux** (OSWitness). This matters only if you have a proof of your own about a
  program that makes these calls:
  - The 16 calls that read or set user and group ids have rules of their own now. Before, they all had the same loose
    rule.
  - `read`, `write`, `writev`, `fstat`, `getdents64`, `close` and `madvise` may fail with every error number from 1 to
    4095. A proof that goes through the numbers one by one has to change.
  - After an error from `write` or `writev`, a first part of the bytes can be in the output (for `writev` the rule
    doesn't say which). Before, the rule said that there are none, and on Linux that is not always so. After `EINTR`
    and `EAGAIN` the output is as before. A proof about a program that writes again after another error may have to
    change.
  - A run can now end with "replaced": the program has started another one in its place with `execve`. Nothing is said
    about the new program.
  - `mremap` can succeed although there are gaps in the old memory, and with `MREMAP_DONTUNMAP` the old pages of a
    file no longer count as zero.

  What the rules still don't cover stands in KNOWN-GAPS.md of OSWitness.
- **Repaired: `check` could show a wrong description of the memory.** This concerns proofs by hand made with the
  command `memory`, since that command came on 27 December. With certain lines in the author's files, the description
  that `check` printed was not the one that Lean had checked. No theorem was false: Lean had proved the right
  statement, but a reader could take it for another one. Now `check` refuses such lines in the helper files, and it
  also shows the definitions that Lean has checked. If you got such a proof from somebody else, run `check` again.

  Still true for every proof by hand: the author can give names, signs and numbers a meaning of their own. `check`
  prints these definitions under WHAT IT USES FROM THE FILES. It now looks for signs and numbers of this kind, and a line
  that begins with ATTENTION names what it finds. It may miss some, and there is no such line for names. So still read
  all of the definitions.
- **Repaired: `memory` wrote files that Lean refused (proofs by hand).** We tried about 150 short descriptions with
  structs and called functions, and about 180 with arrays. Where Lean refused the file although the description was fine,
  `memory` now writes a proof that compiles. Where `memory` can't write a proof, it says so before it writes anything:
  more than 8 structs, a struct of more than 65,536 bytes, one register for an address and a number, `calls` together
  with `assumes`. The repair changes no statement, and nothing false was accepted.
- **Repaired: `check` did not name every way out of a function (proofs by hand).** If the last instruction of a
  function can run on into the code behind it, `check` said nothing about that. Now it names this code. That also
  happens after a call that never comes back, such as `abort`, because `check` can't know that. With `--callee` or
  `--never`, it now always refuses a branch with a condition that leaves the function. No theorem was false: the
  statement leaves such runs out or says nothing about them. But the answer did not tell you so. If your function
  doesn't end with a return or a plain jump, run `check` again.
- **Proofs by hand: `check` is stricter about files made with `memory`.** It now compiles the description of the memory
  a second time, by itself, and refuses the proof if yours says something else. Put nothing else into the files that
  `paths`, `states` and `memory` write, except theorems. All examples of the handbook pass as before. If `check` refuses
  such a file, write it again with its command, and put your own definitions into `Proof.lean`, or for an assumed
  function into its `Model.lean`.
- **Proofs by hand: a function that calls one that nobody has proved.** Until now `check` read the code of such a
  function and refused most of them. Now you can describe such a function with `memory` and name it in the description
  of the caller: `assumes parse`. `check` takes `--assumed parse`, and the result is CONDITIONAL. Nobody has shown
  that `parse` does what you wrote. If it does something else, the result says nothing about your program. This is
  never a pass.
- **Proofs by hand: `memory` now also writes proofs for functions that save registers on their own stack and call
  other functions of your program.** Name the stack bytes and the called functions in one line: `stack 32 calls
  zero_count`. A called function may get structs and whole arrays. Each called function needs a description and a
  proof of its own, and may call others itself.
  A function may also keep values of 8 to 64 bits on its own stack, for example over a call, and hand a struct or an
  array of fixed length on its own stack to a called function. Vector registers are still refused.
- **Proofs by hand: `memory` can describe more functions.** The length of an array may be an `int` or another number of
  32 bits; if an `int` is negative, the array has no elements. An array may stand behind a struct that may be NULL; without
  the struct it has no elements. And a struct or an array that the function only writes can be described as `outStruct`
  or `outArray`. Then the caller need not fill it first.
- **Proofs by hand: a function may read back what it wrote into an `outStruct` or `outArray`.** Only whole fields and
  elements, and not yet from an array that a loop fills.
- **Proofs by hand: `memory` can describe more loops over arrays.** The code may read or write the element in front of
  an index, such as `a[n-1]`, or read an array from its end to its start. It may also store with an index register,
  load elements with a sign, or count a loop in bytes instead of elements. In your proof you still see only the
  numbers of the elements. `requires` may now name an argument that is a number, for example `requires 0 ≤ n.toInt`.
  Still refused: elements in front of an address and counters in bytes, if the array is an `outArray` or a table of
  the program file.
- **Proofs by hand: a function may end with a jump into another one.** Compilers often turn `return f(x);` into a plain
  jump. Until now the commands refused that. `paths` and `check` now accept it with `--callee f`, if `f` has a proof,
  too, and `memory` writes the step for it. Neither of the two functions may use vector registers. A jump with a
  condition into another function is still refused, and so is such a jump together with `--assumed` or `--library`,
  except into a function given with `--never`.
- **Proofs by hand: tables and texts of the program file.** `check` now compares such data with the program file, if
  you name it: `--constant NAME`. The bytes then stand in the statement, in the new claim `CertifiedWith`. `check`
  refuses a wrong byte, and memory that the program can write. The theorem holds only if these bytes still stand there
  when the function is called; nobody checks that. The function may call others that have a proof, and these
  may read tables, too. In a program or library that Linux loads at any address it may not call others. Not for
  functions that sign their return address. See
  [program-data.md](docs/by-hand/program-data.md). For a function that `memory` can describe, one word in the
  description is enough, for example `constants price : U16 length 4`: `memory` then writes the statement, the rules
  for the loads and the example.
- **Proofs by hand: functions whose name Lean can't use, and functions that share a name.** gcc makes copies and pieces
  of functions, with names like `quorem.isra.0`, and two C files may each have a function `common`. The commands refused
  both. Now you choose a name of your own and say which function you mean, for example
  `--function 'quorem_isra from "quorem.isra.0"'`, also for `--callee` and `--assumed`. See chapter 1 of the handbook.
  Not yet for files that Linux loads at any address, and `memory` can't use such a name for a called function yet.
- If a function only reads a struct and the pointer to it may be NULL, the tool runs one example with the struct and
  one with NULL (with several such pointers, one for each combination). It now checks more strictly that each
  example is of the kind that it stands for. The tool writes these examples itself.
- **Proofs by hand, programs that Linux loads at any address: `check` refuses three odd kinds of statements.** A field that
  reaches beyond its block, a length in memory of an odd size, and a pointer or a length read from memory that you have
  not declared. With them the example for one load address says little about the others. If `check` refuses a statement
  that it took before, declare a block for the memory that holds the pointer or the length. We have met no real function
  that needs one of the three. See [any-address.md](docs/by-hand/any-address.md).
- **Proofs by hand: clearer messages of `check`.** The warning that nobody has compared the statement with the request
  now also stands directly above the last line. Two messages now say what you can do: if the step file comes from an
  older version, and if the check refuses a name in your proof. What it accepts has not changed.
- **Proofs by hand:** `check` now also names functions further down that can't come back in a recorded run, in lines
  that begin with `ATTENTION`. It does so if a statement assumes a recorded run of a called function. The result and
  the exit code are the same as before.
- **Repaired: functions that write one struct were refused.** Since the first names moved on 27 December (see below),
  the tool refused every function that writes one struct, also a right one, and its message pointed at your model.
  Nothing false was accepted, and now such functions get their provisional result again: if the tool refused one of
  yours, run it again.
- **The README is short now.** The full text about our three results stands in
  [What is proved](docs/WHAT-IS-PROVED.md), and the list of assumptions, faults and gaps in
  [What you still have to trust](docs/TRUST.md). No claim has changed, and the limits are the same as before.
- **Proofs by hand: `check` ends with code 4 if a result is CONDITIONAL.** Until now it ended with 0, as for a result
  without an assumption, so a script saw no difference. The last line of the output is new, too: `VERDICT: checked`,
  `VERDICT: conditional` or `VERDICT: refused`. If you have a script that goes on only after code 0, it now stops at a
  conditional result.
- **Proofs by hand: every run, for functions that sign their return address.** A proof with `FrameSigned` or
  `WorksSigned` says that there is a run with the right result. `docs/by-hand/Every.lean` has the theorem that every run
  without interruption ends with this result, also for each load address. Nothing about the instructions is proved
  again. For calls that Linux interrupts there is no such theorem for these functions.
- **Proofs by hand: programs and libraries that Linux loads at any address.** Most installed programs are of this kind.
  Until now `listing`, `paths` and `check` refused them. Now they read them, for functions that use nothing but their
  arguments, the memory that these point to, their own stack, and constant tables or texts of the file. The theorem
  holds for every load address. Without such a table few functions are of this kind: in `bash` 68 of the 1,671 that
  the file names. Three claim texts are new: `Anywhere` says
  it for every load address, and `FrameSigned` and `WorksSigned` are for functions that sign their return address, as
  most functions of Ubuntu packages do. If a file is built for BTI, only direct calls are covered. One thing is trusted
  in addition: what Linux and the loader do with the file. `check` says it in its answer. `certify` still refuses these
  programs, so there is no pass. A new page of the handbook shows the way, with the examples `unset` and `hexdigit`.
- **Proofs by hand: 32-bit values.** `docs/by-hand/Values.lean` now also has lemmas and examples for 32-bit registers
  (`add`, `sub`, `and`, `movz`, `movn`, `cmp` and the conditions after it, `ccmp`, `csel` and its relatives) and for
  halfword loads. Before, it covered only 64-bit registers. The library itself is unchanged.
- **Proofs by hand: `listing` and `paths` warn if two loads or stores through one pointer ask for alignments that can't
  both hold.** Nothing is refused, and the files that they write are the same.
- **Proofs by hand: functions that use vector registers.** Compilers often copy a struct through vector registers.
  Before, the commands for proofs by hand could not handle such a function. The new claim `WorksVector` allows it, for
  functions that use these registers only to load and store data. It demands more of the caller and promises less: the
  program must be allowed to run vector instructions, and after the call only d8 to d15 are sure to be as before. The
  other vector registers may still hold copies of your data, also of secret data. The claim says nothing about a result
  of type `double`, `float` or vector. So `check` asks for the type of the result with `--result`, and there is no
  answer for these types. It can't compare your answer with the C declaration. Interrupted calls are not covered yet. A
  new page of the handbook shows the way, with the example `copy4`. Such a proof is not a pass, and the tool itself
  still gives no pass for these functions.
- **Proofs by hand: clearing a struct through a vector register.** `check` now also accepts proofs with `WorksVector` about
  functions that use the instruction MOVI, which fills a vector register with a constant. Compilers use it to clear a
  struct. Before, `listing` had no name for this instruction, and the check stopped. The handbook has a finished example,
  `clear8`. Such a proof is not a pass.
- **Proofs by hand: every run, also with vector registers.** From a finished proof of `WorksVector` it now follows in one
  line that every run without interruption ends with this result, as it already did for `Works`. Before, the theorem
  said only that there is such a run. `check` does not show this second theorem. Interrupted calls are still not
  covered for these functions.
- **Proofs by hand: an example of a function that calls one with vector registers.** The handbook goes through it step
  by step, with the finished example `copy4_ok`: it calls `copy4` and returns 0. It is also the first example with
  `--callee`. A new lemma, `passFill`, hands on a struct that the called function only fills. If a statement uses a name
  of your own for the code of a called function, `check` still refuses it, but now says what to write instead.
- **Proofs by hand: a caller and the functions that it calls can each have a memory description.** Until now `check`
  refused two functions with a `Memory.lean` in one check, also if both proofs were right: Lean had written the same
  helper theorem into both files. The library now holds these theorems itself. No rule of the check has changed. If
  another helper theorem ever stands in two files, `check` still refuses them, and the message now says that this is a
  limit and what to do.
- **Proofs by hand: a field with a name like `end`.** If a field that stores a position had a name that is a word of
  Lean, such as `end`, `memory` wrote a file that Lean refused. Now Lean accepts it.
- **Proofs by hand: Lean could give up on a file that `paths` writes.** This could happen if the function loads
  or stores two registers with one instruction (`ldp`, `stp`) outside the stack. The file now has a shorter proof
  at this place. For one function, Lean gave up after 206 seconds; now it accepts the file in 49. What is proved
  has not changed.
- **Proofs by hand: check your old results again.** Until now the check command could say `CHECKED, NOT A PASS` for a
  theorem that says nothing. If the conditions of a theorem contradict each other, no call meets them. Lean still
  accepts the theorem, even with a wrong result. The check asked for an example, but did not notice if this example
  showed nothing. Now it asks for one more theorem, `Example.can_hold`: at least one start state meets all conditions.
  The check also used to say nothing if your own statement assumed something about a called function. Now it looks for
  such assumptions. If it finds one, the result is CONDITIONAL, and the command says for which conditions this is not
  shown. So run the check again on every proof by hand that you rely on. If the theorem is missing, the command prints
  what to add. If you can't prove it, look for conditions that exclude each other. A PASS of the tool works differently:
  there the tool, not the author, writes the claim and the examples.
- **Some names moved.** About 4,000 names of facts and definitions that speak only about the Arm processor now come
  from IsaWitness; [docs/moved-names.tsv](docs/moved-names.tsv) lists them. If you have used this list before, look
  again: about half of its names are new. Nineteen of the definitions stand under our signed statements; only their
  names change, not their content. If a proof by hand of yours names one of them, write the new name:
  `CertiFFI.Card.Rules.Release.Export.KitMem.Untagged`, for example, is now
  `IsaWitness.Release.Export.KitMem.Untagged`. More than 600 files moved, too. If your proof imports one that is gone,
  import the file from IsaWitness; most are in `IsaWitness/Release/Export`, some with `Facts` at the end of the name.
  What a pass means does not change.
  If you have a proof by hand from an older version, the files that `paths`, `states` and `memory` wrote for it may not
  fit any more: `check` then says `NOT CHECKED`. Run these commands again with the same options (after `states`, see
  chapter 12 of the handbook). Your own `Proof.lean` may need the new `open` lines at its top; the examples in
  docs/by-hand/examples have them.
- **Some more names moved, to OSWitness.** 95 names of facts and definitions about Linux and about the start of a
  program now come from OSWitness. They stand in the same list, [docs/moved-names.tsv](docs/moved-names.tsv). If a proof
  by hand of yours names one of them, write the new name, and import the file from OSWitness: `CertiFFI.Deploy.Seccomp`,
  for example, is now `OSWitness.Linux.Seccomp`. Their content does not change.
- **More functions now pass within the same limits.** In our measurements we allowed 15 minutes for each run of Lean,
  of which a function needs several, and 15 GB of memory. Nine functions now pass that did not before, with the same
  models. Four are from OpenSSL and libsecp256k1; three of these had run out of time, for example
  `ossl_quic_vlint_decode_unchecked`, which now takes 4 minutes. One is a calculation with dates, which had run out of
  memory. With more time or memory the old version might have proved these three and the calculation with dates. The
  other four are examples of our own with signed divisions. Sixteen functions that passed before still pass, in 52
  minutes together instead of 60. Most were measured once, on a rented Arm server with many other runs beside it.
- **A run of the tool that passes is shorter.** The tool's own checker is compiled once in each run, where Lean read its
  text three times before.
- **Large constants no longer stop a right model.** `(a + 65535) / 65536`, or a limit such as 1000000 in the model,
  could leave a goal open or end in "maximum recursion depth has been reached". More models with `BitVec.ult` or
  `BitVec.ule` close now, too, and a model may have the same name as an argument of the certify line.
- **Two messages say more.** If the comparison with the model does not finish, the tool now says that this decides
  nothing. If an open goal is just `False`, it says what that can mean and what to do.
- **What stays slow or open:** in these measurements a pass still took 2 to 5 minutes, also for short functions, and a
  wrong model can take as long. A model that rounds with `/ 4096 * 4096`, where the code masks the low bits, still
  stays open in pass 1.
- Only the way in which Lean looks for the proof has changed. The statements of the certificates and the checks at the
  end are the same, so a pass means what it meant before.
- **After a failed proof the tool says more.** If pass 1 leaves a goal, the message begins with NOT PASSED. The tool then
  tries sample inputs and shows one on which the program and the model differ, if it finds one. After pass 2 it shows
  Lean's first error. A small file, `Goals-alone.lean`, has the open goals alone, so that a proof can be tried in
  seconds. What counts as a pass has not changed.
- **Proofs by hand: a command for structs, arrays and pointers.** The new command `memory` writes the statement from a
  short description of the memory and proves the loads and stores. For each struct that the function writes, it also
  proves that the value of the model can be read back from what is written, so no field is lost. If a field holds a
  position in an array, this needs a model that keeps the position within the array. For arrays it proves nothing of
  this kind. `docs/by-hand/memory.md` shows it with an example. The result is a Lean theorem, not a pass.
- **Proofs by hand: functions that call memcpy, memset or memcmp.** With `--library` the check accepts a statement that
  assumes what these functions do, in programs linked with `-static`. The first line then says CONDITIONAL and names the
  function. It is not a pass.
- **Proofs by hand: a called function can be assumed.** With `--assumed` the check accepts a statement that assumes what
  a called function does. The first line then says CONDITIONAL and names the function. It is not a pass. The check reads
  the code of the assumed function, too, and refuses an assumption if this code can break it or can't be followed, for
  example because it jumps to an address in a register.
- **Proofs by hand: every run, interrupted calls, and tables.** Two new pages of the handbook show how to get from
  "there is a run" to every run without interruption, what can be said about calls that Linux interrupts, and how to
  prove a function that reads a constant table in the program file.
- **A search can now return a 32-bit choice between two 32-bit arguments,** for example the smaller one, or one of them
  or else the other plus 1. Before, the tool refused such functions. Arguments of 8 or 16 bits are still refused there,
  unless the code first fills the upper bits with zeros or with the sign, in a form that the tool knows.
- **A search can now test several comparisons at once,** for example `x == 0 || x != y`, if the compiler makes one
  branch of them, with CCMP or CCMN. Before, the tool refused such functions. The guide names what is still refused,
  and shows a right model that stays open in pass 1 and one with the same meaning that closes.
- **Twenty messages about refused loops now say what the tool could not show.** Before, some of them named a fault that
  the function did not have, and the advice in one would have dropped a claim that was right. They are about searches,
  sums and loops that write an array. If we know a change to the code that often helps, the message names it, for
  example `size_t` for a 32-bit count, or a loop that goes forward. These changes are to the words only: no function is
  accepted or refused because of them.
- **Proofs by hand can do more.** The handbook `docs/by-hand/README.md` shows how to prove in Lean a function that the
  tool refuses. What you get there is a Lean theorem, not a pass. New: functions that call other functions, if each
  called function has its own proof by hand, or if your statement leaves out the inputs that lead to the call;
  functions that check the stack guard of the compiler, in programs linked with `-static -no-pie`; seven more
  examples; and a list of what to try before you stop. The check command now also prints what such a proof does not
  cover.
- **Libraries with branch protection:** the refusal now names the instruction, for example `paciasp`, and says what
  you can do.
- **Two commands for proofs by hand now stop if the library is outdated.** After an update without a new build, a
  result could rest on old compiled parts of the library. The command that checks a proof and the command that makes
  the search index now stop and say so. With `--lean` the check can't know it, and says that. For a function that
  writes a struct, the tool now builds the modules with the claims before its last check, as it did for all other
  functions. If you have a result from a checkout that was updated and not built again, build and run it again.
- **Proofs by hand: stores with a negative offset now work,** for example `stur w2, [x0, #-1]` or
  `stp w2, w3, [x0, #-4]`. Before, `paths` accepted them, but Lean ran out of memory on the file that it wrote, and
  gave no message.
- **Known fault: build again after every update.** Until then a result can rest on old compiled parts of the library,
  and the tools do not always notice. `docs/BUILDING.md` says what to do.
- **CertiFFI can now be built on computers other than our GB10.** Before, the preparation stopped there. We have
  built everything from nothing on a rented Arm server and on a rented Intel server. Such a build uses facts
  recorded on our GB10 and says nothing about the computer it runs on. It needs about 40 GB of disk;
  `docs/BUILDING.md` said 18 and is corrected.
- **The first line of the message is now always the result:** `PASS`, `PROVISIONAL`, or another line, and then the
  tool certified nothing. Before, other lines could stand above it, for example the lines about a loop. The line about
  the bytes of a fixed table now comes only with a pass, inside the message. Before, it went to stderr, also when
  there was no pass.
- **Two messages for an open goal say more.** If two arrays may overlap and the model is wrong, the tool now shows the
  goal that Lean could not prove. Before, it said only that a check had failed. And in pass 1, if a goal is about a
  call with 0 (NULL) for a struct pointer, the tool says so. It does this only if exactly one argument may be 0.
- **Pass 1 can prove more models with a rotation in functions that read a struct.** One with `rotateLeft` under
  several conditions stayed open after more than three minutes and now passes. With a wrong rotation in the model the
  tool can still take several minutes until it answers.
- **Functions that write a struct:** for a wrong model of a struct with many fields, the tool now shows the open goal
  much sooner. In our example with 16 fields it took 91 seconds instead of 766.
- **Proofs by hand: step proofs for `paciasp`, `autiasp` and `bti`, for runs without interruption.** Compilers add these
  for branch protection. The tool itself still refuses them. `docs/MATRIX.md`, "Branch protection", names two more
  conditions that such a proof needs. An example is in `docs/by-hand/examples/room`.
- **New: `--by-hand`, for a function on numbers whose loop the tool refuses.** The tool cuts the loop into questions
  about values. You prove them in Lean, or your AI agent does. Only a fixed list of tactics is allowed; the tool
  prints it. Lean checks the proof, and the tool then prints a pass. The pass says at the top that the proof came from
  outside and that the model was not judged. With such a proof a model can pass that only repeats the code, so read
  the model. The function may take numbers of up to 64 bits and must return one 64-bit number. It may not touch
  memory, call another function or have a stack frame. Instructions that the tool does not know are still refused. The
  handbook is `docs/by-hand/README.md`.
- **The tool knows more instructions**: division by a value in a register (`UDIV`, `SDIV`), `SMULH`, `EON`, `SUB` with a
  widened register, `LDURB`, `LDURH` and `STURH`. If a function divides, the pass message says what the processor does where C
  promises nothing: dividing by 0 gives 0, and the smallest signed number divided by -1 gives itself. Loops that fill an array
  of 16-bit elements with `STRH W2, [X3], #2`, as gcc makes them, are now accepted. In loops that write an array, division,
  `SMULH`, `EON` and `SUB` with a widened register are still refused. Loads and stores that move the pointer first,
  such as `LDR X2, [X1, #8]!`, have their proofs now, but no kind of function accepts them yet. The two stores that open
  a stack frame, `STP` and `STR X30` on SP, were accepted before and still are.
  Functions that write a struct still refuse `UDIV` and `SDIV`.
- **Loads and stores with a 32-bit index**: `LDRB W0, [X0, W1, UXTW]` in table lookups, and `STRB` with the same kind of
  address into the array of bytes that a field of a struct points to. Compilers write them for a `uint32_t` index. Lookups
  in a fixed table also take an index of type `int` (`SXTW`). As before, the code must mask the index below the length of
  the table. In the array behind a field, an index that the store widens with its sign is still refused, and so is every
  32-bit index in a loop.
- **The tool can now check functions that write one struct, but it does not call the result a pass yet.** The function
  may read and change the fields, take numbers and return a number. It may also store single bytes in one array of bytes
  that a field of the struct points to. It may have branches, but no loop, call or stack frame, and only one struct
  pointer. If the proof succeeds, the message begins with `PROVISIONAL`, not `PASS`. `result.json` has status
  `provisional`, and the exit code is 3, not 0. If the tool's check works as intended, Lean has checked the proof, as it
  does for a pass. But more than a third of the tool's new code for this form has been reviewed only by its author. A
  fault there could make a result speak about another claim or another model than the ones in your file, or let a result
  through whose proof was not checked in full. No version of the tool will say `PASS` for this form before a person has
  read the parts that only their author has examined so far. That reading is needed. It may not be all that is needed.
  The guide has a new section with examples in C and Rust.
- A loop that stores zero in 16-bit elements (`strh wzr`) can now pass, if the store has no index register.
- **Every pass now tries to say what holds when Linux interrupts the call.** The option `--interrupted` is no longer needed. The second
  theorem now also covers functions that read structs, calls that have not returned yet, and other threads that write
  to memory outside the declared part. It still has more conditions than the certificate: see "Interrupted runs" in the
  guide. If the tool can't prove it, the certificate still counts, and the message names the reason.
- **New in the library: calls that start with pages missing from memory.** The second theorem of a pass, about interrupted
  runs, asks that everything is in memory at the start. `AbsentStart.interrupted` carries the result over to a start with
  missing pages. It assumes three more things about Linux, and you do this step in Lean yourself: the tool does not do it
  for you. See "Pages that are missing at the start" in the guide.
- **A pass now shows a limit on the number of instructions**, for example `at most 2 + 5 * n`, where n is the number of
  elements. Lean proves it for every run without interruption of a call that meets the conditions. Loops with a
  `decreases` line show none yet. It is no limit on time.
- **The result now holds for every run without interruption**, also while others write to memory that the call does
  not use. Before, a pass said only that one such run exists. The guide says what "without interruption" means.
- The guide and the pass message now name a condition that was missing: memory that another thread or process writes
  before or after the call must be handed over properly, for example with a lock. No theorem has changed.
- **Open goals now show the facts that belong to them.** Pass 1 could show an equation that is false when read alone,
  although the model was right, and said that most likely the model was wrong. This concerned searches, tables, array
  loops, records and functions with a narrow argument. The message now prints the known facts above the goal. If an
  argument `x` is narrower than its register `x✝`, it says that `x` is the low part. For records it says which totals to
  try. No pass was affected.
- **The tool can now check functions that read structs through pointers.** The function may have branches and take up to
  eight arguments, structs first and then numbers. Up to three of the pointers may be NULL, if the certify line says `or
  null`. It may not write, loop, call or use a stack frame. The tool
  knows only the layout that you write in the author file, not your C or Rust type. The pass message therefore has
  assertion lines for C and Rust. Compile them with your source: without them, nobody has checked that the layout is
  that of your type. The message says why a Rust type needs `#[repr(C)]` and warns if the program file names rustc, and
  the guide says how to declare and test C bit fields, which the assertion lines can't name. The guide has a new section
  with an example. We have tested this with small functions in C (gcc, clang) and with five in Rust (`rustc -C
  opt-level=2`). A larger function can still be too much for the tool: from rustc, one with six conditions joined by
  `&&` passed, and one with eight ran out of its budget of steps.
- **The constant-time result now also covers runs during which others write to memory.** Before, the result did not
  cover a run during which another processor core or a device wrote to any memory of the computer. Of these runs, it now
  leaves out only those during which somebody else changes memory that the comparison itself uses: its code, the two
  numbers and the page table entries for the code and the numbers. All other memory may also differ at the start of the
  two runs. This is a new, third part of the theorem. The two earlier parts have not changed. The README now also names
  two conditions that it did not name before: the processor's system registers must be the same at the start of both
  runs, and where Arm leaves something open, the result assumes the same choice in both.
- **Correction of 2026-12-25: the README promised too much about the constant-time result.** It said that every
  uninterrupted run of the comparison has a matching run. The theorem covers only runs in which also no other processor
  core and no device writes to any memory of the computer between two instructions, not even to memory that the program
  does not use. On a busy computer we expect such runs to be rare. The README has said so since then. The entry above
  has made the result wider since. The README also names a condition of the results about the comparison and signing
  that was missing: while the function runs, nobody else may change memory that the program can see. The correction
  changed no theorem.
- **Pass 1 now proves more models as you would write them.** In a reduction you may give a step a name, such as
  `larger` in `xs.foldl larger 0`. Before, the goal stayed open unless you wrote the function inline. The guide says
  which helpers this covers. And for a function that reads 64-bit words from fixed tables, the model may have other
  brackets or another order of `|||`, `^^^`, `&&&` or `+` than the program. What a pass means has not changed.
- **Pass 1 can now prove more models with packed bit fields**, for example a date, a colour, a device register or four
  bytes that form one word. This concerns functions on numbers and functions that read a fixed table, if the model
  shifts and also masks or joins (`<<<` or `>>>` together with `&&&` or `|||`). For a function on numbers the tool may
  skip this if the code of the function has branch instructions. Before, such a goal could stay open although the
  model was right. What a pass means has not changed.
- **Pass 1 can now prove `ntohs`, `ntohl` and a swap of all eight bytes on a plain number**, where the program
  exchanges the bytes with `rev16` or `rev`. Before, the two models of `ntohs` that we tried stayed open in pass 1.
- **If the default proof runs out of its budget on a function that takes only numbers, the message now shows the open
  goal.** Before, it showed none. This works only for an author file with one certify line.
- **A loop can now pass if one value counts up and another counts down**, each by one in every round.
- **If the tool cannot show that a number of a loop stays in its range, the message now names what it could not
  show.** Before, it asked you to report a fault of the tool.
- A function that calls others with `bl` may now have conditional branches itself, so a call may lie on some of its
  paths only. It may have no loop and at most 16 paths.
- A function without branches may now go on after a call to a function with one conditional branch, for example a
  `clamp` that returns early. Before, such a caller was refused.
- A function that reads an array may now hand the whole array to a certified array function, also on some of its paths
  only. The pass message names each called function with its address, says that the certificate assumes their code is in
  memory exactly as in the program file, and names a theorem which shows that the conditions of the certificate can be
  met. Recursion is still refused. With `--interrupted`, the pass message says that interruptions inside a called
  function are covered.
- The guide now has a second worked example for interrupted runs: a function that calls another one and uses the stack.
- Pass 2 now also works for a file with several `certify` lines. The tool writes a file with a place for each proof.
- **Pass 1 can now prove more models of struct functions that pick or join bits**, for example two bytes joined to a 16-bit number
  where the program swaps the bytes of a loaded word, or a masked field where the program rotates it. Before, the goal
  stayed open and needed a proof by hand.
- **Pass 1 shows the open goal in more cases.** For a function that reads fixed tables or structs, the proof could run out
  of its budget. Then the message had no goal, for structs at most the value that the program computes. Now the tool
  asks Lean again with a shorter proof and usually shows the goal that this one leaves.
- The tool now accepts the instruction `REV16`, which gcc and clang can use for `ntohs` and `htons`. In a loop that writes
  an array it still refuses it.
- **The pass message has a new order and no longer lists every condition.** First it says what the pass does not cover
  and which part of the result it does not check. Then come the program file with the address of the function, your
  claim and your model, hints, what is proved, and a selection of the conditions. The full list is in the guide, under
  "What a pass means and assumes". The new message changes no condition of the theorems. But the guide and the README
  now name more of our assumptions: about the type and the attributes of the memory, about code that a program loaded
  itself, about Linux's page tables and system registers, and about loads and stores that are stopped halfway.
- The pass message has new hints: an argument that may be a pointer, an argument that is read from X8 to X17, where a
  C call passes none, different names in the certify line and in the model, the sign of a difference, as in
  `(x - y).toInt < 0`, and a shift by a number that is known only at run time. The hint that `<` compares unsigned
  numbers was missing for some models, for example some searches; it now comes there too. The hints don't change the
  result of the check.
- **The hints on signs, division and longer words now come from the definitions as Lean compiled them.** Before, the tool
  searched the text of the author file. It missed some places, such as a comparison inside a function without brackets,
  and gave some hints without need, such as `<` on words for natural numbers. The hints don't change the result of the
  check.
- The pass message now also says: what a search without `or null` gives if nothing is found, that you must compare the
  fields of a record with your source, that a count register must hold the count in all 64 bits, that a separate copy
  such as `f.constprop.0` is not covered, that a virtual machine that ran earlier may break a condition, and that the
  comments around a definition are not shown. It names the theorem on interrupted runs in full, says which kind of
  place it does not show, and warns about look-alike letters in characters and texts, too.
- The sentence about the stack frame said that the function changes no byte outside it. What is proved is about the
  bytes that the program can read. The message now says so.
- The note on wrapping numbers called a number "the exact number" also where it was only the sum so far in a loop. For
  eight elements of 2^63 it said 2^64. The exact sum is 2^66. It now says "At one step the number is ...". No pass
  was wrong.
- Some sentences of the pass message are clearer. A line number in a note is now called a line "of the author file",
  so that nobody looks for it in the C or Rust source. The note on wrapping numbers now says that only its search uses
  sample inputs, and that the proof covers every call that meets the conditions. Before, one form of it said "every
  input", which was too much. After pass 2 the message says that the pass rests on a proof in the author file, and how
  many lines this proof has. What a pass means has not changed.
- If pass 1 leaves a goal open, the message now says how to read it: if the goal can be false for some input, most likely
  the model, the certify line or the program is wrong. If it is true for every input, it needs a proof in pass 2. Lean has
  simplified the goal, so its two sides need not be the program and the model.
- The refusal of vector instructions now says that compilers can also make them from a sum of several fields, not only
  from a loop over an array.
- **Many names with two meanings are now refused.** Example: you define both `step` and `Fast.step`, and use `step`
  inside `Fast.run`. Lean takes one of them, and a reader of the pass message could take the other. An author file that
  passed before can be refused for this. Give one of the two another name and run the tool again. A value that is
  written as another struct with the same layout, as in `(t : Head).len` for a `Token`, is refused, too.
- The pass message has new hints on names. It warns if you call one of your own definitions with exchanged names, such as
  `f a b` where `f` names its arguments b, a. It also warns if a `let` or a `fun` gives the name of an argument a new
  meaning that uses another argument. If the tool finds no names for two arguments of the same type in the model, a note
  says which argument gets which register. A warning about an argument that is never used no longer shows a name that Lean
  invented. These hints never change the result of the check.
- Three refusals that started `Tool limit in` now start `Tool limit or tool fault in`. Two of them now say that the tool
  may have written a wrong proof. The pass message of a function that calls others now names them with their addresses.
- If a model does not compile, the tool now shows Lean's first error. Before, it could ask for a proof that no one can
  give.
- The warning about a signed comparison with a number outside the signed range now also comes if the number is a name of
  your file or a calculation with written numbers. Before, the tool said nothing about `x.toInt < 2 ^ 31` for 32 bits,
  which always holds.
- The same warning now comes for a comparison with the largest or smallest signed number that can only give one answer,
  such as `x.toInt ≤ 2147483647` on 32 bits.
- A model that writes a number of enormous size as a calculation, such as a power of a power of a power, no longer makes
  the check run out of memory. The tool now refuses a number that is too large to compute, or that takes too many steps,
  where the number is converted to a word or stands in a signed comparison. This holds also if the word is then cut to
  fewer bits. A number of that size is not always caught, for example if a recursion of yours builds it.
- The tool now refuses a function at an address below 0x8000. Linux on our GB10 doesn't let an ordinary program use
  such addresses, so the function can't run there.
- Some functions that the tool could not check now pass: those where the compiler made a conditional comparison (CCMP)
  from a test such as `a > 3 && b > 9`, and those that store to the stack, for example before a call, and then read the
  flags. Before, the check ran out of memory or stopped with an error of Lean. Loops with a conditional comparison are
  still refused.
- **Loops that reverse the bytes of each array element can now pass,** if the elements have 32 or 64 bits and the code
  uses `REV`. Such loops read or write big-endian numbers. The guide has a new section, "Reverse the bytes of each
  element", with an example. Both pointers must be aligned to the element size. Most loops that reverse the bytes of
  16-bit elements are still refused.
- **The draft definitions for constant time with the processor's DIT mode (`CT1`) are stricter.** They accepted some
  instructions for which Arm does not promise a time that is independent of the data: the signed division `SDIV`, the
  atomic `CAS`, `CASP` and `SWP`, and others such as `PACGA` and `SUBP`. Now they refuse them. Other loads and stores,
  and branches, are still accepted as whole groups, also some that Arm does not list. So `CT1` is still not Arm's
  list. The constant-time result in the README is about the path and the addresses only. It promises nothing about
  time, and its statement does not change.
- **Pass 1 can now prove many divisions by a constant,** such as `a / 10` and `a % 10`, although compilers replace
  them with a multiplication and a shift. The guide has a new section, "Division by a constant", with the limits.
- **The pass message now warns if the caller may see fewer bits than the certificate covers.** The tool can't see the
  return type in your source. With `returns x0`, the caller of an `int` function sees only the low 32 bits of the
  certified value, and a pass for a `uint8_t` function can promise 300 where the caller sees 44. The theorem was true,
  but the message did not say so. If you have a pass for a function that returns fewer bits than its return clause says,
  check that the low bits of its model are what the caller needs.
- The pass message now says in its second line that a pass covers only calls without an interrupt, a page fault
  or a signal. That was always so. Before, it stood in a long sentence further down.
- **The tool now accepts `returns U8` and `returns U16` for scalar functions** that return a type of 8 or 16 bits, such
  as `uint8_t` or `bool`. Before, only a claim about 32 or 64 bits was possible. With `returns x0`, a pass for a
  `uint8_t` function can promise 300 where the caller sees 44. If you have a pass for a scalar function that returns 8
  or 16 bits, check it, and certify the function again with the right width. For loops over arrays, tables and searches
  there is no such clause; there the caller sees only the low 8 or 16 bits of the certified value. The pass message now
  warns about this. If you have a pass with `returns U32`, check that your function does not return more than 32 bits. If it
  does, the caller also reads bits that the pass has not checked. Then certify the function again with `returns x0`.
  That checks all 64 bits of X0, but not X1, where a larger result such as a 128-bit number or a Rust `Option` can have
  a part.
- The note on wrapping numbers now says that it reads the numbers as unsigned. Before, it only called a number "the
  exact number". For signed numbers, such as a C `int`, that number could be wrong, and it could even be the wrong
  result of the function itself. No pass was wrong. If you relied on such a note for signed numbers, look at the
  case again. When it finds nothing, it now names some cases that it does not report, such as `x + 1` at the
  largest value.
- **The pass message now says which part of a result it does not check.** Some functions return a part of their
  result in X1. In C these are a struct of more than 8 bytes and a 128-bit number. In Rust it is common: `Option`,
  `Result` and pairs of numbers often come back in X0 and X1, even if they are small. For an `Option<u64>`, X0 says
  whether there is a value, and X1 holds the value. A pass with `returns x0` speaks about X0 only, and a pass with
  `returns void` about no return value. Before, the message did not say so. The theorem was true for what it says.
  If you have such a pass, don't rely on it for the other part. The tool can't certify that part yet; running it
  again only makes the message say so.
- **Every pass and every refusal now shows the request.** Put the words of the person who asked for the function at
  the top of the author file, each line after `--|`. The tool prints them and does not compare the model with them.
  Without them the message says `REQUEST: NONE RECORDED`, and a pass still counts.
- **The pass message now gives hints on the meaning of a model.** It names a comparison of a word with 0 that is
  always or never true, such as `a - b < 0`, and the test that was perhaps meant. If a sample input reaches them, it
  also names a subtraction on natural numbers that stops at 0 and the default that `xs[i]!` takes for a missing
  element. It does not look at such a subtraction directly in a comparison or in a definition that carries a proof.
  It says whether the comparisons, shifts and divisions of your model read words as unsigned or as signed numbers. The
  hints never change the result of the check.
- **The pass message warns about more places where a model can differ from what you meant:** `/` and `%` on `toInt`
  numbers, and a `bool` result. These are text searches or general sentences and do not find every case.
- **The tool passed some program files that it should have refused.** In these files a load segment without file bytes
  (`FileSiz` 0 in `readelf -lW`) starts on a page that holds code of the certified function. Linux replaces that page
  when it loads the file, so the code that we checked is no longer there. The theorem itself is true, but it assumes
  that the checked code is in memory, and here it is not. On our GB10 such a program crashed. From the source of older
  Linux versions, such as 6.6.0, we expect that it can also run other instructions there and give a wrong result
  without an error. We have not run that case. The tool now refuses every file in which another load segment touches a
  page with code of the function, also some harmless ones. If you have an older pass, run the tool again on the same
  file.
- A `certify` line must now give the result in X0. A result in another register is refused, because a C caller does not
  look for it there. The tool also refuses a name in a `certify` line if Lean takes it for one of your definitions and
  a reader could take it for another one. The theorems were true, but they could say something else than a reader
  thought. If you have an older pass, run the tool again.
- The theorem about a search that returns the address of an element (`returns ptr a`, also with `or null`) now also
  says that the position in your model lies in the array. In the form without `or null` it may also be the length.
  Before, a model could name a position outside the array that leads to the same address, because addresses wrap around
  at 2^64. The address in the theorem was the one that the program returns. Only the position in the model could
  mislead a reader. We know of one such pass, our own test. It put its own theorem in the place of the generated one,
  see below. If you have an older pass of such a search, run the tool again. If the same files pass again, the position
  was in the array all along. Your author file needs no new proof for this.
- In OSWitness an interrupt may now become pending, or replace one that is waiting, between any two steps of the
  thread. These trust statements use the same step, so they now also speak about runs with such interrupts:
  `Deploy.TrustV0`, `Deploy.Trust`, `Deploy.MemLink.TrustLink`, `Deploy.MemLink.TrustFrom`,
  `Deploy.MemLink.TrustLinkFrom`, `Standard.SealStep.AdequateKernel` and `Standard.SealStep.AdequateObs`. Their Lean
  text is the same; what they mean is wider.
- **Two kinds of misleading definitions are now refused.** In a pattern, a name such as `LIMIT` is a new variable that
  fits every value, even if the file defines `LIMIT`. And a tactic could choose the value of a definition, without the
  pass message showing which one. The theorems were true, but they said something else than a reader would think. If you
  have an older pass, run the tool again.
- **The tool now refuses more of these misleading definitions.** A name in a pattern of `match`, `if let` or `matches`
  may not repeat the name of an argument, a `let` or a `where` helper, unless the match is on that variable itself. In
  the equations of a function and after `fun |`, the tool only warns. It does not check the names in `let (a, b) := ...`
  and `fun (a, b) => ...`. A `by` or `‹ ›` in your text may not fill in a value that was left open before, as in `let y
  : U := _`. The tool still misses an open value that Lean fills by itself, for example while it proves that an index is
  in range. The guide says what to look for. And Lean's warning that a name in a pattern looks like a constructor is no
  longer lost, for example in a definition whose name contains a letter such as `é`. The theorems were true for the
  models as Lean reads them. If you have an older pass, run the tool again. If a file is refused now, look at that line:
  your model may say something else than you thought.
- **The tool now refuses a helper with a dot in its name,** such as `where foo.go`. Before, it could take such a helper
  for a part of another definition and then not check its text. A misleading definition in the helper, of a kind that
  the tool refuses elsewhere, went unnoticed. The theorem was true for the model as Lean reads it. If your author file
  has such a helper, don't rely on an older pass: rename the helper and run the tool again.
- **A theorem in the author file could take the place of one that the tool generates.** This happened if its name
  contained the name of the certified function, for example `Demo.find.prove`. In our test, a search then passed
  although its model gives a wrong position. We have not tried this with every other form. The theorem was true and
  the returned address was right, because the wrong position leads to the same 64-bit address. But the model did not
  say what a reader would think. The tool now refuses such names and checks that each certificate uses the generated
  theorem. If your file has such a name, do not rely on an older pass. Choose another name and run the tool again.
- The messages about calls of library routines such as `memset`, about vector instructions and about several loops now
  say what often causes them, and which compiler flags often help. The guide has a new section on these flags. What the
  tool accepts has not changed.
- Constants that do not fit their type are now refused. Check older specifications for them.
- Helper definitions with the name of a library definition are now refused, and so is code that the program file loads
  as writable. The tool also refuses code that the program cannot read. For the names, check older specifications.
  For the code, run the tool again on the same program file.
- A name in an author file that the library uses in another place, for example `machine.ret`, no longer makes the check
  of the generated examples fail. Certificates were not affected. Helper definitions that hide a library name in the
  model are still refused.
- For the comparison function, we now also claim runs that a timer or device interrupt pauses, if the function returns.
  The README says what is assumed and what the worked examples show.
- Two more worked examples for the comparison function, with interrupts after its first instruction.
- For the comparison function, we claim runs that Linux pauses for page faults again. A worked example with one page
  fault now shows that all conditions can hold together. The README says what the example does not show. For the
  constant-time result and the signing result, nothing changes about page faults.
- For signing, we now also claim runs that a timer or device interrupt pauses, if the function returns. A new worked
  example shows that the conditions can hold together, for two test keys, with interrupts before the first instruction.
  The README says what is assumed and what the example does not show.
- A second worked example for signing. Here the interrupts come near the end, after the function has computed its result
  and before it clears its scratch memory. We still have no example with an interrupt during the computation.
- With `--interrupted` the tool also tries to prove a second theorem for each function, about calls that a timer or device
  interrupt or a page fault stops. It says what is true if the function returns. The guide says what it assumes and what it
  does not cover.
- The pass message shows your model, every definition of yours that it uses and how Lean reads them. If they are longer
  than 60 lines together, it shows only the names and says so. It warns about unused arguments and about signed
  comparisons with numbers outside the signed range.
- A second reader takes the address and the instructions from the binary again, and Lean compares them with the
  generated code.
- More constants that do not fit their type are refused: shifts, casts, sums of written numbers, and many named or
  computed constants. The guide says which cases the tool does not check.
- A function may now call certified functions with `bl` and continue afterwards. The guide lists the rules.
- The claims about interrupted runs ask for less: Linux no longer has to give back two hidden processor settings,
  SCTLR_EL1 and TCR_EL1, unchanged. With a kernel at EL2 they don't control the program, but a virtual machine can
  change them. The claims may still not apply after a virtual machine has run. Why a virtual machine still matters is
  in the README and the guide.
- The claims ask for less about the memory attribute registers. Before, MAIR_EL1, MAIR_EL2 and MAIR_EL3 all had to be
  free of reserved codes. Now only the register that is used for the program's own memory counts, which is MAIR_EL2
  under a Linux kernel at EL2. So a value that a virtual machine left in MAIR_EL1 no longer takes a run out of the
  claims. The claims may still not apply after a virtual machine has run, for other settings. The README and the guide
  say which.
- The signing result now holds for every load address that is a multiple of 4096, as long as the function's code and
  tables lie below 2^48. Before, it held for one fixed address, which a normal start does not have. The limit of 2^48
  is not new, and the other conditions are the same as before. We don't know yet whether a normal start meets all of
  them; the README lists what is open.
- **The signing claim now says exactly when signing succeeds and which signature it writes.** New theorem
  `ctSignPageAddressExact`, beside `ctSignPageAddress`, with the same conditions. It adds: if the function returns,
  success exactly when the key is valid and the first usable one among the first 256 nonces of our Lean model of RFC
  6979 passes the final check, and then the 65 output bytes, the recovery byte included, are the signature made with
  that nonce. Before, the claim allowed any usable one of the first 256 nonces, so a function that chose among them
  could meet it. `ctSignPageAddress` and its text are unchanged. The proof adds only new files.
- **The five mathematical facts behind the signing claim are now proved. Everything else that the claim assumes
  stays.** Before, its theorems took five facts about secp256k1 and about checking signatures as conditions. CertiFFI
  now proves all five, with Lean's own library only. The theorems `ctSignPageAddressFactsProved` and
  `ctSignPageAddressExactFactsProved` say the same as `ctSignPageAddress` and `ctSignPageAddressExact`, without these
  five conditions, and take their place as the claims. The old theorems are still there, unchanged. All other
  conditions are the same as before, and so is everything under "What you still have to trust" in the README, except
  its last item. The two worked examples for signing no longer assume the five facts either. This does not prove that
  ECDSA is secure. We prove that the base point G has order n, but not how many points the curve has. The definitions
  of the curve and of a valid signature still have to be read by a person.
- The three results no longer ask that the signing program's system-call filter is installed and that the process is
  barred from gaining new privileges. The proofs never used these two conditions. So these two conditions no longer
  exclude the calls that the program makes before it locks itself down. All other conditions stay, for example that
  everything the function needs is in RAM. We have not shown that these calls meet them.
- **Repaired: in some searches over signed bytes the tool refused a right function and said wrongly that no example
  input leaves the loop early.** No wrong pass came from it. The tool now tries more values, and if it still finds no
  example, it says what it tried.
- **Old proofs about memory may need one more step.** In a `Memory.lean` that `memory` writes again, a long value can
  have a name now (`let v3 := ...`), for example in a premise of a loop's theorem. If an old proof of yours stops there
  at `rw`, put `dsimp only` before it.

## v0.1 (2026-12-22)

- The walk generator now reads the namespace, entry point and symbols from each program’s profile.
- CertiFFI now checks the signing function in the pinned v3 Arm binary from entry through return.
  The proof assumes five mathematical facts about secp256k1 and ECDSA verification. On success the
  64-byte signature verifies. On failure the function clears all 65 output bytes. It clears the
  scratch stack and specified registers in both cases.
- For uninterrupted runs, the signing proof shows that there is a run that returns. Its limit for the
  number of steps is too large to say anything about time. If Linux pauses a run only for page faults
  and the function returns, the same result holds at its first return. (Since 2026-12-24 we no longer
  count this as a result, see below.) The proof does not show that every such run finishes. The
  constant-time result still covers only the comparison function.
  [What is proved](docs/WHAT-IS-PROVED.md#what-the-signing-claim-covers) explains the entry and machine assumptions.
- The claims apply only on an NVIDIA GB10 under a Linux kernel running at EL2 (VHE host mode), not inside
  a virtual machine, in a single-threaded process with the signing program's signal and system-call
  restrictions, with no device memory mapped, and only when the function is called directly.
  The theorems of v0.1 already state this. The README did not say it until 2026-12-23.
- Correction of 2026-12-23: no claim of v0.1 covers a timer or device interrupt that arrives while the
  function is running. The README had said that the results hold even if Linux interrupts the function.
  The theorems have not changed.
- Addition of 2026-12-24: the signing result holds only if the program is loaded at one fixed address. Linux
  normally loads it at a random address. The theorem has always said this. The README named a fixed address,
  but not what follows from it.
- Change of 2026-12-24: v0.1 claimed its results also for runs that Linux pauses only for page faults.
  We no longer count that as a result of v0.1, for any of the three, because v0.1 has no worked example
  with a page fault. The theorems have not changed.
- Addition of 2026-12-24: the v0.1 results about the comparison did not cover the call that the signing program itself
  makes, because it comes before the program has locked itself down, and v0.1 asked for that. The README did not say so.
  For the same reason the v0.1 signing result did not cover the program's first signing call, a trial with a test key.
- Addition of 2026-12-24: if a virtual machine has run on the computer since it was started, it is possible
  that none of the three results applies, not even to a run without interruption. It can leave a value in
  MAIR_EL1, a hidden setting of the processor, that the conditions don't allow. The theorems have always
  had this condition. The README did not say so.
- The proofs use IsaWitness v0.18 and OSWitness v0.16.
- The release checker now recognizes both approved reviewer names, `reviewer-2` and `review-r2b`.
  It still checks that the reviewer matches the recorded verdict and that the evidence matches the binary.
- A fresh checkout now fetches the two evidence files added with the signing proof. The downloader
  checks the archives and each required file against their recorded hashes. It uses the same binary
  names and hashes as the proof generator.
