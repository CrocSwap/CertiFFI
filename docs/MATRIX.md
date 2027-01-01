# Check one AArch64 function

**The first run takes longest,** because Lake must first build the library and the two projects it needs. If nothing is built yet, this can take an hour or more on a GB10. [Building and checking](BUILDING.md) gives times. After that, single small functions took between about 1.5 and 8 minutes in our tests on a GB10. Two or three functions that call each other took between about 4 and 9 minutes. A model that Lean cannot prove equal to the code, right or wrong, can keep the tool busy for several minutes before it answers. Before invoking Lake, the runner parses the header, checks the ELF and generates source for the function and its concrete examples. Lean still has to check the proofs. Keep the build products for later runs.

These are single tests on a GB10, not limits. The longest function without a branch and without loads that passed has 60 instructions. It took 14 minutes and 9 GB of memory, so a computer with 8 GB is not enough for it. With one branch, 30 instructions passed. With loads from a table, the automatic proof stopped at about 20 instructions. With a proof by hand, 38 and 59 passed. They took 15 and 28 minutes.

Use Python 3.12 or later and the pinned Lean toolchain in the root of a clean CertiFFI checkout. We use the tool on an NVIDIA GB10. It has also run on rented Arm and Intel servers, see [Building and checking](BUILDING.md#read-this-first). On an x86-64 computer you need a cross compiler for your own function, for example the packages `gcc-aarch64-linux-gnu` and `libc6-dev-arm64-cross` on Ubuntu. A pass does not speak about the computer on which you run the tool. It speaks about the processors and systems named under [What a pass means and assumes](#what-a-pass-means-and-assumes). Keep your ELF, author file and output outside the checkout. Set `FROZEN` to the full commit hash of the checkout, `FROZEN=$(git rev-parse HEAD)`, and `D` to the absolute path of your input directory. If somebody told you which commit to use, compare the two first.

## Choose a header

Each row shows the arguments and return clause after `certify Demo.symbol`. Use the names of your arguments and the registers from the function. Add `frame 0 keeps abi` (for a scalar function that stores below SP, see [Stack frames](#stack-frames), and for a function that calls others, see [Several functions and calls between them](#several-functions-and-calls-between-them)), the loop clause where shown, and `models NAME`. A matching header lets the checker try the instructions.

| Operation | Arguments and return clause | Loop clause |
| --- | --- | --- |
| One to eight scalars | `(a : U @ x0) (b : U @ x1) returns x0`, or `returns U32 @ x0`, `returns U16 @ x0` or `returns U8 @ x0` for a [narrow result](#narrow-results) | None |
| Read-only array | `(xs : roArray U @ x0 length x1) returns x0` or use `endAt x1` | `loop xs.prefix p => f p` |
| Read-only array with 64-bit word arguments | `(xs : roArray U @ x0 length x1) (v : U @ x2) returns x0` | `loop xs.prefix p => f p v` |
| [Value-dependent loop](#value-dependent-loops) | Scalar arguments, optionally preceded by one counted read-only array, then `returns x0` | `loop (lo hi) invariant (…)` followed by `decreases (…)` |
| [Fixed table](#fixed-read-only-tables) | `(t : roTable U8 @ x1 fixed 16) (x : U @ x0) returns x0` | None |
| [Struct behind a pointer](#structs-behind-pointers-read-only), read only | `(t : roStruct Token @ x0 or null) (n : U32 @ x1) returns U32 @ x0`. One or more structs, then numbers | None. Declare Token in the layout |
| [Struct that the function writes](#functions-that-write-one-struct) | `(q : rwStruct Quota @ x0) returns U32 @ x0`. Exactly one struct pointer. Numbers may stand before or after it. New form, not fully reviewed: its result is `PROVISIONAL`, not `PASS` | None. Declare Quota in the layout |
| Records with selector | `(rows : roArray Row @ x0 length x1) (k : U32 @ x2) returns x0` | Declare Row in the layout |
| Compare or search, may stop early | `(a : roArray U8 @ x0 length x2) (b : roArray U8 @ x1 length x2) returns U32 @ x0`. One or two arrays, then scalars. See [Searches that stop early](#searches-that-stop-early) | None. Leave out the `loop` clause |
| [Element-wise write](#element-by-element) | `(dst : rwArray U8 @ x0 length x2) (src : roArray U8 @ x1 length x2) returns void disjointOrSame dst src` | None |
| Copy bytes | `(dst : woArray U8 @ x0 length x2) (src : roArray U8 @ x1 length x2) returns ptr dst @ x0 disjoint dst src` | None |
| Fill bytes | `(dst : woArray U8 @ x0 length x2) (v : U8 @ x1) returns ptr dst @ x0` | None |
| Add words in place | `(dst : rwArray U32 @ x0 length x2) (src : roArray U32 @ x1 length x2) returns void overlap dst src` | None |
| Update four words | `(dst : rwArray U32 @ x0 fixed 4) returns void` | None |

## Try a word sum

Save this file as `Total.lean` for a function whose ELF symbol is `total`. The tool adds the imports. The prefix equation describes the accumulator after the first part of the array has been consumed.

```lean
abbrev U := BitVec 64
layout Demo from image using AAPCS64
def sumWords (xs : List U) : U := xs.foldl (· + ·) 0
certify Demo.total (xs : roArray U @ x0 length x1) returns x0 frame 0 keeps abi
  loop xs.prefix p => sumWords p
  models sumWords
```

```sh
PYTHONPATH=tools python3 -B -m walk_gen.safety.matrix \
  --head "$FROZEN" --elf "$D/demo.elf" --author "$D/Total.lean" \
  --out "$D/total-pass1" --pass 1
```

Run one command at a time per checkout. If Git rewrites a pinned dependency URL to a canonical local directory, the runner records that local spelling in `mirrors.json` and passes it to Lake with `--packages`. This keeps the Git revision and avoids repeated writes to a shared remote configuration. Each output directory must be new. The runner keeps evidence there. At its end, also after an error, it removes its temporary Lean source directory and what Lake compiled from it. Compiled files that were there before the run stay, and the runner prints the name of their folder. Older versions left such files behind, and `tools/gates.py` can then say FAILED at `C-generic`. They lie in `.lake/build/lib/lean/CertiFFI/Programs` and `.lake/build/ir/CertiFFI/Programs`, in folders whose names begin with `Matrix`, followed by 20 letters and digits. Delete these folders while no run is going. If the runner says that a link leads there or that the run did not make a file, look first whose files they are. A run that is killed removes nothing. If an earlier run with the same author file was interrupted, the next run moves the leftover generated sources into `interrupted/` in the new output directory. It refuses to move tracked files, links or unexpected entries.

A pass applies only on processors and systems, and to calls, that meet the conditions under [What a pass means and assumes](#what-a-pass-means-and-assumes). For example, programs inside a virtual machine are not covered. The certificate covers only runs that Linux neither interrupts nor pauses for a page fault. The tool also tries to prove a second theorem, about runs that Linux does interrupt or pause.

## Accepted inputs

| Part | What to supply |
| --- | --- |
| ELF | Static little-endian AArch64 ELF64 executable. Give the symbol an explicit nonzero size in the symbol table. Its bytes must lie in executable text and in one matching executable load segment. No unresolved text relocations. No other load segment may touch a page that holds the function's code, and the code's own segment must be readable and must not be writable. The checker applies this for each of the page sizes 4, 16 and 64 KiB that can map the image, whatever alignment the segments declare. At least one must be able to map it. Some executables linked for 4 KiB pages fail because on a larger page another segment lies next to the code. Use the default AArch64 linker layout. Do not link with `-N`, `-n` or a `max-page-size` below 64 KiB. |
| Link address | Four-byte aligned instructions. Concrete examples use a 48-bit virtual address space. Text can start at `0x80000000` and cross page boundaries. The tool refuses a function at an address below 0x8000. Linux on our GB10 does not let an ordinary program use such addresses, so the certificate would speak about a placement that does not happen there. |
| Layout | One `layout Demo from image using AAPCS64` line and one or more `certify Demo.symbol` declarations (see [Several functions](#several-functions-and-calls-between-them)). Match each symbol exactly. You can split a `certify` header across lines after its first bracket. |
| Registers | Use distinct registers in X0 through X7 for the arguments. C passes its first eight integer or pointer arguments there, in their order. Only two forms may also use X8 through X17: one scalar argument without a `loop` clause, and a reduction over one read-only array without scalar arguments. That is only for assembly code that calls them in this way. The result must be in X0. X18 through X30 and SP preserved. Return with RET X30, or end with a plain branch to another certified function (see [Several functions](#several-functions-and-calls-between-them)). A frame of zero means no stack use. For scalars that spill, see [Stack frames](#stack-frames). |
| Scalar | For [value-dependent loops](#value-dependent-loops), give the carried values, invariant and measure. Otherwise use any control flow without a cycle: `B.cond`, `CBZ`, `CBNZ`, `TBZ`, `TBNZ` and `B`, nested or in a row, with early returns and shared code, within the limits listed under Several branches. See [Several branches](#several-branches). Every word must be reachable. A function with a stack frame has narrower limits, see [Stack frames](#stack-frames). Supply one to eight scalar arguments in model order. Use U8, U16, U32 or U (W also denotes 64 bits), or spell out BitVec 8, 16, 32 or 64. Each operation must have a supported value reduction. No memory access outside the function's own [stack frame](#stack-frames). |
| Read-only reduction | One read-only array. Give the pointer and a distinct register holding either an element count (`length`) or the address just past the final element (`endAt`). Match the actual load width. Use U8, U16 or U32 for 8, 16 or 32 bits and U or W for 64 bits. The parser rejects unknown element names. Define the chosen abbreviation in your file or give the explicit BitVec type. A read-only reduction must return a 64-bit word (`returns x0`). An 8-bit or 16-bit array must be read through a moving pointer. `LDRB` or `LDRH` with a register index is not accepted. |
| Search | One or two read-only arrays read side by side, with a loop that may leave at the first element where a test holds. No loop clause. See [Searches that stop early](#searches-that-stop-early). |
| Reduction loop | One literal-initialized accumulator. Empty input must return the seed. Each body path reads one element, advances one element and updates the accumulator. The checker needs proofs for the empty, entry, back and exit paths. |
| Control flow | The checker decodes every word, including unreachable padding. Branch and fallthrough targets stay inside the declared symbol, except for calls and final branches to other certified functions. A trailing NOP after RET can therefore fail. |

A valid header alone does not guarantee that the instructions are supported. Common gaps include a conditional branch on the data in a reduction loop beyond a zero test, a loop inside a scalar without a `loop` clause and an unsupported loop guard. In a reduction loop, a register that keeps a constant or a value computed before the loop, such as the limit in a saturating sum, is supported. A reduction is refused when the compiler loads only a part of each element, as clang does with `LDRB` for a count of the 64-bit elements that have some bit of a small mask set. Even a recognized load can leave a generated proof gap, as seen with one byte XOR loop. Stores outside the supported array forms, stack frames of functions with arrays or value loops, and calls other than those [described here](#several-functions-and-calls-between-them) need additional contracts. BR and BLR (jumps and calls through a register) are refused. The checker excludes SB, MRS, MSR and immediate MSR without a DIT/SSBS envelope. Loads and stores that move the pointer first (pre-index, such as `LDR X2, [X1, #8]!`) are not supported, except `STP` and `STR X30` on SP. For unscaled byte stores (`STURB`), see [Element by element](#element-by-element). Each executed NOP (HINT #0) costs one step and preserves the flags. A branch that skips padding incurs no steps for the skipped words. The fixed-table, overlapping add and fixed four-word forms do not support executed NOPs.

For some functions that the tool refuses, you can write the proof yourself: see [the handbook](by-hand/README.md). For a function on numbers this can end in a pass. For all others you get a Lean theorem of your own, which says less than a pass and is checked less than a pass. Read chapter 1 of the handbook first: some refusals protect you and must not be worked around.

- **Constant tables in the program.** A `static const` table is stored in the program and addressed with `ADRP`. A function that reads one is refused. Pass the table's address in a register and declare it as a `roTable` argument, see [Fixed read-only tables](#fixed-read-only-tables).
- **Vector instructions and library calls.** Compilers often turn a loop over an array into vector instructions, or into a call of `memset`, `memcpy` or `memmove`. They can also turn a sum of several fields into vector instructions. Vector instructions and such calls are both refused, vector instructions in some cases with the message "ambiguous walker form". The same message also comes for other instructions that the tool does not know, such as `REV32`. Use the [compiler flags](#compiler-flags) below. `-O1` alone is often not enough for clang and rustc.
- **Signed elements that are widened.** A load that extends an element, a field of a record or struct, or a table entry with its sign (`LDRSB`, `LDRSH`, `LDRSW`) is refused, even if the model uses `signExtend`. There are two exceptions: a search, and a loop that combines the elements of an array, such as a sum. In such a loop the load itself must advance the pointer (post-index, for example `LDRSW X3, [X0], #4`). If the model widens such an element, use `signExtend`, as the code does. With `setWidth` the model gives another value for negative elements, and the proof fails if the result depends on it. Compilers often use such loads when C code widens an `int8_t`, `int16_t` or `int32_t`, for example when it sums `int32_t` elements in an `int64_t`. Loads of `int64_t` elements extend nothing and are not affected.

A constant that does not fit its type would wrap around: for a U8, 256 means 0, so `x < 256` would never be true. The certificate would then be true but say something else than you meant. The tool refuses such a constant and names the line. This includes a power or left shift of two plain numbers, such as `2 ^ 8` or `1 <<< 8`, a sum, difference or product of plain numbers, such as `200 + 56`, and a constant converted by a cast, `BitVec.ofNat`, `BitVec.ofInt` or `UInt8.ofNat`, also a named or computed one such as `BitVec.ofNat 8 LIMIT`. A number that the model passes directly to a function of yours is followed into that function: with `def toU8 (n : Nat) : U8 := BitVec.ofNat 8 n`, `toU8 256` is refused. So is a constant that `setWidth` cuts, such as `(256#16).setWidth 8`. A negative number may go down to half the range: for a U8, `-128` is accepted and `-200` is refused. Write a number in the range of the type, or compare `x.toNat`. If you want the remainder, write it: `BitVec.ofNat 8 (LIMIT % 256)`. If a constant is too large to compute or takes too many steps, the tool refuses it. The tool does not notice every constant of this enormous size in time, for example if a recursion of yours builds it. Then the check can run out of memory and stops without a pass. If Lean only takes too long, the constant was not checked, and the pass message says so.

The tool does not check calculations on the word type with named numbers or arguments: with `def a : U8 := 200`, `a + 100` is 44. It does not follow a number through a match, a recursion, a pair, a function defined by `let` or a function that takes a function, such as `List.map`. It also misses a number that a function of yours chooses by a `Bool` argument. There can be more such cases, so check the numbers in the pass message yourself.

A signed comparison reads the highest bit as the sign: for a U8, `x.slt 128` compares with -128 and is never true. The pass message warns when a signed comparison (`slt`, `sle`, or `<`, `≤`, `>`, `≥` with `toInt`) uses a number outside the signed range. The number can also be a name of your file or a calculation with written numbers, such as `2 ^ 31`. It also warns about a comparison with the largest or the smallest signed number that always gives the same answer, such as `x.toInt ≤ 2147483647` for a U32. It also warns about `x.toInt < 128` for a U8, which always holds. It does not warn about `x.toInt = 128`, which never holds, or about a number that depends on an argument. A number that is too large to compute, or that takes too many steps, is refused. The warning can pass over a calculation that takes Lean too long.

A model can also wrap on some inputs only. In `if a + b ≤ limit then 1 else 0` on 64 bits, take a = 3, b = 2^64 - 1 and limit = 2. The sum wraps to 2 and the test says yes. The program does the same, so the certificate is true. After PASS the tool therefore tries 4,000 sample inputs on each model, not on the program, and compares the words with exact numbers. The proof does not rest on samples: it covers every call that meets the conditions. A NOTE shows an input for which a sum, a difference, a product or a power wraps, or for which `BitVec.ofNat` cuts a number. The exact numbers in it read the words as unsigned. For signed numbers they can be different. "At one step" means that the number belongs to one step of a loop or comes after an earlier wrap, so it need not be the exact number of the whole result. A note never changes the result of the check. If you mean it, as in a hash, write `-- wraps on purpose` on that line, or on the line of the `def` for the whole definition. The message then only names such a line, and only if a sample input wraps there. The mark also silences the notes on `setWidth` and on an argument minus a written number. Mark single lines where you can. A mark on the `def` also hides the details of a wrap that you did not mean.

The note is a help and not a proof. If it finds nothing, numbers can still wrap on an input that the samples miss. The message shows at most three places of each definition, and result.json has all of them. Some wraps are not reported even if a sample meets them. Outside a comparison with `<`, `≤`, `>` or `≥` these are `x + 1` at the largest value and any other result that is right when you read the numbers as signed, or right when you read them as unsigned. In a comparison these are two common tests that use wrapping: `a + b < a`, and a range test with constants such as `x - 48 ≤ 9`. The check does not judge a comparison of `x - c` with a written number, if `c` is a written number too. The pass message names these places. For example, `balance - 100 ≥ 50` is true for a balance of 5, because the difference wraps. If you mean that at least 50 are left, write `balance ≥ 150`. The check also does not look at bits lost by a shift, by `setWidth`, by `BitVec.ofInt` or by a cast such as `(n : U8)`, at a power whose exponent is not a written number up to 64, at a negation by itself, at an operation written with `|>.`, at one passed on without all its arguments, such as `.add` or `BitVec.mul 3`, or at the arithmetic inside library functions other than `List.sum`. For `setWidth` to fewer bits, and for an argument minus a written number, the pass message has a note of its own. It shows at most three notes of each kind for a definition, and it finds only the usual spellings. If a number is signed in your program, such as a C `int`, use `signExtend 64` to make it longer, not `setWidth 64`. The pass message has a note on `setWidth` here only if your file shows that the number is signed. The samples are the same in every run, so running it again finds nothing new. For arrays of variable length the samples have at most 33 elements. What goes wrong only for a longer array, such as an 8-bit counter that wraps at 256, is not found. For `fixed N` the samples have N elements.

The pass message also names a comparison of a word with 0 that is always or never true, and, if a sample input reaches it, a subtraction on natural numbers that stops at 0 and a default for a missing array element. `wraps on purpose` does not silence these notes. Such a subtraction on natural numbers, directly in a comparison or in a definition that carries a proof, is not looked at. If the check does not compile with this note on subtraction, it runs without it for the whole file, and result.json then has `hint_b` false. If you change a comparison because of such a note and the tool then refuses, the program does not compute the test that you meant, or the tool can't show it. The earlier pass was about the other meaning.

Do not give a helper definition the name of a library definition. If you define your own `max` in `namespace Demo`, then `max` in your model means yours, but a reader takes it for the library's. The tool refuses this and names the definition. Choose another name. The model itself may have such a name. The tool also refuses a helper that you add directly to a library's namespace, such as your own `BitVec.umin`. It accepts one in a namespace of yours that repeats the library's name, such as `Bank.BitVec.umin`. Inside `namespace Bank` you can write it as `BitVec.umin`, and a reader may take it for a library definition. So do not repeat library names in your own namespaces.

### Compiler flags
These flags stop compilers from replacing many loops by library calls or vector instructions. For clang and rustc they also stop much of the unrolling. They do not stop every change of a loop. With them, the tool can read many loops that it refuses otherwise, but that is not a pass yet: Lean must still prove your model. The certificate covers the build with these flags and no other. So build the program that you ship with these flags, and check that file. The same code in another file or at another address is not covered. Code built with these flags is often slower.

Try both. If your function is refused at plain `-O2`, compile it with the flags. If it is refused with the flags, try plain `-O2` too: a short loop with a fixed number of rounds, such as the 8 rounds of a crc, can sometimes be read only when the compiler unrolls it.
```
gcc:   -O2 -fno-tree-loop-distribute-patterns -fno-tree-vectorize
clang: -O2 -fno-vectorize -fno-slp-vectorize -fno-unroll-loops -mllvm -disable-loop-idiom-all
rustc: -C opt-level=2 -C no-vectorize-loops -C no-vectorize-slp -C llvm-args=-unroll-runtime=false
       -C llvm-args=-disable-loop-idiom-all -C llvm-args=-disable-lsr
```
Tested with gcc 13.3, clang 23.1 and rustc 1.99.1. With cargo, put the rustc flags after `-C opt-level=2` into `RUSTFLAGS`, and set `opt-level = 2` in the profile. Avoid `-flto` with clang: it can make vector code again when it links.

These flags don't make the program static. With gcc or clang, also link it with `-static -no-pie`. In every case, check with `readelf -lh` that the type is EXEC and that the program headers have no INTERP and no DYNAMIC entry.

`-disable-loop-idiom-all` is an internal option of LLVM. If your clang rejects it, use `-fno-builtin-memset -fno-builtin-memcpy -fno-builtin-memmove` instead of `-mllvm -disable-loop-idiom-all`. In Rust, leave out `-C llvm-args=-disable-loop-idiom-all`, keep the other flags, and write `#![no_builtins]` at the top of the crate.

If one function calls another in the same file, gcc may call a copy of it with other parameters, such as `area.isra.0`. Add all of `-fno-ipa-sra -fno-ipa-cp -fno-partial-inlining -fno-ipa-ra`. One of the first three alone can lead to a copy of another kind. With `-fno-ipa-ra`, gcc does not rely on registers that the called function happens to leave alone. For the rules on calls, see [Several functions and calls between them](#several-functions-and-calls-between-them).

In these cases the flags often do not help:
- Calls that your source asks for: `memset`, `memcpy`, `memmove`, `memcmp`, the copy of a large struct, many fields set to 0 in a row; in Rust `fill`, `copy_from_slice` and comparing slices, arrays or texts (`==`, `<`, `starts_with`). The tool can often read a loop of your own over an array whose length is an argument.
- A local array with a value at its declaration, such as `uint32_t h[256] = {0}`. Functions with a local array are not supported, except for the listing with two slots under [Stack frames](#stack-frames).
- A loop that looks for the zero at the end of a text. The tool can often read a search with a length: `while (i < n && s[i] != 0) i++;`.
- A loop over an array of fixed length, such as `[u64; 8]` or `[u64; 70]` in Rust. The tool can often read the same loop over a slice whose length is an argument.
- Counting the bits of a number: `__builtin_popcountll`, `count_ones`, and in gcc also a loop over `x &= x - 1`.
- Floating-point numbers, also if they are only copied.
- One loop with an `if` inside, which gcc can turn into two loops. In one test, `-fno-thread-jumps` in addition prevented that.

### Branch protection
Some Linux distributions, such as Ubuntu 24.04, build their libraries with branch protection. Such functions contain `paciasp`, `autiasp` or `bti`, and the tool refuses them. It then says, for example: `instruction 0 of room is paciasp, which the compiler adds for branch protection. The tool gives no pass for a function with it, because the theorem about interrupted runs does not cover it yet.` So the tool can't prove a library as your system ships it if its functions contain these instructions.

If you can build the library yourself, gcc and clang leave these instructions out with `-mbranch-protection=none`. That is another program. The proof holds for it, and the library on your system stays unproved. You also give up what these instructions are for: they make it harder to take over a program through a changed return address or jump.

For a proof by hand, `tools/open_door/paths.py` writes the step proofs of these three instructions. It reads programs with fixed addresses. Programs and shared libraries that Linux loads at any address it reads only for functions that use nothing but their arguments, the memory that these point to, their own stack, constant tables or texts that you name, and called functions of the same file that you name with `--callee`, see [Any address](by-hand/any-address.md). Such a proof covers runs without interruption only. For `paciasp` and `autiasp` it needs two more conditions. The tool does not check them, so name them in your letter:

- The chip signs with the method QARMA3, not with QARMA5 or a method of its maker, and neither the system nor the firmware stops these instructions.
- The return address is an ordinary one: all bits above the address space of the program are 0.

The function's own instructions leave the signing key alone. That is no condition: the step proofs show it for each instruction. While the function runs without interruption, nothing else on this processor can change the key. The example [room](by-hand/examples/room) shows a whole proof.

Such a proof can show that the function returns to its caller. It does not show that the protection protects: a changed return address is not always caught, and what happens after a failed check depends on the chip. With 48-bit addresses the signature has 7 bits on Linux. (A kernel that does not ignore the top byte would give it 15.) An older signed address with the same key and the same stack pointer passes, too.

### Loops that run a pointer up to an end pointer

A loop of the form `while (p < end) { ... *p++ ... }` is accepted for reductions over a read-only array and for
element-by-element writes. Declare the end with `endAt`. `endAt` is available for one array without a source. A search may have a second array, see [Searches that stop early](#searches-that-stop-early). A reduction that also takes scalar arguments needs `length`. The comparison may be written either way round:
`CMP p, end` with `B.LO` or `B.HS`, as clang and rustc emit it, or `CMP end, p` with `B.HI` or `B.LS`, as GCC 13
emits it at `-O1` and `-O2`. A closing `B.NE` is also accepted. The entry guard and the loop's closing test may each use either form, and the pointer
that is read may be a copy of the argument register.

The checker requires both of the following.

- The comparison is a 64-bit comparison of two registers: the advancing pointer and the unchanged end.
- The pointer advances by exactly the element size, once per element.

The certificate assumes that the end is the start plus a whole number of elements, and that it is at most 2^55. Your caller must ensure this. The checker cannot test it.

It rejects a 32-bit or immediate comparison of the pointers, a step different from the element size, an end pointer
that changes in the loop, the signed conditions `LT`, `GE`, `GT` and `LE` on pointers, and `CMP length, index` with
`B.HI` or `B.LS` in a loop that counts an index. For an index, use `CMP index, length` with `B.LO` or `B.HS`.
A countdown loop that compares the old count, `CMP count, #1` with `B.HI`, and has a separate `SUB count, count, #1`, is a different form and is unaffected. After `SUBS count, count, #1` only `B.NE` or `B.EQ` is accepted.

## Fixed read-only tables

Use `roTable` for straight-line lookups in a caller-supplied list. The number
after `fixed` is a positive element count and takes no register. Put all tables first,
followed by scalar arguments. The model receives them in that order. Give
each input a distinct register in X0 through X7. Return a word or the low
32 bits in X0.

The tables' contents are inputs of the model. The claim holds for any contents
and does not say that a table holds particular values.

A 64-bit table read at least once and only by unsigned immediate-offset `LDR X` instructions
may start at any byte address. Other tables require natural element alignment.
Each table ends at or below 2^55. The caller supplies readable normal memory
for the full table.
Tables may overlap if the values agree on shared bytes.

Before starting Lean, the checker reports how many bytes it will check and
how many 4 KiB pages it will use for the concrete witness. For example, a
4,097-byte table needs two pages. The witness packs tables in one contiguous
region below 2^48, clear of the code and return address. When space permits,
it places a byte-aligned 64-bit table so the first word crosses a 16-byte boundary. The byte count excludes padding between tables. The page count
includes it. If no such region fits, generation stops. This placement applies
only to the witness. The certificate uses the caller's readable spans above.

### Hex digit

Suppose the assembly masks X0 with 15, loads one byte from X1 at that index, and returns the zero-extended byte in X0. For an ELF symbol named `hex_digit`, use this author file.

```lean
abbrev U := BitVec 64
abbrev U8 := BitVec 8
layout Demo from image using AAPCS64

def hexDigit (t : List U8) (x : U) : U :=
  (t[(x &&& 15#64).toNat]?.getD 0).setWidth 64

certify Demo.hex_digit (t : roTable U8 @ x1 fixed 16) (x : U @ x0)
  returns x0 frame 0 keeps abi
  models hexDigit
```

For the ASCII bytes of `0123456789ABCDEF`, input `0x2a` reads entry 10 and returns `0x41`. The certificate covers every supplied list of length 16. To guarantee ASCII output, the caller must provide those bytes.

The value proof reduces to the following equality, shown here with the length and index proofs made explicit.

```lean
example (t : List U8) (x : U) (len : t.length = 16) :
    (t[(x &&& 15#64).toNat]'(by
      rw [len]
      exact CertiFFI.Card.Entry.CallSafety.Table.mask_lt _ _ (by decide))).setWidth 64 =
    hexDigit t x := by
  have hi : (x &&& 15#64).toNat < t.length := by
    rw [len]
    exact CertiFFI.Card.Entry.CallSafety.Table.mask_lt _ _ (by decide)
  simp only [hexDigit, List.getElem?_eq_getElem hi, Option.getD_some]
```

The optional lookup makes the model total on shorter lists. The generated lookup uses `t[i]` with a proof that `i < t.length`. The fallback is unreachable. A mask of 31 with a 16-element table fails the bound check even if the model uses a fallback.

### Byte classification

A byte already has a strict upper bound of 256. The model can express that bound with a dependent conditional. Here X0 supplies the low eight bits of the index.

```lean
abbrev U := BitVec 64
abbrev U8 := BitVec 8
layout Demo from image using AAPCS64

def byteClass (t : List U8) (x : U8) : U :=
  if h : x.toNat < t.length then t[x.toNat].setWidth 64 else 0

certify Demo.classify (t : roTable U8 @ x1 fixed 256) (x : U8 @ x0)
  returns x0 frame 0 keeps abi
  models byteClass
```

The instructions must also establish the index bound. For example, masking X0 by 255 discards all untrusted upper bits. A full-register load index taken straight from X0 can exceed 255 even when the scalar declaration uses U8.

### Reading from two regions

For a little-endian word in X0's input region and a byte table at X1, the first load supplies the index for the second. With source word `0x0102` and entry 2 equal to 7, the result is `0x0105`.

```lean
abbrev U := BitVec 64
abbrev U8 := BitVec 8
layout Demo from image using AAPCS64

def combine (src : List U) (t : List U8) : U :=
  let x := src[0]?.getD 0
  x ^^^ (t[(x &&& 255#64).toNat]?.getD 0).setWidth 64

certify Demo.combine (src : roTable U @ x0 fixed 1) (t : roTable U8 @ x1 fixed 256)
  returns x0 frame 0 keeps abi
  models combine
```

The concrete witness constructs both lists from one memory image. It checks each full range and applies the certificate to that initial state.

### A table of 32-bit words

A 256-entry table of 32-bit words occupies 1,024 bytes. Mask the index to
eight bits and scale it by four in the load. The model uses the element
index directly. For input `0x1ff`, entry 255 occupies bytes 1020 through 1023.

```lean
abbrev U := BitVec 64
abbrev U32 := BitVec 32
layout Demo from image using AAPCS64

def lookupWord (t : List U32) (x : U) : U :=
  (t[(x &&& 255#64).toNat]?.getD 0).setWidth 64

certify Demo.lookup32 (t : roTable U32 @ x1 fixed 256) (x : U @ x0)
  returns x0 frame 0 keeps abi
  models lookupWord
```

## Read-only arrays of records

Declare the row stride and field offsets in bytes. The layout gives the model a row type with named projections. For example, this model sums the signed amounts of transactions with a matching account number, wrapping at 64 bits.

```lean
layout Demo from image using AAPCS64
  record Transaction stride 16 [account : U32 @ 0, amount : I64 @ 8]

def balance (xs : List Transaction) (k : BitVec 32) : BitVec 64 :=
  xs.foldl (fun acc d => if d.account == k then acc + d.amount else acc) 0

certify Demo.balanceFor (rows : roArray Transaction @ x0 length x1)
  (k : U32 @ x2) returns x0 frame 0 keeps abi models balance
```

Use distinct argument registers in X0 through X7 for the pointer, count and selector. The function must return a word in X0. The supported loop compares a 32-bit field for equality with the low 32 bits of the selector and folds a single accumulator. The comparison controls which fields the code reads and how many instructions it executes. Pass one tries to prove the entire fold equal to your model. On pass two you can prove the equality for arbitrary rows and selector after `models balance by`.

List distinct fields in increasing offset order. Each field must fit in its row without overlap. Use U8, U16, U32, U64 or the signed forms I8, I16, I32, I64. Each field exposes its bits as a `BitVec` of that width. For a signed amount the high bit is the sign bit. The name `I64` does not make `<` signed. For a signed field write `t.amount.toInt < 0`. `t.amount < 0` is never true. Use `signExtend` for signed widening and `setWidth` for unsigned widening. If the code widens a signed field as part of the load, for example with `LDRSW`, the tool refuses it. The signedness in the header identifies the representation. It does not insert conversions into your arithmetic.

Every offset and the stride must be multiples of the corresponding field size. Padding is allowed. Concrete examples use a row of at most 4096 bytes. The checker compares each named projection and each generated byte-offset projection with the field's position in the declaration, even when two fields have the same width.

## Structs behind pointers, read only

Use `roStruct` for a function that gets the address of a struct, reads fields and returns one number. Branches are fine. Loops, calls and a stack frame are not supported. For a function that writes a struct see [Functions that write one struct](#functions-that-write-one-struct). That form is not fully reviewed: its result is `PROVISIONAL`, not `PASS`. We have tested the read-only form with small functions only: in C, compiled with gcc and clang, and five in Rust, compiled with `rustc -C opt-level=2`. With gcc -O2 these passed, among others: the sum of two array elements, a test whether a point `x`, `y` lies in a rectangle (four conditions, compiled to branches), the sum over three pointers that may each be NULL, and a function on a struct with 64 fields and 65536 bytes. One function that rounds up to a multiple of 4 passed in pass 2 with a short proof. The Rust functions return a field behind an `Option<&Token>`, multiply the difference of two fields by a number, add a field of two `Option<&Token>`, test whether a point lies in a rectangle (four conditions joined by `&&`), and the same for a box (six conditions). A larger function can still be too much for the tool, for example one Rust function with eight conditions joined by `&&`, see [If it is refused](#if-it-is-refused). The Rust run with six conditions took 8 minutes on our GB10, the other four took 2 to 4 minutes each. They used about 8 GB of memory, so use a computer with more than 8 GB.

**1. The function.** Save this as `token.c` in your input directory and build it there, on an AArch64 Linux machine.

```c
#include <stdint.h>

typedef struct { uint8_t kind; uint32_t len; uint64_t pos; uint16_t line; } Token;

uint32_t token_len(const Token *t) { return t ? t->len : 0; }
int main(void) { return 0; }
```

```sh
gcc -O2 -static -no-pie -o token.elf token.c
```

The same function in Rust, as `token.rs`:

```rust
#[repr(C)]
pub struct Token { kind: u8, len: u32, pos: u64, line: u16 }

#[no_mangle]
#[inline(never)]
pub extern "C" fn token_len(t: Option<&Token>) -> u32 {
    match t { Some(t) => t.len, None => 0 }
}

fn main() {
    use std::mem::{offset_of, size_of};
    println!("size {}, kind {}, len {}, pos {}, line {}", size_of::<Token>(),
        offset_of!(Token, kind), offset_of!(Token, len), offset_of!(Token, pos), offset_of!(Token, line));
    println!("{}", token_len(Some(&Token { kind: 1, len: 5, pos: 0, line: 1 })));
}
```

```sh
rustc -C opt-level=2 -C target-feature=+crt-static -C relocation-model=static -o token.elf token.rs
```

Without `relocation-model=static` the tool refuses the file with `expected linked AArch64 executable`. Warnings of the linker about `getaddrinfo` and `getpwuid_r` do no harm here. `#[no_mangle]` keeps the name of the function, and `#[inline(never)]` keeps the compiler from copying it into its callers. In edition 2024 write `#[unsafe(no_mangle)]`. `main` must call the function and use the result, for example print it. Otherwise the finished program may not contain the function. Write `extern "C"`: only then does Rust promise the calling convention that `using AAPCS64` names. Without it the tool checks the same instructions, but Rust may pass the arguments in another way after the next build.

**2. The layout.** The tool needs the size of the struct and the place of each field, in bytes. Clang prints them near the top of its output, if the file uses the struct:

```sh
clang --target=aarch64-linux-gnu -Xclang -fdump-record-layouts -c -o /dev/null token.c
```

```text
         0 | Token
         0 |   uint8_t kind
         4 |   uint32_t len
         8 |   uint64_t pos
        16 |   uint16_t line
           | [sizeof=24, align=8]
```

If you have gcc and gdb but no clang, compile with `-g` and ask gdb. In each line the first number is the place of the field, the second its size. The total size stands at the end:

```sh
gcc -g -c -o token.o token.c
gdb -batch -ex "ptype /o Token" token.o
```

For bit fields use the test under [Bit fields](#bit-fields).

In Rust, put `#[repr(C)]` on the struct and print `size_of` and `offset_of!`, as `main` does above.

**3. The author file.** Save this as `TokenLen.lean`. The first line is the [request](#the-request), in the words of the person who asked. If the function is your own idea, put the line `--| The author's own idea:` before it. The `struct` line repeats the layout. `tokenLen` is the model: it says what the function must return. `BitVec 32` is a number of 32 bits.

```lean
--| Give me the length of the token. If there is no token (NULL), the answer is 0.
layout Demo from image using AAPCS64
  struct Token size 24 [kind : U8 @ 0, len : U32 @ 4, pos : U64 @ 8, line : U16 @ 16]
def tokenLen : Option Token → BitVec 32
  | some t => t.len
  | none => 0
certify Demo.token_len (t : roStruct Token @ x0 or null) returns U32 @ x0 frame 0 keeps abi models tokenLen
```

`frame 0` means that the function uses no stack memory. `keeps abi` means that it gives back the registers that its caller relies on.

`or null` means that the caller may pass NULL. The model then has two cases: `some t` for a struct and `none` for NULL. Without `or null` the model gets the struct itself: `def len (t : Token) : BitVec 32 := t.len`. In Rust, write `or null` for an `Option<&Token>`, where `None` is NULL, and leave it out for a `&Token`.

**4. The check.** Run it in the root of the CertiFFI checkout. `FROZEN` is the full commit hash of the checkout, `D` the absolute path of your input directory.

```sh
PYTHONPATH=tools python3 -B -m walk_gen.safety.matrix \
  --head "$FROZEN" --elf "$D/token.elf" --author "$D/TokenLen.lean" \
  --out "$D/token-pass1" --pass 1
```

**5. What comes out.** The first line of the message is the result. For a pass it is `PASS  Demo.token_len.certified`. If the file has several certify lines, the message begins with one such line for each of them. If one of the functions fails, there is no `PASS` line at all, also not for the others. For a function that writes a struct the first line can be `PROVISIONAL  …` instead, which is not a pass (see [Functions that write one struct](#functions-that-write-one-struct)). Every other first line means that the tool certified nothing. The message also says which pointers the caller may pass. This is not the full list of conditions, see [What a pass means and assumes](#what-a-pass-means-and-assumes).

```text
In the run that this pass describes, the function loads data only from inside the structs that the certify line declares. This is about its load instructions, not about how the processor reads the code and the page tables.
Layout used, from the `struct` line in your author file, not from your source. The numbers are bytes:
  Token, size 24, alignment 8: kind 0, len 4-7, pos 8-15, line 16-17. In no field: 1-3, 18-23.
A byte is in no field if the `struct` line names no field for it. If a byte is in no field of any struct of the call, its value does not change the part of the result that this pass checks.
NOTE  In the generated proof no load reads t.kind, t.pos or t.line. The certificate itself says only that all loads stay inside the struct.
LIMIT ON INSTRUCTIONS: at most 3 until the call returns. The return instruction is counted. In our model this holds for every run without interruption, if the call meets the CONDITIONS below. The limit can be higher than what the function needs. It counts instructions and is no limit on time or cycles.
- The caller must supply for t (x0): 0, or the address of 24 readable bytes of ordinary memory, a multiple of 8, ending at or below 2^55. All 24 bytes, also those that the function does not read. For any other address nothing is said. For 0 the model gets none, and nothing is read through the pointer.
```

**6. Compare the layout with your C or Rust type.** The pass uses the layout that you wrote. It does not compare it with your type. The tool notices a wrong `struct` line only if the instructions of the function contradict it. A wrong size, a wrong type of a field that is never read, or two fields with exchanged names can pass. For example, C has `int width; int height;` and your line has `height` first.

The message contains assertion lines for C and Rust that find these errors, but only if you compile them. Copy those for your language below the type in your source, and compile with the same compiler and flags. This makes a new ELF file. The lines add no instructions to your function, but the pass is about the file with the hash in the message. So run the tool once more on the new file if that is the one you will use. If C and Rust code share the type, for example if Rust calls your C function, compile both sets. The Rust type needs `#[repr(C)]`. Without it rustc may put the fields in another order than your source, and may change it with the next build. If the ELF file names rustc, the message has a WARNING about this. If you add `#[repr(C)]`, build again and run the tool on the new file. In C they need `#include <stddef.h>`. If your type has no typedef, put `typedef struct Token Token;` above them. If an assertion about a size, an offset or the alignment fails, the certificate is about another layout. Correct the `struct` line and run the tool again. In C, if only `field types` fails, a field is not an integer in your source, such as a `double`. The certificate then speaks about its raw bits. If a name is unknown to the compiler, replace it by the name that your source gives to the same field. For bit fields see [Bit fields](#bit-fields). A successful compile says nothing about an ELF file that was built from another source or with other flags. If you change the source or build again, run the tool again on the new file.

The assertion lines do not find exchanged names in quotes, as in `height "width" : I32 @ 0`, a wrong sign such as I32 for U32, or a field that you left out. In Rust they also accept a field that is not an integer, and for a float the certificate speaks about the raw bits. They also do not look at the parameters of your function: if the certify line says `Rect` and the function takes a `Box` with the same layout, the tool does not notice it, and the names in the model can mean other fields. Check these yourself.

### Writing the `struct` line and the `certify` line

- **Struct name:** The name in your source, without the word `struct`: for `struct packet` write `struct packet size 16 [...]` and `roStruct packet`. Declare only structs that the certify line uses. The tool refuses others.
- **Fields:** U8, U16, U32, U64, I8, I16, I32, I64, or an array such as `bin : U32[8] @ 8`, read in the model as `h.bin[0]`. List them by offset. Each offset is a multiple of the field's size, for an array of the size of one element. So a field of a packed struct that lies at another offset is not supported. You may leave out fields that the code does not read. A field that the code reads must not lie too far into the struct: a U32 or I32 can start at byte 16380 at most, a U64 at 32760, 16 bits at 8190, 8 bits at 4095. Beyond that the tool refuses the function. For a pointer write U64. For a `bool` write U8. The model must then agree with the code for all 256 values.
- **Other names:** For a field of an inner struct, or if Lean uses the name itself, choose a name and put the one of your source in quotes: `fromX "from.x" : I32 @ 0`. Lean uses these itself: `end`, `from`, `match`, `open`, `prefix`, `show`, `then`, `where` and some more. The tool then refuses the line and proposes another name. Names such as `left`, `right`, `type`, `size`, `next` and `data` are fine.
- **Alignment:** It is the largest alignment of any member, also of one that you left out. An array counts as its element. The tool takes this number from the fields that you list. If your compiler prints another number, write it: `struct Block size 32 align 16 [...]`.
- **Arguments:** At most eight, in X0 to X7. Structs come first, then numbers, also in the model: `(r : roStruct Rect @ x1) (x : U32 @ x0)`. Give the model its structs in the order of the certify line. At most three may have `or null`. Two pointers may point to the same struct. The file has one `certify` line.
- **Number arguments:** A number argument of 32 bits is the low 32 bits of its register. The other bits of the register may hold anything. An `int32_t` fits, too. The model says whether these bits are read as signed or unsigned. The same holds for 8 and 16 bits. A number argument of 64 bits is its whole register.
- **Result:** For an `int` or another 32-bit number write `returns U32 @ x0`. `returns I32` is refused: the bits are the same, and the model says what they mean. For 8 or 16 bits write U8 or U16. For a 64-bit result or a pointer write `returns x0`.
- **Frame:** Always write `frame 0`. You need not look at the machine code. If the function uses the stack, the tool refuses it, for example with the words `needs an ordinary base and data register`. Another compiler or `-O2` may help.
- **Signed fields:** An I32 is a `BitVec 32`. `<` compares it as unsigned. For signed numbers write `x.slt y`, see [Comparisons](#comparisons).

Here the caller may pass NULL for `q`, but not for `r`: `int width_from(const Rect *r, const Rect *q) { return q ? q->right - r->left : 0; }`

```lean
layout Demo from image using AAPCS64
  struct Rect size 16 [left : I32 @ 0, top : I32 @ 4, right : I32 @ 8, bottom : I32 @ 12]
def widthFrom : Rect → Option Rect → BitVec 32
  | r, some q => q.right - r.left
  | _, none => 0
certify Demo.width_from (r : roStruct Rect @ x0) (q : roStruct Rect @ x1 or null) returns U32 @ x0 frame 0 keeps abi models widthFrom
```

### Bit fields

An assertion line cannot name a bit field. Declare the bytes that hold bit fields as one number field, and write the shift and the mask in the model. Example: for `typedef struct { unsigned kind : 3; unsigned flag : 1; unsigned len : 28; } Block;` write `struct Block size 4 [bits : U32 @ 0]`. In the model, `len` is `b.bits >>> 4`, `flag` is `(b.bits >>> 3) &&& 1` and `kind` is `b.bits &&& 7`. The compiler may load only some of these bytes. The tool accepts that, if they all belong to this field. It may also load these bytes together with fields next to them. If the tool refuses that, declare one wider number field over all of these bytes, and write the shifts and masks for all of them in the model. The wider field must not be larger than the alignment of the struct in your source. Otherwise the certificate asks for addresses that your callers need not supply, and the assertion on the alignment fails. If you write the smaller alignment with `align`, the tool refuses the load. So this does not help if the code loads 8 bytes at once from a struct with alignment 4. Then try `-O1` or another compiler. With a wider field, a right model may need a proof in pass 2.

In the assertion lines, delete every comparison that names `bits`. If an assertion is then empty, delete it, too. Keep the comparisons for the size and the alignment of the struct and for the other fields.

The compiler decides which bits belong to which bit field, and nothing in the message checks your choice. If your choice is wrong, the pass is about a field that your C code does not have. So test it with the same compiler and flags. Fill a struct with zeros, set one bit field to all ones and print `bits` as a number:

```c
#include <stdio.h>
#include <string.h>
typedef struct { unsigned kind : 3; unsigned flag : 1; unsigned len : 28; } Block;
int main(void) {
  Block b;
  unsigned bits;
  memset(&b, 0, sizeof b);
  b.len = -1;
  memcpy(&bits, &b, sizeof bits);
  printf("%08x\n", bits);
}
```

With gcc and with clang for AArch64 Linux this printed `fffffff0`: `len` is the upper 28 bits. Do this for each bit field that the model uses. If the bit fields do not start at byte 0 of the struct, copy from their offset: `memcpy(&bits, (char *)&b + OFFSET, sizeof bits);`

### If it is refused

Many refusals start with `Refused:` and the function. Then comes the address of the instruction and the reason. If the code and the model differ, the message can also start with `NOT PASSED.`, then `Value goal for pass 2.`, and show an equation after `⊢`. Then check the model and the offsets first. The tool can't tell a wrong model from a right one that needs a proof. If the message starts with `Tool limit or unsupported input`, the tool usually does not know an instruction or a form of code that the compiler chose. This alone does not mean that your model or your layout is wrong. Another compiler or `-O1` may give code that the tool can read. That does not help with a field at an odd place in a packed struct: such a field is not supported.

What to do about some of the messages:

| The message says | What to do |
| --- | --- |
| `the code tests whether t is 0, but the certify line does not allow 0` | Add `or null` and handle `none` in the model. |
| `t can be 0 here, and the code loads from it` | The code does not test for NULL. Remove `or null` if the caller must not pass 0. Otherwise the function has a bug. |
| `in no field of Token` | Declare the missing field. If those bytes are padding, the compiler loads more than your source names. Try another compiler or `-O1`. |
| `but Token has only 24 bytes` | Check the size. If it is right, the code reads outside the struct. Do not make the size larger to get a pass. |
| `the code writes` | This form is only for functions that read. If the function writes one struct, see [Functions that write one struct](#functions-that-write-one-struct). The result there is `PROVISIONAL`, not `PASS`. |
| `the address comes from field` | The function follows a pointer stored in the struct. If you can, pass the inner struct as an argument of its own. |
| `extends its sign` | The code widens a signed field. Try to return the narrow value and widen it in the caller. |
| `one register receives bytes` | The compiler loads several fields at once. In Rust, `==` on a struct often does this. gcc can also join comparisons of single fields. Declare one wider number field over these bytes, as described above for bit fields, if it is not larger than the alignment of the struct. Or try `-O1` or another compiler. A 16-bit number at an odd place in a packed struct is not supported: if you declare its two bytes as fields, you get this message. If you can, read the number in the caller and pass the value. |
| `Only fixed places in a struct are supported` | An index such as `h->bin[i]` is computed. No way around it yet. |
| `the compiler first selects one of the pointers` | clang does this for `q ? q->right : r->right` and then loads through the selected pointer. Try gcc: it used a branch here, and the tool took that. Writing the C with `if` did not help with clang. |
| `the code compares the addresses` | If `a == b` is only a shortcut before comparing the fields, you can remove it. |
| `a condition is read after two different comparisons meet` | gcc -O2 can do this, for example if a function compares two times, first the seconds and then the nanoseconds. Try `-O1` or another compiler. |
| `unsupported or ambiguous walker form` | The tool does not know this instruction. An example is `LDAR`, which compilers use to read an atomic field with acquire order. Such a field is not supported. If you can, read it in the caller and pass the value. For other instructions, try `-O1` or another compiler. |

If the message says `Tool limit or tool fault in Gen.Image` and that the proof `ran out of its budget`, this does not mean that your types or your model are wrong. Look for many conditions joined by `&&`. A compiler can test them one after another without a branch, in a chain of CCMP instructions, and a long chain is too much for the tool. The budget grows with the length of the function, but the work grows faster. Example: `rustc -C opt-level=2` made one chain of `x >= r.left && x < r.right && y >= r.top && y < r.bottom`, and that Rust function passed. So did one with six such conditions. With eight, the generated proof ran out of its budget after 12 minutes. For the C function with the four conditions gcc -O2 used branches instead. So another compiler can help. We know of no way around it for Rust yet.

If the message shows a line with `⊢` instead, this is what Lean could not prove: the model and the code differ, or the tool cannot show that they agree. Check the model and the offsets first. Then see [When a value goal remains](#when-a-value-goal-remains). This can happen even if the model and the code agree, for example if the model rounds a field with a division and the code clears its low bits with a mask. Then it needs a proof in pass 2. See the [struct example](#struct-example).

### What a pass does not say

The message lists these limits, among others:

```text
Pointer fields are numbers here. Nothing is said about the memory that they point to.
A register has no sign. If the caller reads x0 as signed, compare the model with the signed value.
- No other thread, other process, signal handler or device changes memory that the function reads or writes, or any other byte of its arrays, structs and tables. If another thread or process writes this memory before or after the call, it must be handed over properly, for example with a lock.
```

**Interrupted calls.** What the certificate says holds for every run [without interruption](#what-a-pass-means-and-assumes). For calls that Linux interrupts, a pass has a second theorem if the tool can prove one. It has [its own conditions](#interrupted-runs).

**Memory.** The call itself leaves every byte that the program can read as it was before. Only others can change memory that the call does not use.

**Interrupted runs have more conditions.** The certificate covers only calls without an interrupt, a page fault or a signal, and on Linux an interrupt can come at any time. If the pass has a second theorem, it covers interrupts and page faults, and also a blocked signal that arrives during the call and only waits. It doesn't cover a signal handler that runs on the thread that makes the call. It holds only under [its own conditions](#interrupted-runs).

**Not for inlined copies.** Compilers often inline a small function like this one. A copy of the function elsewhere is not covered, for example where the compiler has inlined it into a caller or made a variant of its own.

All conditions under [What a pass means and assumes](#what-a-pass-means-and-assumes) apply as well. For example, programs inside a virtual machine are not covered.

## Functions that write one struct

Use `rwStruct` for a function that gets the address of one struct and changes its fields. The struct may be any argument in X0 to X7. The function may read fields, take numbers as further arguments and return a number. Branches are fine. Loops, calls, a stack frame and a second struct pointer, also a read-only one, are not supported. Read [Structs behind pointers, read only](#structs-behind-pointers-read-only) first: the build, the layout, the `struct` line and the assertion lines work as there, with two differences. A 64-bit result is written `returns U64 @ x0`, not `returns x0`. And if a field has its source name in quotes, the assertion lines use your own name for it. Put the name of your source there before you compile them.

**The result of this form is not a pass.** If the proof succeeds, the message begins with `PROVISIONAL`, not with `PASS`, and the tool ends with exit code 3, not 0. If the tool's check works as intended, Lean checks the proof, as it does for a pass. But the form is new, and its check is not fully reviewed. Until it is, the tool calls no result of it a pass. Three parts of the check have been examined only by their author: how it reads your author file, how it treats two files that the tool writes itself, and the part that runs the steps of the check one after the other. A fault there could make the result speak about another claim or another model than the ones in your file, or let a result through whose proof was not checked in full. So compare the claim and the model in the message with your author file. That finds some such faults, not all. One other reader has examined the claim and its rules in the library. In the tool, this reader has examined most of the parts that write the proof, and those that look for the example call and write the message. The rest of the tool's code for this form has been examined only in part. No version of the tool will say `PASS` for this form before a person has read the parts that only their author has examined so far. That reading is needed. It may not be all that is needed.

**What to do with the result.** What Lean has checked is the same kind of claim as for a pass. What is missing is the full review of the tool around it, and nothing that you do replaces that. Compare four things yourself: the claim and the model with your author file, the model with what the function should do, the `struct` line with your type, and the conditions in the message with your callers. Where only a pass counts, for example in an automatic test, do not count exit code 3 as success. Tell others that the result is provisional.

For a call that meets the conditions and is not interrupted, a provisional result says two things about memory at the return:

- **What is written.** Every field in the `struct` line has the value that your model gives. This includes the fields that the model leaves alone: they have their old value.
- **What stays.** The call itself changes no other byte that the program can read. This includes the padding of the struct and everything outside it, except an array that the certify line names (see [If a field points to an array](#if-a-field-points-to-an-array)).

**1. The function.** This C function takes one from a quota. If the limit is reached, it counts the refusal. Save it as `quota.c` and build it with `gcc -O2 -static -no-pie -o quota.elf quota.c`.

```c
#include <stdint.h>

typedef struct { uint32_t used; uint32_t limit; uint64_t refused; } Quota;

int quota_take(Quota *q) {
  if (q->used >= q->limit) { q->refused++; return 0; }
  q->used++;
  return 1;
}
int main(void) { return 0; }
```

**2. The author file.** Save this as `QuotaTake.lean`.

```lean
--| Take one from the quota and return 1. If the limit is reached, count the refusal and return 0.
layout Demo from image using AAPCS64
  struct Quota size 16 [used : U32 @ 0, limit : U32 @ 4, refused : U64 @ 8]
def quotaTake (q : Quota) : BitVec 32 × Quota :=
  if q.limit ≤ q.used then (0, q.with_refused (q.refused + 1))
  else (1, q.with_used (q.used + 1))
certify Demo.quota_take (q : rwStruct Quota @ x0) returns U32 @ x0 frame 0 keeps abi models quotaTake
```

- **The new value of the struct.** `q.with_used v` is `q` with the value `v` in the field `used`. All other fields are as in `q`. The tool makes one such `with_` for each field of the `struct` line. For two fields write one behind the other: `(q.with_used 0).with_refused 0`. If nothing changes, the model gives `q` back.
- **Old and new values.** In the model, `q` is always the struct as it was at the call. C reads the new value after a store, Lean does not. For `q->used++; q->refused = q->used;` write `(q.with_used (q.used + 1)).with_refused ((q.used + 1).setWidth 64)`.
- **Arguments and return value.** The model gets its arguments in the order of the certify line. Number arguments are U8, U16, U32 or U64. For an `int32_t` write U32. If the function also returns a number, the model gives a pair: first the number, then the struct. Its type is `BitVec 32 × Quota`. In the certify line write `returns U32 @ x0`, or U8, U16 or U64. A C `int` is U32 here, because a register has no sign. For a function without a result write `returns void`. The model then gives only the struct: `def f (q : Quota) : Quota := ...`. The tool then checks no result. If your function returns an error code, declare it.
- **Numbers wrap.** `q.used + 1` has 32 bits, as in the code. After 4294967295 comes 0, in the model and in the program. The message does not warn you about this.

**3. The check.** Run it as in [step 4 of the read-only form](#structs-behind-pointers-read-only), with `quota.elf` and `QuotaTake.lean`. This run took 109 seconds on one core of our GB10.

**4. What comes out.** If the proof succeeds, the message begins with `PROVISIONAL  Demo.quota_take.certified`, and the exit code is 3. The name still ends in `.certified`. That is the name of the theorem, not a verdict. Code 1 means refused or failed, code 2 wrong options. The message then shows your claim and your model. It also gives a limit on the number of instructions, and a part on interrupted calls. In two places it says:

```text
When a call that meets the conditions returns without an interruption, q holds what the model says. The call itself changes no other byte that the program can read, also not the bytes of q that are in no field. If a field of your type lies there, or behind the 16 bytes of the `struct` line, this check does not say whether the function should have set it.
...
- The caller must supply for q (x0): the address of 16 bytes that the program can read and write, of ordinary memory, a multiple of 8, ending at or below 2^55. Each byte must be readable by the program at one address only, apart from tagged forms, and hold no page-table entries. 0 is not allowed: for q = 0 nothing is said. For an address that does not meet these conditions nothing is said.
```

All 16 bytes must be writable, also the field `limit`, which this function only reads. At the end stand the assertion lines for C and Rust. Compile them with your source, see step 6 of the read-only form.

**The assertion lines do not find a field that you left out.** Compare the `struct` line with your type yourself, field by field. If a field is missing there, the message says that the function leaves its bytes alone. It does not tell you that a field lies there.

### NULL: a function that clears a flag

```c
typedef struct { uint64_t id; uint8_t active; uint32_t uses; } Session;

void session_close(Session *s) {
  if (!s) return;
  s->active = 0;
}
```

```lean
--| Mark the session as not active. If there is no session (NULL), do nothing.
layout Demo from image using AAPCS64
  struct Session size 16 [id : U64 @ 0, active : U8 @ 8, uses : U32 @ 12]
def sessionClose : Option Session → Option Session
  | none => none
  | some s => some (s.with_active 0)
certify Demo.session_close (s : rwStruct Session @ x0 or null) returns void frame 0 keeps abi models sessionClose
```

For a file of your own, add `#include <stdint.h>` and a `main` as in `quota.c`. With `or null` the model gets an `Option` and gives one back: `none` for NULL, `some` for a struct. It must give `none` for `none` and `some` for `some`, because a function cannot make a struct out of NULL. With a return value the type is `BitVec 32 × Option Session`, and the NULL case is, for example, `(0, none)`. For NULL the result says that the call changes no byte. Without `or null` it says nothing about calls with NULL. Bytes 9 to 11 are padding. The call does not change them. The message has a WARNING here: for `sessionClose` it shows only your own text, not how Lean reads it, because Lean rewrites a `match`. This is a limit of the tool. It does not mean that a fault was found in the model. Check the brackets in your text yourself.

### Rust: a statistic

```rust
#[repr(C)]
pub struct Stats { count: u32, last: u32, largest: u32 }

#[no_mangle]
#[inline(never)]
pub extern "C" fn stats_add(s: &mut Stats, x: u32) {
    s.count = s.count.wrapping_add(1);
    s.last = x;
    if x > s.largest { s.largest = x; }
}
```

```lean
--| Add x to the statistics: count it, and remember the last and the largest value.
layout Demo from image using AAPCS64
  struct Stats size 12 [count : U32 @ 0, last : U32 @ 4, largest : U32 @ 8]
def statsAdd (s : Stats) (x : BitVec 32) : Stats :=
  ((s.with_count (s.count + 1)).with_last x).with_largest
    (if s.largest < x then x else s.largest)
certify Demo.stats_add (s : rwStruct Stats @ x0) (x : U32 @ x1) returns void frame 0 keeps abi models statsAdd
```

`<` and `≤` compare without a sign, like `u32`, also for a field that you declare as I32. If your source compares signed numbers, such as C `int` or Rust `i32`, write `s.largest.slt x` for `<` and `s.largest.sle x` for `≤`. With a plain `<` the model says something else than the program if one number is negative and the other is not. Such a model is normally refused. Add a `main` that calls the function, and build as in the read-only form. A `&mut Stats` is never NULL. For an `Option<&mut Stats>` write `or null`.

### A condition on the call

If the function is right only for some calls, put the condition between the result and `frame 0`: `returns void requires (q.used.toNat ≤ q.limit.toNat) frame 0 keeps abi`. Put the whole condition in brackets. You can compare fields of type U8 to U64, number arguments and decimal constants. Write `.toNat` behind each field and argument. Only `≤`, `<` and `∧` are allowed: no `=`, `≥`, `∨` or `¬`, and no arithmetic. Fields of type I8 to I64 cannot be used here. Together with `or null` this is not supported yet. For calls that do not meet the condition the result says nothing: the function may then even write outside the struct. What the model says for such calls was not checked: in a branch that the condition excludes, it can be wrong, and nothing is said about it. Nobody checks your callers.

**A warning that you must not skip.** Take a function `clamp` with the line `if (r->hi < r->lo) r->hi = r->lo;` and the condition `requires (r.lo.toNat ≤ r.hi.toNat)`. The condition leaves only calls in which there is nothing to do. The tool looks for a call that meets the conditions and in which your model changes the struct. Here it finds none, and the message says:

```text
WARNING: The tool found no call in which `clamp` changes r. Perhaps there is one that it did not find. Check that your model really writes r: a model that never changes it may not be what was asked for. The condition behind `requires` can also exclude all calls in which something changes. Then a function that does nothing would get this result, too.
```

The warning can also come for a right model, because the search does not know every instruction. If the warning is missing, the tool found one such call, and Lean has checked it. That does not show that your condition is the right one.

### If a field points to an array

The function may also store single bytes in one array of bytes that a field points to. Take `typedef struct { uint8_t *data; size_t len; size_t cap; } Buf;` and `int buf_put(Buf *b, uint8_t c)` with the body `if (b->len == b->cap) return 0; b->data[b->len] = c; b->len++; return 1;`.

```lean
--| Append the byte c to the buffer and return 1. If the buffer is full, change nothing and return 0.
layout Demo from image using AAPCS64
  struct Buf size 24 [data : U64 @ 0, len : U64 @ 8, cap : U64 @ 16]
def bufPut (b : Buf) (d : List (BitVec 8)) (c : BitVec 8) : BitVec 32 × Buf × List (BitVec 8) :=
  if b.len = b.cap then (0, b, d) else (1, b.with_len (b.len + 1), d.set b.len.toNat c)
certify Demo.buf_put (b : rwStruct Buf @ x0) (d : rwArray U8 @ b.data length b.cap) (c : U8 @ x1) returns U32 @ x0 disjoint b d requires (b.len.toNat ≤ b.cap.toNat) frame 0 keeps abi models bufPut
```

In the model the array `d` is a list, and `d.set i c` is `d` with `c` at place `i`, counted from 0. The model gets the array after the struct and gives it back as the last part of its result. The result then also says that at the return `d` holds what the model says: here, if the buffer is not full, the byte at place `len` is `c`, and all others are as before. So a function that stores the byte at another place in `d` is refused. Everything outside the struct and `d` stays. **The result does not say that the memory is there.** The length comes from the field `cap`. If the array is shorter than `cap` says, the function may write past its end, and no message finds that. If `len` is above `cap`, this function also writes outside, so the condition behind `requires` is needed. `disjoint b d` must stand there: for calls in which the array and the struct overlap nothing is said. The place in the array (here `len`) must be a field or an argument, with the value that it had at the call. The address and the length of the array must be fields of the struct. Not supported: loads from the array, elements other than U8, a second array, and `or null` together with an array. The tool looks for an example call with exactly 3 elements in the array. So a condition that doesn't allow 3 elements, such as `(b.cap.toNat ≤ 2)`, is refused, although it can be right. The message then says that no call was found.

The place may be a 64-bit number, such as `size_t`, or an unsigned 32-bit number, such as a `uint32_t` field. A place of type `int` is refused if the compiler widens it with its sign in the store (`SXTW`).

### If a write is refused

| The message says | What to do |
| --- | --- |
| `the code tests whether s is NULL, but the header does not allow NULL` | Add `or null`, and take and give an `Option` in the model. |
| `also when s is NULL` | The code does not test for NULL before it uses the struct. Leave `or null` out if no caller passes NULL. Otherwise the function has a bug. |
| `is in no field of` | The code touches bytes that your `struct` line does not name. Declare the missing field. If the bytes are padding, declare them as a field of their own, and say in the model what it holds afterwards. Name this field `pad`, or `pad1`, `pad2` and so on. Then the assertion lines leave it out, because your type has no such field. |
| `has only 16 bytes` | Check the size. If it is right, the function writes or reads outside the struct. Do not make the size larger to get a result. |
| `only a part of the field`, `one register receives` | The code writes or loads a part of a field, or loads several fields at once. If your source has smaller fields there, declare those. Otherwise try `-O1` or another compiler. |
| `never writes q` | Use `roStruct`. |
| `2 struct pointers` | Pass the values from the second struct as numbers. |
| `copies memory through a vector register` | Compilers do this for two neighbouring fields. In C, `-mgeneral-regs-only` avoids it. |
| `also moves the register that holds the address`, `also moves the pointer q` | The compiler joined a load or store with a step of the pointer. Compilers do this often. Try `-O1` or another compiler, or name the fields directly (`q->used = 0`) instead of stepping a pointer through them. If the register is sp, see the next row. |
| `the function uses the stack (sp)` | The function keeps something on the stack. Without optimization (`-O0`) this is normal: use `-O2`. Otherwise try another compiler. A smaller function, or one with fewer variables, can help. |
| `takes the address of data in the program file` | The function uses a global variable, a constant table or a text. If it needs one value from there, let the caller read it and pass it as a number. |
| `calls g`, `calls another function` | Not supported, also not with a second certify line. If the called function is small and in the same file, put its code in place with `static inline` in C or `#[inline]` in Rust. A call of `memset` or `memcpy` can come from the compiler: assign the fields one by one. |
| `has a loop` | Not supported. If your source has none, the compiler made one, for example to clear memory. Try `-O1`. |
| `the code uses an unsigned division (udiv)`, `a signed division (sdiv)` | The function divides by a variable. Let the caller divide and pass the result as a number. A division by a constant in the source usually needs no such instruction with `-O2`. |
| `Lean could not prove that the program does what the model says` | Check the model, the offsets and the certify line first. Look for a `<` or `≤` between signed numbers, see `slt` above. It can also be a limit of the tool, see below. |
| `Lean did not finish the proof` | Most likely this is a limit of the tool. It is not a finding about your code. Write the model closer to the code, or try `-O1` or another compiler. If that does not help, report `Gen.Proof.log`. |

**The result is about the file that you checked.** If you change options or the compiler to get it, ship the build that you checked.

A proof of your own is not possible yet for a function that writes a struct: neither with `--pass 2`, nor with `by` behind the name of the model. If a right model stays open, write it closer to the code, for example with the same order of the calculations and the same widths. Compilers often calculate a byte in 32 bits. For `d->items[n] = v ^ 0x5a` on bytes, `v ^^^ 0x5a` stayed open. The check accepted it when the model calculated in 32 bits and kept the low 8, as the code does.

Also not supported:
- `woStruct`, for a struct that the function only fills. If the caller always passes bytes that can be read, write `rwStruct`. The model may ignore the old values.
- a struct above 1024 bytes, one with an array as a field, or a place in the struct that the code computes, such as `q->a[i]`
- a function that returns or stores the address of the struct, or compares it with another address: a model does not see addresses
- a signed field that the code widens, for example an `int32_t` that is added to an `int64_t`, and atomic instructions

### What a result on a write does not say

The limits of [the read-only form](#what-a-pass-does-not-say) and of [every pass](#what-a-pass-means-and-assumes) apply. In addition:

- **The order of the stores.** Memory is compared only at the return. The function may write the fields in any order, and it may write a field twice.
- **Other threads.** The result assumes that nobody else changes the struct, or an array of the certify line, during the call. It also does not say what another thread sees while the function runs. In `stats_add`, such a thread may find `count` new and `largest` old. Use a lock that the other thread takes too.
- **Calls that you left out.** Nothing is said for calls that `requires` excludes, for NULL without `or null`, or for an address that is not a multiple of the alignment.
- **Freed memory.** If the struct was freed, but its bytes can still be read and written, the tool treats it as valid.
- **Interrupted calls.** The theorem covers only calls without an interrupt, a page fault or a signal. If the tool can prove it, the result has a second theorem for interrupts, page faults and blocked signals that only wait, but not for signal handlers. It has [its own conditions](#interrupted-runs). If there is none, the message says so.

## Value-dependent loops

**If the tool refuses your loop, and the function takes only numbers and does not touch memory,** you can prove it yourself. Write the author file without a `loop` line, end it with `models m`, and run the tool with `--by-hand`. The tool then prints the questions that you have to prove. If Lean accepts your proof, you get a pass. See [the handbook](by-hand/README.md), chapter 2.

Use distinct registers X0 through X7 for every input, even a single argument.
An optional read-only array must come first. Its pointer and count each take
a register. Use `length` for the count. Return a word in X0.

The array must have 32-bit or 64-bit elements, read with `LDR W` or `LDR X` and a scaled register index (`[x0, x3, lsl #3]`). A load that moves the pointer, and instructions such as MUL or AND, are refused.

For supported instruction sequences the runner displays
the candidate initial values, guards, updates and returns recovered from
the ELF. Read this preview on both passes. A pass requires a proof for
every valid entry and a separate kernel check of the concrete witnesses.
Scalar loops run with zero and nonzero inputs. Array loops run on an empty list and a singleton.
With scalar arguments there are three runs in total. The two singleton runs
use the list `[7]` with the first scalar set to 7 and 8 respectively. Any unused high bits of narrow scalar inputs are arbitrary
in the general theorem.

Choose names for the carried values in setup order and check their initial values in the preview. The names bind natural numbers.
The original inputs keep their declared types. Write a proposition in
parentheses after `invariant` and a natural number after `decreases`. The
model is a definition in the author file, as for other headers.

```text
certify Demo.locate (xs : roArray U32 @ x0 length x1) (k : U32 @ x2)
  returns x0 frame 0 keeps abi
  loop (lo hi)
    invariant (search xs k lo hi = search xs k 0 xs.length)
    decreases (hi - lo)
  models answer
```

Here `search` returns a natural index from the interval comparisons on
any list. The model `answer xs k` converts `search xs k 0 xs.length` to
the 64-bit result. The array grant gives the length bound for this conversion. A theorem
relating this result to the first qualifying index would need an explicit
sortedness premise. The loop proof assumes no ordering of the input.

So this pass says only that the code returns what `search` returns. If `search` repeats a mistake of the code, it passes too. To know that the index is right for a sorted array, prove that about `search` in a theorem of your own, or write a model that says what you want instead of how the code does it. The pass message does not show your theorems.

For example, the preview for a two-way update could include these lines.

```text
loop (lo, hi) initially (0, xs.length)
m = lo + (hi - lo) / 2
if lo < hi ∧ xs[m] < k continue with (m + 1, hi)
if lo < hi ∧ k ≤ xs[m] continue with (lo, m)
if hi ≤ lo return lo
```

The tool's own lines look a little different: it writes the index out in each line and marks a failed test with `¬`.

Both new values use the old pair. The initial invariant is checked on
entry. Each continuation has a preservation goal and a strict decrease
goal. Each return, including a bypass, must agree with the model. A return
can occur at measure zero. The generator supplies the bounds and memory
proofs. Missing bindings or unproved reads are generator gaps.

A value loop may test a 64-bit register with `CBZ` or `CBNZ`. The 32-bit forms (`CBZ W0`, as compilers emit for a test of a 32-bit element) are refused.

**Signed tests.** A loop may test its values with the signed conditions `LT`, `GE`, `GT` and `LE`, in a branch or in a 64-bit `CSEL`/`CSINC`, after `CMP` of two registers or `CMP` with a constant. A 64-bit `CMP` may use carried values. A 32-bit `CMP` may use only elements of a 32-bit array, 32-bit scalar arguments and constants. A loop with a 32-bit counter, such as `int i` compared in a W register, is refused. The carried names still bind natural numbers. The preview prints a signed test as `lo <ₛ hi`, or `<ₛ32` at 32 bits. The goals state it as `(BitVec.ofNat 64 lo).toInt < (BitVec.ofNat 64 hi).toInt`, which compares the two numbers as two's-complement values and assumes nothing about their range. At 32 bits the goal uses `BitVec.ofNat 32`. In your proof, `simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat] at *` turns such a hypothesis into a form that `omega` decides. For an array element or a scalar argument, `simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at *` gives `x.toInt < k.toInt`. The branches `B.EQ` and `B.NE` after such a `CMP` are accepted too, so a counted loop such as `for (long i = 0; i < n; i++)` may end with an equality test. In a value loop, a bound that the program computes from the length before the loop and then keeps in a register, such as `n - 1`, is refused. A `SUBS` with a constant that also keeps its result, and comparisons of SP, are not accepted.

**What pass 1 proves.** You supply the model, the invariant and the measure. Pass 1 then tries to prove the obligations by unfolding the functions of your file. This closes loops whose invariant says that the function gives the same result from the current values as from the start, as in `Demo.locate` above. Write that function by direct recursion with `termination_by`, or as a call to a helper that takes a step bound as its last argument:

```lean
def search (xs : List U32) (k : U32) (lo hi : Nat) : Nat :=
  steps xs k lo hi (hi - lo)
```

The helper must take the bound as an unnamed last argument and match on it directly after its type: `... : Nat → Nat`, then the cases `| 0 =>` and `| fuel + 1 =>`. A helper with a named bound and `match fuel with` is not recognised. In the call, give the other arguments as plain names and put the bound in one pair of parentheses, with none inside. Pass 1 does not recognise other forms and leaves the obligation open.

If an obligation remains, first check the invariant and the measure, then prove it in pass 2. There the proof starts with one goal, `Demo.NAME.Goals ...`, a structure with one field for each obligation. Split it with `constructor` before anything else. The names that pass 1 printed, such as `preserveP2`, are not available before that, and obligations that pass 1 had closed appear again.

This is the end of an accepted author file for `lower_bound`, the same kind of search as `Demo.locate` above. Its model `lowerBound` plays the part of `answer`. `emptyCase`, `keeps`, `smaller` and `finish` are theorems about `search` that stand before `certify` in the file.

```lean
  models lowerBound by
    all_goals constructor
    all_goals intros
    all_goals try first
      | exact emptyCase _ _ (by assumption) (by assumption)
      | exact keeps _ _ _ _ (by assumption) (by assumption)
      | exact smaller _ _ _ _ (by assumption)
      | exact finish _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption)
      | omega
```

To see the exact statements to prove, run pass 2 once with only the first two lines of the proof. Lean then lists every open goal with its hypotheses.

## Searches that stop early

Use this form for a loop that reads one element of each array per visit and leaves at the first element where a test on the data holds, or when the count is used up. Examples are comparing two buffers, finding a value, and testing whether all or any elements satisfy a condition. The test can be several comparisons joined with `&&` or `||`, if the compiler makes one branch of them, with CCMP or CCMN. An example is `x == 0 || x != y`. Leave out the `loop` clause. There is no invariant to supply. A header with only read-only arrays of numbers and no `loop` clause always selects this form. Totals, counts and other reductions over numbers need `loop xs.prefix p => ...`. [Arrays of records](#read-only-arrays-of-records) have their own form, also without a `loop` clause.

```lean
abbrev U8 := BitVec 8
abbrev U32 := BitVec 32
def compareBytes : List U8 → List U8 → U32
  | x :: xs, y :: ys => if x = y then compareBytes xs ys else x.setWidth 32 - y.setWidth 32
  | _, _ => 0
layout Demo from image using AAPCS64
certify Demo.o03 (a : roArray U8 @ x0 length x2) (b : roArray U8 @ x1 length x2)
  returns U32 @ x0 frame 0 keeps abi
  models compareBytes
```

The checker leaves one goal about lists. For this function, from each of six compiler settings, it is

```text
∀ a b, a.length = b.length →
  Exit.first2 (fun x y => x != y) (fun x y => x.setWidth 32 - y.setWidth 32) 0 a b = compareBytes a b
```

`first2 hit found last` walks both lists and returns `found x y` at the first pair where `hit x y` holds, or `last` if there is none. `first` does the same for one list. A result that depends on the position is stated with `List.findIdx`, which returns the length if nothing is found. Pass 1 compares the two functions one element at a time. It closes recursive models and models built from `List.all`, `List.any`, `List.find?`, equality or membership when each step simplifies. A model with an accumulator usually needs a lemma in pass 2. The hypothesis about the lengths is named `same`.

**A right model can stay open in pass 1.** We have seen two cases. In one, the model calls a recursive helper such as `search : List U32 → U32 → Bool` and chooses the result afterwards. In the other, the value after a search without a match depends on conditions joined with `∨`. Write each result where the loop leaves, and try `∧` with the results exchanged instead of `∨`, as below. Or supply a proof in pass 2. These two models mean the same. For our test program, pass 1 closed only the second:

```lean
-- stays open in pass 1
def model (xs : List U32) (k m : U32) : U32 :=
  match xs with
  | x :: xs => if x = k then (5#32) else model xs k m
  | _ => if k = 9#32 ∨ k = m then 1#32 else 0#32
```

```lean
-- closes in pass 1
def model (xs : List U32) (k m : U32) : U32 :=
  match xs with
  | x :: xs => if x = k then (5#32) else model xs k m
  | _ => if k ≠ 9#32 ∧ k ≠ m then 0#32 else 1#32
```

| Part | What to supply |
| --- | --- |
| Arrays | One or two arrays of U8, U16, U32 or U elements, listed first. Two counted arrays name the same length register. An end pointer is given on the first array with `endAt`. The second array then says `sameLength a`, where `a` is the name of the first. Each array must be readable over its full length, as explained below. |
| Registers | Give the array pointers, shared bound and scalar arguments distinct registers in X0 through X7. The result must be in X0. |
| Scalars | Any scalar arguments follow the arrays. Declare their types as usual. The test and the result must not depend on register bits above the declared width. |
| Result | `returns U32 @ x0` or `returns I32 @ x0` for the low 32 bits, `returns x0` for 64 bits. Both 32-bit names denote `BitVec 32`. Define the one you use. Use `BitVec.toInt` in the model to speak about a signed value, or `BitVec.ofInt 32 (Int.ofNat x.toNat - Int.ofNat y.toNat)` to return a difference that may be negative. |
| Returned pointer | `returns ptr a @ x0` if the function returns the address of the element it found, or the end of array `a` if there is none. The model gives the position as a `Nat`, with the length for a missing value. `returns ptr a @ x0 or null` is the form with a null pointer. The model then gives an `Option Nat`. A result of `none` maps to zero and `some i` to the address of element `i`. The theorem also says that the position lies in the array: at most the length in the first form, below the length in the form with null. Without this, a position outside the array could have the right address, because addresses wrap around at 2^64. Since the base can be zero, a zero address alone cannot establish a miss. |

**Readable to full length even past the exit.** The search stops at the first match. The caller must still provide the full readable span of each array. Those spans can overlap. A caller that passes a length larger than the memory it owns, relying on an early match, is not covered. For example, `memchr(p, c, SIZE_MAX)` on a terminated string is outside the contract. The same holds for `wcsncmp(a, b, n)`: the certificate asks for `n` readable characters in both texts, also after the terminating zero. C does not ask for that, so for many real calls the certificate says nothing. Pass the real length, or a shorter one that is known to contain the match.

For each of the next three examples, start a new author file with these lines.

```lean
abbrev U := BitVec 64
abbrev U8 := BitVec 8
abbrev U32 := BitVec 32
layout Demo from image using AAPCS64
```

This example returns an index and uses a sentinel for a missing value.

```lean
def find32 (xs : List U32) (k : U32) : U :=
  match xs.findIdx? (· == k) with
  | some i => BitVec.ofNat 64 i
  | none => -1
certify Demo.find32 (a : roArray U32 @ x0 length x1) (k : U32 @ x2)
  returns x0 frame 0 keeps abi
  models find32
```

This example returns a pointer or null, like `memchr`.

```lean
def search (xs : List U8) (k : U8) : Option Nat := xs.findIdx? (· == k)
certify Demo.find_byte (a : roArray U8 @ x0 length x1) (k : U8 @ x2)
  returns ptr a @ x0 or null frame 0 keeps abi
  models search
```

This example uses an end pointer and a second array of the same length.

```lean
def equal (xs ys : List U32) : U32 := if xs = ys then 1 else 0
certify Demo.equal (a : roArray U32 @ x0 endAt x1) (b : roArray U32 @ x2 sameLength a)
  returns U32 @ x0 frame 0 keeps abi
  models equal
```

The exact instruction count depends on the length and where the search stops. A miss scans the full length. The count can vary with the data. The pass shows an [upper limit](#the-limit-on-instructions). The theorem makes no wall-clock or constant-time claim.

The checker refuses running totals next to the search, stores, more than one branch on the data per visit, more than two exits, tests with `B.MI`, `B.PL`, `B.VS` or `B.VC`, tests that depend on the position, a CCMP that joins the count with a data test, steps of more than one element and 32-bit counts. It also refuses a returned address that is neither the matching element nor the declared end or null. It also refuses a function that returns the last element, or a value computed from it, after a search without a match. One case works: the test is a single comparison, and if it fails, the element can only be one fixed number, as in a search for a nonzero value. The sign of a difference can also be tested with `TBNZ`, or with a signed comparison of the difference with zero. The checker can accept that, and the goal then contains `x - y`. For 32-bit and 64-bit elements the sign of `x - y` is not the order of `x` and `y`, because the difference can overflow. If your code means the order, that is a fault in the code. State the order in the model, for example with `x.slt y`, and the proof cannot succeed. Most messages name the instruction, some only the start of the function.

## Written arrays

Each example below is a separate author file. Replace the symbol after `Demo.` with the function name in the ELF. Use distinct argument registers X0 through X7 and a zero frame. Counted arrays share one element count. Keep the exclusive end of the destination at or below 2^55, even for an empty array. Every source element must also lie below that limit. The destination needs normal write permission for the declared stores.

### Element by element

Use this form for loops that compute each destination element from the elements at the same index and from scalar arguments, `dst[i] := f(dst[i], a[i], b[i], scalars)`. It covers updates in place, copies, fills and combinations of two arrays. The operation `f` may use constants, `+`, `-`, `*`, AND, OR, XOR, NOT, shifts and rotates by a constant, and [the reversal of the bytes](#reverse-the-bytes-of-each-element) of a 32-bit or 64-bit value (`REV`). Conditions (maximum, minimum, clamp), shifts by a variable amount, division, sign extension, a shift right that keeps the sign as an instruction of its own (`ASR`), and constants that the compiler builds with `MOVK`, as it does for many large numbers, are not supported. Each array can have 8, 16, 32 or 64 bits per element. Use `disjoint` for any source whose element width differs from the destination’s. The loop may count up or down, with an index or with moving pointers. The count must be in elements. Compilers, rustc above all, also turn a loop over a slice into one that counts the remaining bytes (`LSL` of the length, then `SUBS` with the element size). That form is refused with "the tool cannot read the test that ends this loop".

```lean
abbrev U8 := BitVec 8
def xorInto (buf key : List U8) : List U8 := List.zipWith (fun b k => b ^^^ k) buf key
layout Demo from image using AAPCS64
certify Demo.xor_into (buf : rwArray U8 @ x0 length x2) (key : roArray U8 @ x1 length x2)
  returns void disjoint buf key frame 0 keeps abi
  models xorInto
```

| Clause | Meaning |
| --- | --- |
| `rwArray` | The written array, listed first, when the loop also reads it. The model receives its original elements. |
| `woArray` | The destination, listed first. This argument supplies the element count to the model and grants no initial contents. A source with the same base can still supply the original elements. |
| `roArray` | A source, at most two. The model receives its elements. All arrays use the same count register. |
| `(v : U8 @ x1)` | A scalar argument. The model receives its declared low bits. |
| `disjoint dst src` | The two arrays share no byte. Give one relation for each source, in the order of the sources. |
| `disjointOrSame dst src` | The two arrays are disjoint or start at exactly the same address. Use it for functions that callers also run in place. |
| `returns void`, `returns ptr dst @ x0` | No register result, or the original destination pointer in its original register. For `returns ptr dst`, `dst` must be declared in X0. |

A single `rwArray` or `woArray` without sources can use `endAt x1` instead of `length x1`.

This file sets words to zero. A constant needs no argument.

```lean
abbrev U := BitVec 64
def zeroWords (n : Nat) : List U := List.replicate n 0
layout Demo from image using AAPCS64
certify Demo.zero_words (p : woArray U @ x0 length x1) returns void frame 0 keeps abi
  models zeroWords
```

A copy receives the count and the source.

```lean
abbrev U32 := BitVec 32
def copyWords (_n : Nat) (xs : List U32) := xs
layout Demo from image using AAPCS64
certify Demo.copy_words (dst : woArray U32 @ x0 length x2) (src : roArray U32 @ x1 length x2)
  returns void disjoint dst src frame 0 keeps abi
  models copyWords
```

To widen bytes to 32-bit words, both arrays use the same element count in X2.
For a count of three, the caller supplies three readable bytes and twelve
writable bytes. The byte values 128 and 255 become the words 128 and 255.

```lean
layout Demo from image using AAPCS64
def move (_ : Nat) (xs : List (BitVec 8)) := xs.map (BitVec.setWidth 32)
certify Demo.resize (dst : woArray BitVec 32 @ x0 length x2) (src : roArray BitVec 8 @ x1 length x2)
  returns void disjoint dst src frame 0 keeps abi models move
```

For the reverse conversion, swap the element widths and use `BitVec.setWidth 8`.
Only the low byte remains, so 256 becomes 0 and 511 becomes 255.

The value goal compares your model with `List.replicate count c`, `xs.map f` or `List.zipWith f a b`, where `f` is the operation that the code applies to one element. With three inputs it is `List.zipWith` over the first array and the zip of the other two. For each pair `p` in that zip, use `p.fst` for the second input and `p.snd` for the third. You may also write `p.1` for `p.fst` and `p.2` for `p.snd`. Lists and scalars in the goal have the names from your header. With no input list, the goal binds `count` separately. Otherwise the count is the length of the first input list. `e0`, `e1` and `e2` are elements of the first, second and third argument.

Each relation compares one source with the destination. The two sources may overlap each other. A source may share the destination's base under `disjointOrSame` if the element widths match and the loop reads each original element before writing it. Neither relation allows a partial overlap with the destination.

This example fills X2 bytes at the address in X0 with the low byte of X1. It returns the original address in X0.

```lean
abbrev U8 := BitVec 8
def fillBytes (n : Nat) (value : U8) := List.replicate n value
layout Demo from image using AAPCS64
certify Demo.o02 (dst : woArray U8 @ x0 length x2) (value : U8 @ x1)
  returns ptr dst @ x0 frame 0 keeps abi
  models fillBytes
```

In this descending loop, the cursor is the destination plus the remaining count. The unscaled byte store (`STURB`) uses offset −1 from that cursor. Here `B.HI` continues when the old count exceeds one. For a count of three, the loop writes offsets 2, 1 and 0 in that order. A zero count skips the store.

This form excludes stores that move the pointer first (pre-index), two stores in one visit and values carried from one element to the next.

#### Reverse the bytes of each element

This loop reverses the bytes of each 32-bit word. C code does this with `__builtin_bswap32`, or byte by byte, to read or write big-endian numbers. The compiler often uses `REV` for it.

Both pointers must be aligned to the element size, 4 bytes for 32-bit words and 8 bytes for 64-bit words. Take care if the big-endian side is a byte buffer, a `void *` or `uint8_t *` in C, because callers may pass any address there. The certificate says nothing about a call with an address that is not aligned, even if the code works there.

```lean
abbrev U32 := BitVec 32
def swapBytes (x : U32) : U32 :=
  (x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8 :)
def swapWords (_n : Nat) (src : List U32) : List U32 := src.map swapBytes
layout Demo from image using AAPCS64
certify Demo.swap_words (dst : woArray U32 @ x0 length x2) (src : roArray U32 @ x1 length x2)
  returns void disjoint dst src frame 0 keeps abi
  models swapWords
```

`x.extractLsb' 0 8` is the lowest byte of `x`, and `++` puts its left side at the high end. So the lowest byte becomes the highest. Keep the colon in `( … :)`. It tells Lean to compute the width from the parts. Without it, Lean looks for a conversion from 8 to 32 bits and can run out of time. For 64-bit words write eight parts in the same way. Write the model in this form. With shifts and masks you have to prove yourself that it is the same. In the value goal the operation appears as `StoreLoop.reverse32` or `StoreLoop.reverse64`.

In a `certify` line `U` always means 64 bits, whatever your file defines as `U`. Use `U32` for 32-bit words and `U` for 64-bit words. The name `U64` is refused.

The reversal of 16-bit elements is refused if the compiler uses `REV16`, as GCC does. Clang can use `REV`, a shift and `STRH`. The tool knows these instructions, but pass 1 can leave the goal with `reverse32` open. For one such loop we proved that goal, about one element `a`, with `simp only [Card.Entry.CallSafety.StoreLoop.reverse32]; ext i hi; simp [BitVec.getElem_append]; grind`. `REV32` is not supported anywhere.

### Add words in place

Use four-byte aligned pointers to initialized words. Read the source in order. A source word inside the destination is represented by its index, so a later read sees any earlier write. A source word outside it is a literal. For example, with initial memory `[1, 2, 3, 4]`, destination at word 1 and source at word 0, three additions produce `[3, 6, 10]` in the destination.

```lean
abbrev U32 := BitVec 32
def addForward (xs : List U32) (ys : List (U32 ⊕ Fin xs.length)) :=
  ys.zipIdx.foldl (fun acc (src, i) =>
    let b := match src with
      | .inl v => v
      | .inr j => acc[j.val]?.getD 0
    acc.set i (acc[i]?.getD 0 + b)) xs
layout Demo from image using AAPCS64
certify Demo.o04 (a : rwArray U32 @ x0 length x2) (b : roArray U32 @ x1 length x2)
  returns void overlap a b frame 0 keeps abi
  models addForward
```

### Update four words

Use `fixed 4` for an initialized, four-byte aligned array of four 32-bit words. The contract grants four- and eight-byte accesses at word-aligned offsets within the 16 bytes. The value equation only needs to hold for lists of length four. The code must be straight-line, load all four words before the first store and store each word once. In between it may use only `ADD` and `EOR` of two registers, where the second one may be shifted or rotated by a constant, and `ROR` or `EXTR` by a constant. AND, OR, subtraction and constants as operands are refused.

```lean
abbrev U32 := BitVec 32
def quarter (xs : List U32) :=
  let a := xs[0]?.getD 0 + xs[1]?.getD 0
  let d := (xs[3]?.getD 0 ^^^ a).rotateLeft 16
  let c := xs[2]?.getD 0 + d
  let b := (xs[1]?.getD 0 ^^^ c).rotateLeft 12
  let a := a + b
  let d := (d ^^^ a).rotateLeft 8
  let c := c + d
  let b := (b ^^^ c).rotateLeft 7
  [a,b,c,d]
layout Demo from image using AAPCS64
certify Demo.o12 (p : rwArray U32 @ x0 fixed 4) returns void frame 0 keeps abi
  models quarter
```

## What an author file may contain

Use `def`, `abbrev`, `theorem`, `namespace`, `section`, `end`, `open`, comments, one layout line and one or more `certify` lines. Everything else stops the run before the function is built, with the line that caused it. This covers options, macros, notation, attributes, instances, axioms, `sorry`, `native_decide`, imports, `#` commands, modifiers such as `private` or `noncomputable`, and, below the [request](#the-request), characters that a reader cannot see. Use the plain form `open NAME`, for a namespace of your own file or one of Nat, Bool, Prod, Option and `CertiFFI.Card.Entry.CallSafety.Scalar`. Other library namespaces switch on notation or instances. Choose new names for your own namespaces, also in names such as `Mine.lemma`. Do not give a definition or theorem the full name of a certified function, such as `Demo.bump`, also not as part of a longer name, such as `Demo.bump.extra` or `Other.Demo.bump`. The tool refuses these names, because it uses such names itself. `bump` and `Demo.bump2` are allowed. Put `layout` and `certify` outside every namespace.

The checker can accept names with look-alike letters from different scripts. For example, Cyrillic `а` (U+0430) and Latin `a` (U+0061) can look identical. Check names carefully when reviewing a model. Using ASCII names helps avoid this ambiguity.

Definitions can use `∃ x : T, P x` in propositions. The same checks apply inside the binder type and body. Definitions use ordinary terms such as application, `fun`, `let`, `match`, `if` and the usual operators. Local instances (`letI`, `haveI`, instance binders), `@`, named arguments and `do` are refused. After Lean has read the model, the checker also looks up every instance in it again, without your file. It must find the same one, so `+` and `2` keep their usual meaning.

The model must be a definition in your file. It cannot use anything generated from the program, such as `Demo.bump.scalarValue`, since the claim would then only say that the code computes what it computes. Pass-2 proofs may mention those names. They follow the same rules as the rest of the file, so they cannot use `set_option ... in`, attributes or `structure`.

For helper definitions with the name of a library definition see [Accepted inputs](#accepted-inputs).

## More author files

Choose one of the following bodies. If it has no `layout` line, start your file with the `abbrev U` and `layout` lines from above. Models can share the symbol's basename. Qualify namespaced models and make the type abbreviations visible.

### One word

```lean
def plusOne (x : U) := x + 1
certify Demo.bump (x : U @ x0) returns x0 frame 0 keeps abi
  models plusOne
```

### Two arguments

For a function that subtracts X0 from X2, list X2 first to pass it as the first model argument.

```lean
def difference (x y : U) := x - y
certify Demo.diff (x : U @ x2) (y : U @ x0) returns x0 frame 0 keeps abi
  models difference
```

### Stack frames

A scalar function may save registers or spill values below SP. Declare the largest number of bytes it uses there, a multiple of 16.

```lean
def mixed (x y : U) := (x ^^^ y) + (y <<< 3)
certify Demo.mix (x : U @ x0) (y : U @ x1) returns x0 frame 16 keeps abi
  models mixed
```

The model never mentions the stack. A spilled value is the same value when it is loaded again. If the number does not match the listing, the checker reports the number of bytes the function uses.

| The caller provides | The function promises |
| --- | --- |
| SP a multiple of 16, at least the frame size and at most 2^55, the same address limit as for arrays | SP and X18 through X30 have their entry values |
| Readable and writable ordinary (non-device) memory in exactly those bytes below SP, separate from the code, readable by the program at one address only, apart from tagged forms, and holding no page-table entries. As for all memory, the program must not be able to read its page tables. | The call itself changes no byte outside those stack bytes |
| Nothing about the contents of those bytes | Their contents on return are not specified |

**The function need not clear the frame.** Spilled values, including secrets, can remain in memory below SP after return. A pass does not show that they are erased. The same holds for a function that clears a buffer: a pass shows what the declared array holds at return, not that no copy of the old contents is left in registers or elsewhere in memory.

Supported accesses are full 64-bit registers at a fixed offset: `STR`, `LDR`, `STP` and `LDP` with an SP base, `STP` with pre-index, `LDP` with post-index, and `ADD` or `SUB` of a constant on SP. `STR X30, [SP, #-16]!` and `LDR X30, [SP], #16`, which save X30 alone, are supported too. The pair alone needs `frame 16`. A function that calls another one with `BL` has its own rules, see [Several functions and calls between them](#several-functions-and-calls-between-them). Every load must follow a store to the same slot on every path. The checker rejects 32-bit or vector spills, a frame pointer (`ADD X29, SP, #0`) in a function without `BL`, every other pre-index `STR` or post-index `LDR` on SP and any other address taken from SP.

A function with a stack frame may have one conditional branch (`B.cond`, `CBZ` or `CBNZ`) and no other control flow. There are two exceptions: the listing with two slots below, and functions that call others with `bl`, which have [their own rules](#several-functions-and-calls-between-them).

An index register on the stack is supported in one listing only: a loop fills two 64-bit slots with X1 or with the loop counter, and one load then reads the slot chosen by bit 0 of X0. It needs `frame 16`, 64-bit arguments in X0 and X1 and the result in X0. The checker rejects every other indexed stack access, including other array sizes.

### Several functions and calls between them

An author file may contain several `certify` lines for functions of the same ELF. Each one gets its own certificate, and a pass needs all of them. Files with a fixed table, a value loop, records, structs, an early-exit search or a written array still take exactly one `certify` line.

A function may end by calling another certified function. Compilers do this with a direct branch, `b`, in place of the last `bl` and `ret`. Put the `certify` line of the called function first. In the value goal of the caller, the called function appears as its model:

```lean
abbrev U := BitVec 64
layout Demo from image using AAPCS64

def bump (x : U) : U := x + 1

certify Demo.bump (x : U @ x0) returns x0 frame 0 keeps abi
  models bump

def thrice (x : U) : U := bump (3 * x)

certify Demo.thrice (x : U @ x0) returns x0 frame 0 keeps abi
  models thrice
```

The matching C keeps `bump` as a separate function:

```c
__attribute__((noinline)) uint64_t bump(uint64_t x) { return x + 1; }
uint64_t thrice(uint64_t x) { return bump(3 * x); }
```

If the model of `thrice` used `x + x` instead of `3 * x`, a goal about the argument of `bump` would remain. The code of `bump` does not appear in it.

The caller's certificate is about the program file that contains both functions. The certificate of a caller assumes that the code of every function it reaches is loaded, under the same conditions as its own code. The pass message says so. A called function can itself end in such a call. Two callers can share one called function.

Limits of a call by a final branch. The tool stops with a message for each of them:

- The caller is straight-line code, and the branch is its only exit. The called function may contain comparisons. Only a caller that continues after `bl` and returns with `ret` may have branches, see below.
- Both functions take register words and return a word in X0, with `frame 0` and no use of the stack. A function with a [stack frame](#stack-frames) can be certified in the same file, but it cannot take part in such a final call. It can be called with `bl`, see below.
- A caller that continues after the call (`bl`) has its own rules, see below. At `-O1`, GCC often compiles a final call this way.
- The caller must leave X18 to X30 and SP unchanged, like every function that keeps `abi`.
- Recursion, calls through a register and calls to a function without a `certify` line stop the run.

**Calls in the middle of a function.** A function may also call certified functions with `bl` and continue afterwards. Put the `certify` lines of the called functions first. Each one appears in the value goal as its model:

```lean
def bump (x : U) : U := x + 1

certify Demo.bump (x : U @ x0) returns x0 frame 0 keeps abi
  models bump

def once (x : U) : U := bump (3 * x) ^^^ 5

certify Demo.once (x : U @ x0) returns x0 frame 16 keeps abi
  models once
```

`once` must save X30, because `bl` overwrites it. So it has a stack frame. The number after `frame` counts the bytes below SP at entry that the function **and the functions it calls** use together. At each call, add what the function has on the stack there and the `frame` of the called function. The largest sum counts, or its own frame if that is larger. If the number is wrong, the message gives the right one. The caller of `once` must provide that much stack. The stack bytes of the called functions are not cleared either. The [second theorem](#interrupted-runs) also covers these functions, and interruptions while a called function is running.

Rules for a function that uses `bl`:

- The caller may have conditional branches (`B.cond`, `CBZ` or `CBNZ`) before, between and after its calls, so a call may lie on some of its paths only. It may have no loop and at most 16 paths from its entry to a `ret`. Each path gets its own proof. A branch may not depend on the result of a call, or on the address of the stack or of an array. A called function that calls nothing itself may have one conditional branch (`B.cond`, `CBZ` or `CBNZ`), but no loop. An array function that it calls may have a loop. Its two ways may join again. Only a straight-line caller can call such a function for now. A function that calls it may in turn be called with `bl`. `TBZ` and `TBNZ` are not supported here yet. CSEL and CSET are no branches, so any number of them is fine.
- All arguments and results of the called functions are full 64-bit words.
- The function restores X30 before `ret`, and keeps X19 to X29 and SP like every function with `keeps abi`. It does not write X18. It may set up a frame pointer with `mov x29, sp`.
- After a call, the function reads only the result and registers that the called function keeps. The checker counts every register from X0 up to the highest one below X18 that the called function, or a function below it, writes as changed, also one that it does not write itself. GCC sometimes knows better and keeps a value in such a register. Then the checker stops although the program is right. The option `-fno-ipa-ra` can help.
- The result may not depend on the address of the stack.
- A called function may have its own frame and may itself use `bl`. It may not end in a final branch to another function.
- A function that uses `bl` may not itself end in a final branch. GCC and Clang do this at `-O2` when the last call comes at the end. The option `-fno-optimize-sibling-calls` can help.

| Message | What it means |
| --- | --- |
| the function and its callees use N bytes below SP, the header says M | Write `frame N`. The caller must then provide N bytes. |
| x30 missing its entry value | A call overwrites X30, and the function does not save and restore it. Check the listing. |
| reads xN, which F may have changed | The checker knows the value of xN after the call only if F and the functions below it write no register from xN up to X17. The compiler may have relied on more, see above. Hand-written assembly may also break the calling convention. |
| reads xN, which is neither an argument nor computed here | An argument is missing in the header, or the code reads a register that nobody has set. |
| xN is saved after a call that may have changed it | The function must save the register before the call. |
| F has other control flow than one `b.cond`, `cbz` or `cbnz` | Not supported yet for a function that is called with `bl`. Compilers use `tbz` and `tbnz` to test one bit or the sign. A comparison compiled to CSEL or CSET is no branch and is fine. |
| F ends in a direct branch to another function | Not supported yet for a function that is called with `bl`. |
| a function that continues after one call cannot end in a direct branch to another function yet | See the last rule. |
| a function that continues after a call must be straight-line for now | The caller has no conditional branch, but a plain jump (`B`) or a `ret` that is not its last instruction. Not supported yet. |
| a function that calls others may branch with B.cond, CBZ or CBNZ only, for now | The caller has a `TBZ` or `TBNZ`. Compilers use them to test one bit or the sign. Not supported yet. |
| the function has a loop (back to word N) | Not supported yet for a function that calls others. An array function that it calls may have a loop. |
| F has an argument or a result narrower than 64 bits | Not supported yet for a function that is called with `bl`. |
| F looks up a table on its stack | Not supported yet for a function that is called with `bl`. |
| the result depends on the address of the stack | Not supported. |

**A caller with an array.** A function that reads an array may hand the whole array to a certified array function with `bl`, as `some_total` calls `total`. Its header has a frame and no `loop` clause:

```lean
def total (xs : List U) : U := xs.foldl (· + ·) 0
def some_total (xs : List U) : U := if BitVec.ofNat 64 xs.length = 0 then 7 else total xs + 1

certify Demo.total (a : roArray U @ x0 length x1) returns x0 frame 0 keeps abi
  loop a.prefix p => total p
  models total

certify Demo.some_total (a : roArray U @ x0 length x1) returns x0 frame 16 keeps abi
  models some_total
```

The matching C, compiled with gcc -O2, has `total` in a file of its own. In one file gcc copies it into `some_total`, and then there is no call:

```c
// total.c
#include <stdint.h>
uint64_t total(const uint64_t *a, uint64_t n) { uint64_t s = 0; for (uint64_t i = 0; i < n; i++) s += a[i]; return s; }

// some_total.c
#include <stdint.h>
uint64_t total(const uint64_t *a, uint64_t n);
uint64_t some_total(const uint64_t *a, uint64_t n) { if (n == 0) return 7; return total(a, n) + 1; }
```

`frame` must be more than 0. The claim is called `ArrayCalls`. The line `some_total: ArrayCalls, keeps x4 to x30, with total loaded` stands in the files `result.json` and `acceptance.log` in the output folder, not in the printed message. Its conditions are those of a [stack frame](#stack-frames), and also: the array and the lent stack bytes must not overlap, and the code of every function that it reaches is loaded. They must hold for every call, also if it takes a path without a call of another function. The called function gets the same array: the same element size, the same start and `length` registers, not `endAt`. If pass 1 leaves a goal open, for example for the model `if xs = [] then 7 else total xs + 1`, which tests the list where the program tests the length, the tool writes `Author-pass2.lean`. With several certify lines, each of them gets ` by` and the steps of pass 1. A line whose function did not pass also gets its open goal as a comment. Write your proof after its steps. Pass 2 needs a proof for every certify line, also for one that passed. Recursion stops the run.

### Comparisons

```lean
def subOrZero (total pay : U) : U := if pay ≤ total then total - pay else 0
certify Demo.sub_or_zero (total : U @ x0) (pay : U @ x1) returns x0 frame 0 keeps abi
  models subOrZero
```

Write the condition on the values. `a < b` and `a ≤ b` compare unsigned numbers, `a.toInt < b.toInt` or `a.slt b` compare signed ones. The checker states the program's comparisons in the same way:

| The program tests | The goal says |
| --- | --- |
| unsigned order, equality | `a < b`, `a ≤ b`, `a = b`, `a ≠ b` |
| signed order | `a.toInt < b.toInt`, `a.slt b`, `a.sle b` |
| the sign of a wrapped result | `(a - b).toInt < 0` (not the same as `a.slt b` when the difference does not fit) |
| some bit of a mask, one bit (TBZ, TBNZ) | `a &&& m = 0`, `a &&& m ≠ 0` |
| the top bit (TBZ, TBNZ) | `a.toInt < 0`, `0 ≤ a.toInt` |
| one bit of a constant word (a compiled `switch`) | `n = 11 ∨ n = 9 ∨ …` |
| carry of a sum | `a + b < a` |
| signed overflow | `BitVec.saddOverflow a b`, `BitVec.ssubOverflow a b` |
| two conditions in a row (CCMP) | `(…) ∧ (…)`, `(…) ∨ (…)` |

If a model tests the sign of a difference in one of the usual ways, such as `(a - b).toInt < 0` or `(a - b).msb`, the pass message has a note on it. It does not find every such test: for example, it does not find `(a - b).toNat ≥ 2 ^ 31` for 32-bit numbers, or a difference that you give to another definition which then looks at the sign. So a pass without this note does not mean that your model is free of such a test.

The same question comes up in three other places. `x >>> n` fills with zeros and `x.sshiftRight n` with copies of the top bit. `a / b` and `a % b` are unsigned, `a.sdiv b` and `a.srem b` are signed. This says how Lean reads them, not that the tool can check a function that uses them. In a model, `x / 0` is 0 and `x % 0` is x. In C, dividing by 0 is undefined.

Pass 1 tries to split the cases on both sides and close them by linear arithmetic. Minimum, maximum, clamping, sign, absolute value and saturating sums normally need no handwritten proof. A property such as "x is a power of two" can leave an equation about bits, for example `x ≠ 0 ∧ x &&& (x - 1) = 0`, which is then a statement for you to prove. In a loop over an array that computes one value, the same forms appear for the current element and the value so far. For loops that write an array, minimum, maximum and clamping are not supported.

After `TBZ` or `TBNZ` the model can test a bit as `x &&& 8 ≠ 0`, `x.getLsbD 3`, `x[3]` or `x / 8 % 2 = 1`, and the low bit as `x % 2 = 1`.

#### Several branches

This section is about functions without a stack frame that have more than one conditional branch, that use `TBZ` or `TBNZ`, or that have a jump but no conditional branch. The value follows the decisions of the program. Brackets with early returns become a nested `if`:

```lean
def fee (a : U) : U :=
  if a < 1000 then 10 else if a < 5000 then 25 else if a < 20000 then a / 64
  else if a < 100000 then a / 128 + 50 else 900
certify Demo.fee (a : U @ x0) returns x0 frame 0 keeps abi
  models fee
```

From `gcc -O2` the goal is as follows, with the program on the left. Pass 1 closes it.

```text
⊢ (if a ≤ 999#64 then 10#64
    else
      if a ≤ 4999#64 then 25#64
      else if a ≤ 19999#64 then a >>> 6 else if a ≤ 99999#64 then 50#64 + a >>> 7 else 900#64) =
    if a < 1000#64 then 10#64
    else
      if a < 5000#64 then 25#64
      else if a < 20000#64 then a / 64#64 else if a < 100000#64 then 50#64 + a / 128#64 else 900#64
```

Where two sides of a branch meet again, each register that differs gets a name and one `if`:

```text
let y0 := if 800 < x then x - a else x
let y1 := if 700 < y0 then y0 - a else y0
y1 * b
```

So steps in a row add up, although the number of paths doubles with each one. From `gcc -O2`, pass 1 closes a chain of such steps when the model takes the same steps with `let`. It tries to do so also when the model computes the same intermediate values in another order. If the model is organized differently it tries to compare the cases, for up to 256 combinations of decisions. This can still run out of time, for example when `gcc -O2` copies code into both sides of a branch. If the model joins many conditions with `∨` and pass 1 leaves a goal, the model may still be right. Write the conditions as nested ifs, in the order in which the program tests them, or prove the goal in pass 2. For example, `if a ∨ b then 1 else 0` becomes `if a then 1 else if b then 1 else 0`. Beyond 256 the remaining goal shows both chains with `have`. If a comparison takes too long, the message shows the value that the program computes, to compare by eye or for pass 2. A function whose sides share code after an early exit repeats that code in the value. If the value would be longer than 20000 characters, the checker stops with `the value is too long to show`, or with `too many paths share code` if one side of a branch alone is already too long.

Pass 1 unfolds the definitions that the model calls, for example `clamp` in `clamp x lo hi * 3 + 1`. It unfolds them only if they are in the same file and the file has no `namespace` or `section`. A recursive definition stays closed.

The exact instruction count is stated as `stepsN`, one function for each block of code.

The checker refuses a comparison whose flags are read after two different comparisons meet, flags read after `CBZ`, `CBNZ`, `TBZ`, `TBNZ` or `B`, a register that is set on only one of the ways to its reader, and unreachable instructions. `SUB` with an extended register is not decoded.

All other functions have a simpler proof, and what this section says about pass 1 does not apply to them. For them pass 1 looks at every combination of the conditions. Each `CSEL` or `CSINC` with its own condition doubles their number, and so does the branch. With many in a row, as `clang` makes them from a chain of `if`, pass 1 can run out of time. Then use pass 2. In one test with ten conditions in a row, the tool stopped earlier, with `Tool limit or tool fault in Gen.Image`. Then pass 2 does not help. The same program compiled with `gcc -O2` passed.

#### A worked comparison

Suppose the author writes 1 instead of 0 in the last branch:

```lean
def feeOrOne (total pay : U) : U := if pay ≤ total then total - pay else 1
certify Demo.sub_or_zero (total : U @ x0) (pay : U @ x1) returns x0 frame 0 keeps abi
  models feeOrOne
```

Pass 1 stops and prints what is left:

```text
⊢ (if pay ≤ total then total - pay else 0#64) = if pay ≤ total then total - pay else 1#64
```

The left side is the program and the right side is the model. Compare them branch by branch. Here the branches for `total < pay` return 0 and 1, so the model is wrong and no proof can help. With `else 0` the default tactic proves this example. A condition may also be written the other way round, such as `if total < pay then 0 else total - pay`. Pass 1 matches the two forms itself.

A goal can also be true and still remain. For `if ∃ k : Fin 64, x.toNat = 2 ^ k.val then 1 else 0` and a compiled power-of-two test, the left condition is `¬x = 0#64 ∧ x &&& (x - 1#64) = 0#64`. That equivalence is a fact about numbers. Prove it as a theorem before `certify` and use it in pass 2.

After ADCS and SBCS only equality, sign, carry and signed `<`/`≥` have such a form. The checker stops with `no value form of condition` for the others.

### Division by a constant

```lean
abbrev U32 := BitVec 32
layout Demo from image using AAPCS64
def tenth (a : U32) : U32 := a / 10
certify Demo.tenth (a : U32 @ x0) returns U32 @ x0 frame 0 keeps abi
  models tenth
```

Compilers often replace a division by a constant with a multiplication and a shift. Write the division in the model. Pass 1 turns the program's multiplication back into a division. `a / 10` and `a % 10` are unsigned. For signed values write `a.sdiv 10` and `a.srem 10`, which round toward zero as C does. On `a.toInt`, `/` and `%` are not those of C. With a positive divisor, `/` rounds down and `%` is never negative: `-3 / 2` is -2, in C it is -1. For unsigned `a`, rounding up with `(a + 9) / 10` is wrong for the 9 largest numbers, because the sum wraps. The pass message does not report that this sum wraps.

If the program divides by 10 and the model by 11, the goal `a / 10#32 = a / 11#32` remains. The left side comes from the program, the right side from the model.

Limits:

- Pass 1 does this only in functions without array arguments.
- Signed 64-bit division by a constant works only for powers of two. For other divisors, compilers normally use the instruction SMULH. Pass 1 does not turn its product back into a division, so a goal with the product remains for pass 2.
- For some divisors pass 1 can't finish the proof, although the model is right. Known cases are 2147483647 and, with Clang, -6 and the remainder of a byte, for example `a % 7`. By our calculation, -12, -24 and so on are also affected with Clang, and roughly 4 in 100 of the 32-bit divisors above about 100000.

In the cases of the last point, pass 1 prints a goal that it could not prove. The goal contains a multiplication and a shift where your model has a division. First check the divisor, the operation (`/` or `%`), the width and the sign (`a / 10` or `a.sdiv 10`) in your model against what the function should do. Then check them in your source code. If the model is right and the source code differs, correct the source code, not the model. If all four agree, the goal has to be proved in pass 2. We haven't done that for any of these divisors yet, so it may be hard. If one of them is wrong, the proof normally can't succeed, in pass 1 or in pass 2.

### Division by a value in a register

The instructions UDIV and SDIV divide by a value that is only known at run time. The model is `a / b` for unsigned numbers and `a.sdiv b` for signed ones. C leaves two cases undefined, and the pass message names them if the code has such an instruction:

- `x / 0` and `x.sdiv 0` are 0. The processor does not stop the program.
- The smallest signed number divided by -1 is the smallest number again.

In C both are undefined. If your source code tests for them first, write the same test in the model.

### Narrow inputs and result

```lean
abbrev U32 := BitVec 32
def first (x : U32) (_y : BitVec 8) := x
certify Demo.first (x : U32 @ x0) (y : BitVec 8 @ x1) returns U32 @ x0 frame 0 keeps abi
  models first
```

The model sees only the declared low bits. The value proof must work for every choice of upper input bits, even on an unused argument. For example, passing X0 through unchanged cannot establish that an 8-bit input was zero-extended to 32 bits. The result form `returns U32 @ x0` constrains the low 32 bits of X0, `returns U16 @ x0` the low 16 and `returns U8 @ x0` the low 8. Use `returns x0` for all 64 bits. All four forms preserve X18 through X30, SP and the memory view, except for the bytes of a declared [stack frame](#stack-frames). A word result can give a stronger guarantee when the function writes only the result register.

#### Narrow results

The tool can't see the return type in your source, so choose the clause that fits it: `returns U32` for `int` or `uint32_t`, `returns U16` or `returns U8` for smaller ones.

Don't choose a clause that is narrower than the return type: the caller then reads bits that the pass has not checked.

8 and 16 bits are possible only for scalar functions and for functions that read structs. For a loop over an array write `returns x0`; the C caller then sees only the low 8 or 16 bits of the certified value. For a function with a table or a search write `returns x0` or `returns U32 @ x0`. There, too, the C caller of a `uint8_t` or `uint16_t` function sees only the low 8 or 16 bits.

For an `int8_t` or `int16_t` result use `returns U8` or `returns U16`. The model then gives the same bits: -1 is 255 in 8 bits.

For a C or Rust `bool`, use `returns U8` and let the model give only 0 or 1, for example `if x < y then 1 else 0`. The pass says that the low 8 bits of X0 are the model's value. It does not check that this value is 0 or 1. If the model can give another number, the caller may misread it.

### Count matching words

Put the array first in the header and the model. Follow it with one or more 64-bit word arguments. The pointer, length and scalar registers must be distinct and in X0 through X7. This form requires a full traversal and the code must leave each scalar argument register unchanged. The proof checks every possible argument value. Searches and value loops also accept narrower scalars.

```lean
abbrev U := BitVec 64
layout Demo from image using AAPCS64
def occurrences (xs : List U) (v : U) : U := BitVec.ofNat 64 (xs.count v)
certify Demo.frequency (xs : roArray U @ x0 length x1) (v : U @ x2)
  returns x0 frame 0 keeps abi
  loop xs.prefix p => occurrences p v
  models occurrences
```

### Bytes

```lean
abbrev U8 := BitVec 8
def orAll (xs : List U8) : U := xs.foldl (fun m b => m ||| b.setWidth 64) 0
certify Demo.or_bytes (xs : roArray U8 @ x0 length x1) returns x0 frame 0 keeps abi
  loop xs.prefix p => orAll p
  models orAll
```

### Halfwords with an end pointer

```lean
abbrev U16 := BitVec 16
def sum16 (xs : List U16) : U := xs.foldl (fun s x => s + x.setWidth 64) 0
certify Demo.sum16 (xs : roArray U16 @ x0 endAt x1) returns x0 frame 0 keeps abi
  loop xs.prefix p => sum16 p
  models sum16
```

### 32-bit elements

```lean
abbrev U32 := BitVec 32
def polyHash (xs : List U32) : U := xs.foldl (fun h w => h * 31 + w.setWidth 64) 0
certify Demo.poly (xs : roArray U32 @ x0 length x1) returns x0 frame 0 keeps abi
  loop xs.prefix p => polyHash p
  models polyHash
```

## When a value goal remains

Pass 1 ends at `models NAME`. Do not add lemmas, proofs or simp attributes. The runner tries the default value tactics. A generation gap occurs before the value proof. Adding a lemma cannot fix it.

In a reduction over one array, pass 1 also tries the proof with your helper definitions unfolded, for example `larger` in `xs.foldl larger 0`. It unfolds only `def`s of your own that the model uses, and only if they are in the same file and the file has no `namespace` or `section`. A recursive helper stays closed. If the goal remains, it shows the helper by its name.

For a function that reads structs, pass 1 at last compares the result bit by bit. This can close goals that differ only in how they pick, move or join bits: masks, shifts by a fixed number, rotations, `++`, sign extension, byte order. It often does not help if the two sides calculate in different ways, for example if the model rounds with a division and the code clears bits with a mask. Pass 1 skips this step if the conditions in the code allow more than 256 combinations.

For a function on numbers or on a fixed table, pass 1 also compares the result bit by bit if the functions in your file contain `++`, or a shift together with `&&&` or `|||`. For a function on numbers it tries this step if the code of the function has no branch instruction. If the code has branch instructions, it may skip the step. This can prove models of packed bit fields that name the fields in another order than the program. It often does not help if the distance of a shift is an argument (we saw two such goals stay open), or if the program and the model calculate a sum in different ways.

`ntohs` and `ntohl` can pass in pass 1. For `ntohs` we saw it on a field of a struct and on a plain number argument, there with a model that joins the bytes with `++` and with one that shifts. For `ntohl` we saw it on a plain number argument, with both kinds of model. A swap of all eight bytes of a 64-bit number passed as well, with both kinds of model.

Compilers often join a chain of `|||`, `^^^`, `&&&` or `+` in pairs, so the program and the model may differ in brackets and order. Pass 1 tries to match the two, for tables as its last step. With tables of 32-bit words such a goal often remains.

If an argument is narrower than its register, a line such as `low_x : BitVec.setWidth 16 x✝ = x` can stand above the goal. Then `x✝` is the whole 64-bit register, and `x` is your argument, its low 16 bits. Try only numbers that fit this line. If the goal is false only for other numbers, that says nothing against your model.

When Lean reports an unsolved goal, the console can show the remaining expression. In pass 2 this may be a goal inside one of your value lemmas. Look in `Author-errors.txt` for the context when available, or `Author.log` for the full trace. If Lean rejects the proof in `Gen.Image`, read the message first. The types in your `certify` line may not fit the code, the program may be wrong, or it is a limit of the tool. In the last case report the log to the tool owner.

If pass 1 leaves a goal, the tool tries sample inputs on it. If the program and the model differ for one of them, the message shows this input and both values, and you can check them by hand. The input meets the conditions that the certify line states. If none is found, that doesn't show that they agree: a difference for a few inputs out of 2^64 is hardly ever found by trying. The tool does not try inputs for loops with an invariant, for functions that write structs, for adding words in place, and for a function that calls others, unless it is the only one without a finished proof.

A run of pass 2 takes a minute or more. To try a proof faster, use `Goals-alone.lean` in the output folder. It has each open goal alone, with your definitions, and its third line says how to run it. Lean needs a few seconds for it. When the proof works there, copy it into your file and run pass 2. Only that run counts. The rules for author files hold for this proof, too. The file is missing if Lean cannot read the goal in this form.

### Array example

In one build of `poly`, Lean left this equality. Here `h` abbreviates the fold over the consumed prefix and `w` the current element widened to 64 bits.

```text
⊢ (h <<< 5) + (w - h) = w + 31#64 * h
```

The code multiplies by 31 using a shift and subtraction. For pass 2 leave the definition, layout, ABI and invariant unchanged. Replace the last line with

```lean
  models polyHash by
    all_goals first | rfl | (simp only [polyHash, List.foldl_append, List.foldl_cons, List.foldl_nil]; grind)
```

Run with `--pass 2` and a fresh output directory. The pass message then says that the pass rests on a proof in the author file. It gives the number of its lines: all `theorem` declarations and what follows `by`, without empty lines and comments. Pure value lemmas may precede `certify`. Keep registers, addresses, flags and machine steps out of those lemmas. When comparing compilers use identical author files within each pass, check the author hashes in `before.json` and count proof-bearing lines and net added lines separately per function.

### Scalar example

The checker calls the generated expression `Demo.round_up16.scalarValue` for a scalar declared as `Demo.round_up16`. For code that adds 15 and masks off the low four bits, this pass-2 example aims to prove agreement with the model. The model rounds the unsigned input up to a multiple of 16, then takes the low 64 bits. The largest 15 inputs return zero. To try pass 1 first, omit the three theorems and end at `models roundUp16`.

```lean
abbrev U := BitVec 64
layout Demo from image using AAPCS64

theorem maskBit : ∀ i (h : i < 64), (18446744073709551600#64)[i] = decide (4 ≤ i) := by decide
theorem mask16 (y : U) : y &&& 18446744073709551600#64 = (y >>> 4) <<< 4 := by
  ext i hi
  rw [BitVec.getElem_and, maskBit i hi]
  simp
  grind
theorem roundEq (x : U) :
    x + 15 &&& 18446744073709551600#64 = BitVec.ofNat 64 (16 * ((x.toNat + 15) / 16)) := by
  rw [mask16]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

def roundUp16 (x : U) : U := BitVec.ofNat 64 ((x.toNat + 15) / 16 * 16)
certify Demo.round_up16 (x : U @ x0) returns x0 frame 0 keeps abi
  models roundUp16 by
    all_goals simp [Demo.round_up16.scalarValue, roundUp16, BitVec.add_comm,
      BitVec.mul_comm, Nat.mul_comm, CertiFFI.Card.Entry.CallSafety.Scalar.mask_low,
      CertiFFI.Card.Entry.CallSafety.Scalar.low_const,
      CertiFFI.Card.Walk.WordResult.low_widen] <;> exact roundEq _
```

The equality behind the last step is `(x + 15) &&& 18446744073709551600 = BitVec.ofNat 64 (16 * ((x.toNat + 15) / 16))`. The lemmas show how the mask implements a shift right and back, then relate those shifts to division and multiplication.

### Struct example

This function returns the length of a packet, rounded up to a multiple of 4. The code adds 3 and clears the two low bits. The model says it with a division.

```c
struct packet { uint16_t len; uint16_t kind; uint32_t seq; };
unsigned padded_len(const struct packet *p) { return (p->len + 3u) & ~3u; }
```

```lean
layout Demo from image using AAPCS64
  struct packet size 8 [len : U16 @ 0, kind : U16 @ 2, seq : U32 @ 4]
def paddedLen (p : packet) : BitVec 32 := BitVec.ofNat 32 (4 * ((p.len.toNat + 3) / 4))
certify Demo.padded_len (p : roStruct packet @ x0) returns U32 @ x0 frame 0 keeps abi models paddedLen
```

From `gcc -O2`, pass 1 stops at `⊢ 3#32 + BitVec.setWidth 32 p.len &&& 131068#32 = BitVec.ofNat 32 (4 * ((p.len.toNat + 3) / 4))`. In 131068 the bits 2 to 16 are set. So this mask clears not only the two low bits, but also the bits from 17 up. That changes nothing, because they are 0 anyway: `len` has 16 bits, so `len + 3` is below 2^17. The proof needs this fact. Pass 1 writes the file `Author-pass2.lean` into the output folder. In it, put these theorems directly above the `certify` line:

```lean
theorem maskBit : ∀ i (h : i < 32), (131068#32)[i] = decide (2 ≤ i ∧ i < 17) := by decide
theorem clearLow (y : BitVec 32) (small : y.toNat < 2 ^ 17) : y &&& 131068#32 = (y >>> 2) <<< 2 := by
  have high : ∀ i, 17 ≤ i → y.getLsbD i = false := fun i h => by
    rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) h))
  ext i hi
  rw [BitVec.getElem_and, maskBit i hi]
  have := high i
  simp
  grind
theorem roundEq (len : BitVec 16) : 3#32 + BitVec.setWidth 32 len &&& 131068#32 = BitVec.ofNat 32 (4 * ((len.toNat + 3) / 4)) := by
  have short := len.isLt
  rw [clearLow _ (by simp; omega)]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega
```

The file ends with `models paddedLen by`, the steps that led to the goal and comment lines that show the goal. Leave them as they are and add `exact roundEq p.len` as the last line, indented like the steps. Then run this file with `--pass 2` and a new output folder. The tool answers `PASS  Demo.padded_len.certified`.

## The request

Put the words of the person who asked for the function at the top of the author file, from line 1 on, each line after `--|`:

```text
--| max2 must return the larger of two unsigned 64-bit numbers.
--| It is used for buffer sizes, so please check the big values too.
```

Copy the words as they are, all messages in their order, also corrections. Don't shorten them, translate them or replace them with your own words. If the function was your own idea, begin with the line `--| The author's own idea:` and write below it what the function must do, before you write the model. Lines without this first line claim to quote somebody. Your own reading of the request belongs in ordinary comments. Every pass and every refusal prints these lines. If they would take more than 100 lines there, the message says so instead and shows none of them. `result.json` always holds all of them under `request`. A character that a reader can't see, for example a tab, appears as its code, such as `\u{9}`.

**The tool does not check the request.** It does not compare the model with these lines. It also can't know who wrote them, when, or what is missing. If you asked for the function, compare them with what you wrote. If you got the result from someone else, ask for the original. A request that the author of the model has reworded can fit a wrong model perfectly.

Without such lines the message says `REQUEST: NONE RECORDED`, and a pass still counts. The words also stand in the copies of the author file in the output folder. If they are private, write the single line `--| WITHHELD`, and give them to your reader in another way.

### If the function is right only for some inputs

Say so in the model: `if n ≤ LIMIT then WANTED else ACTUAL`. WANTED is what was asked for, ACTUAL is what the code really returns for all other inputs. Then the pass covers every input, and your reader sees where the function stops being right. Begin your report with "only if", and name the limit and what happens beyond it.

Don't copy the calculation of the code into WANTED. It would wrap at the same place as the code, and the limit would prove nothing. Write WANTED with exact numbers, which can't wrap (`n.toNat`), and check that the result fits its type up to the limit. The pass shows that the code returns what this model says. Whether WANTED is what was asked for, you must judge yourself.

For a function that writes a struct you can leave out such calls instead, see [A condition on the call](#a-condition-on-the-call). Then the result says nothing about them.

## The limit on instructions

A pass shows an upper limit on the number of instructions of each function, with two exceptions that stand below. For example:

```text
LIMIT ON INSTRUCTIONS: at most 2 + 5 * n until the call returns, where n is the number of elements of `dst`.
```

The tool computes it, and Lean proves it for every uninterrupted run from every state that meets the conditions of the certificate. The return instruction and the instructions of called functions are counted. The limit also covers n = 0.

- It is an upper limit. A search that stops early takes fewer instructions. In an `if`, the longer way counts, also if no input takes it.
- It is no limit on time or cycles. One instruction can wait long for memory.
- It does not show constant time, even where every run takes the same number of instructions.
- For a call that is interrupted, for example by a timer or a page fault, it holds only under the conditions of the [second theorem](#interrupted-runs). It then counts the instructions that the function completes. An instruction that is cut off and starts again counts once, and the instructions of Linux are not counted.
- For a loop with a `decreases` line, and for a pass with `--by-hand`, the message shows no limit. The certificate shows that such a function returns, but not after how many instructions.

The tool proves this when it checks the certificate. The theorem is not in the output files. Its form is `Claim.Always` in CertiFFI/Card/Entry/CallSafety/StepLimit.lean, with the conditions of the claim in front of it.

## What a pass means and assumes

**The result.** For every starting state that meets the assumptions below, there is an uninterrupted run from the first instruction to the return address in X30. In our model this holds for every run of this call without interruption, not only for one: it cannot return with another result, get stuck or run forever. The certificate itself says only that one such run exists. The tool proves the rest from it when it checks the certificate (`Claim.Always` in CertiFFI/Card/Entry/CallSafety/StepLimit.lean).

A run without interruption means here: the processor executes one instruction after the other in user mode, each as our model of the Arm architecture describes it, and between two of them nothing changes the registers. Others may write to memory in between: other threads, other programs, Linux on another core, or a device. But they leave alone the bytes that this call reads or writes: its code, also that of the functions that it calls, its arrays, structs, tables and stack, and the page table entries for all of these. Then, at the return, all registers and all these bytes in physical memory are as if nobody else had written. So the program also reads the model's output in an array that the call writes. Memory that the call does not use can then be different, but the call did not change it.

A run does not count if an instruction causes an exception, such as a page fault, if the kernel takes over in between, or if somebody else writes to one of these bytes. Linux does that, too, when it changes a flag in one of these page table entries, for example the flag that says that a page was used. Such a run is not covered, even if the flag makes no difference to your function. A write by another core from before the call counts as a change during the call if it becomes visible only then. The model's clocks and counters do not run like real ones. Some results of instructions are left open by the Arm manual. Our model takes them as unknown, and the theorem holds whatever they are, as far as the model has them. But within one run the model chooses the same each time it comes to the same place in its description of the processor. A processor that chooses differently the second time is not covered. The theorem says that such a run can always go on until it returns. It does not say that the processor does go on: a processor that stops, or a program that Linux never schedules again, is not in it.

If the tool can prove it, a pass also has a second theorem, which says more: under [its own conditions](#interrupted-runs), every call that returns has the certified result at its first return, whether it was interrupted or not. If there is none, the pass message says so. The certificate itself makes no claim about interrupted runs, signals or other threads. For timer and device interrupts and page faults, see [Interrupted runs](#interrupted-runs). For value loops, the theorem says there is a step count shared by the execution (`Run`) and its trace (`Recorded`). It does not give a formula for that count. Different inputs can take different paths and different numbers of steps. A pass gives no constant-time guarantee.

For a scalar result, the declared bits of the result register hold the model's value. A `ptr` result returns the original destination pointer, or for a search the address of the matching element. An unsuccessful search returns the end pointer or null, as declared. A `void` result places no model value in a register.

The run preserves SP, X18 through X30 and the low 128 bits of V0 through V31. X0 through X17 can change. It reads data only inside the declared arrays, structs, fixed tables or stack frame. Stores can target only the declared destination or stack frame. At return, the destination holds the model's output. In the untagged EL0 byte view, the run itself leaves every byte outside that destination unchanged. With no destination it leaves the whole view unchanged. A function with a stack frame may also change the bytes of that frame, and no others. The array guarantee covers every length that meets the assumptions. The claim says nothing about the condition flags or the upper bits of SVE registers.

The pass message shows the certify line, the model and every definition of yours that it uses, as they stand in the author file. For records and structs it also shows the layout with the field offsets. Below, it shows how Lean reads each definition, with all brackets. Read both: the result that the certificate promises is what these definitions compute, whatever you meant by them.

For example, `x + y <<< 3` appears as `(x + (y <<< 3))`, because `<<<` binds tighter than `+` in Lean, unlike in C. `(↑n : U)` means that `n` is computed in its own type first, for a plain number in Nat, and then converted to `U`. `⋯` stands for a proof. Types can be missing there, also the type of a number, and nothing marks that: `(-(1 : BitVec 7)).toNat` appears as `(-1).toNat`, and only the 7 makes it 127. So for the types read your own text above it. For matches and recursion only your own text is shown, and the message warns about it. If the text is longer than 60 lines, the message gives only the names and a warning, and `result.json` has the text. A definition inside a namespace has its full name in front.

The message warns about an argument that the model never uses. It does not notice one that is used without effect, as in `x * 0`. It also warns about letters outside ASCII in names, and in characters and texts in quotes, because a Greek `ο` looks like an `o`. It does not warn about subscripts such as `₁` or `ₒ`. The warnings on names look at one call at a time. If a model reaches a definition only through another one, they can miss swapped arguments. So also read every definition that the message shows or lists. A model may not use a theorem of yours, because the message shows only definitions. The proof after `by` may.

In a pattern, a plain name such as `LIMIT` is a new variable that fits every value, even if your file defines `LIMIT`. This also holds for the name of an argument, of a `let` or of a `where` helper. Write the number, or use `if x = LIMIT`. For a constructor write the dot, as in `.nil`. What the tool does about such a name:
- **The name of a definition of your file or of the library:** it refuses the name in `match`, `if let`, `matches`, in the equations of a function and after `fun |`.
- **The name of an argument, a `let` or a helper:** it refuses the name in `match`, `if let` and `matches`, unless the match is on that variable, as in `match xs with | x :: xs => ...`. There the new `xs` is the rest of the list. In equations, as in `| x :: xs, acc => ...`, and after `fun |` it only warns.
- **`let (a, b) := ...` and `fun (a, b) => ...`:** it does not check these names. Check them yourself.

The tool also warns about a name that is not used, unless it starts with `_`.

A tactic in your text (`by` or `‹ ›`) may prove something in a definition, but it may not choose a value, also not one that you left open before, as in `let y : U := _`. The pass message would not show which one. The tool does not check the proofs that Lean adds by itself, for example for an index such as `xs[i]`. Such a proof can also fill an open value. So do not leave a value open in a model: do not write `_` for it, and do not use a helper with an implicit argument that Lean can't take from the other arguments, such as `def same {n : Nat} : Nat := n`. Where the pass message shows how Lean reads a definition, you can see the value there. Where it says that Lean's reading is not shown, look for open values in the text yourself.

Three conditions are about the loaded code. The pass message says only a part of this, in different words.

- A **matching access plan** gives the checked operation at each instruction address and the required alignment for data accesses. The operation determines the byte span. For example, a pair of 32-bit words occupies eight bytes with four-byte alignment.
- **Safe** means instruction addresses are in the allowed region, differ from the return address and end at or below 2^55, with code bytes protected from writes including through tagged addresses.
- **CodeDet** means each instruction address has only one possible instruction word.

The exact statement of a pass is called `Spec`. The generator writes it. Lean proved that it gives the library's claim for this kind of function, with the registers, bounds and overlap of your certify line. The library's claim does not come from the generator, apart from four details that [Reading the result](#reading-the-result) names. The second theorem is built from the same claim of the library.

**What it assumes.** Your caller and system must provide these. The checker does not test them for you. The pass message shows only a selection of them. This list is meant to be complete in words; the exact conditions are named at its end. It covers what the theorem assumes. What we assume besides the theorem follows after the list.

- **Entry state.** No interrupt is pending. This means the moment before the first instruction. If an interrupt is waiting then, the pass does not cover the call. Your program can neither check nor arrange this. For the certificate, no interrupt may arrive during the call either. For the second theorem, one may arrive right after that moment, even before the first instruction runs. The function is entered by a direct call (`BL`, or a plain branch `B` when the compiler makes a tail call), or by a call through a function pointer or a dynamic-linking (PLT) stub if its first instruction is on a page that is not BTI-guarded. In terms of the processor: BTYPE = 0, or the page is not guarded. Linux and the loader guard the code pages of a program or shared library only if that file was built for BTI (`readelf -n` on that file shows the BTI property), or if the program itself asks for it with PROT_BTI. An indirect call to a function on a guarded page is outside this guarantee, even if the function starts with a `bti` instruction. After a tail call the function returns to the caller's caller. The result holds there.
- **Everything is in memory at the start.** When the function is entered, all pages of its code, of the code of every function that it calls, directly or through others, and of its arrays, structs, tables and stack frame must be in memory, and the pages that it may write must already be writable. In other words, a first access to any of them would cause no page fault. This holds for both theorems as the pass gives them. For the second theorem there is a way to a start with missing pages, see "Pages that are missing at the start" under [Interrupted runs](#interrupted-runs). If the function is the first to touch a page, for example a new stack page or a page of a file that is not loaded yet, the certificate does not cover the call. The same holds for a page that Linux copies only when it is first written.
- **Nobody else changes the memory.** During the call, no other thread, other process, signal handler or device changes memory that the function reads or writes, any other byte of its arrays, structs and tables, its code, that of the functions that it calls, or the page table entries for any of these. If, before or after the call, another thread or process writes memory that the function uses, the two must hand it over properly: for example with a lock, by starting or joining the thread, or with an atomic release store and an acquire load that reads it. A plain flag is not enough. Otherwise the function can read an old value, or one that the other side wrote only after it had seen the call end. C and Rust programs without data races do this anyway. Changes to all other memory are allowed.
- **No `madvise(MADV_DONTNEED)`.** On the Linux version we use (7.0.0-1019), the program, including its libraries, must not call it, and no other process may be able to invalidate the cached pages of a file that the program maps privately, such as its own program file. That version lacks two Linux fixes for these cases. This applies from the start of the program until the call has returned. The theorem does not ask for it, because our model does not contain outdated address translations.
- **User mode with ordinary memory.** The processor is at EL0 with a well-formed address translation. The code is loaded at the ELF's link address with exactly the checked bytes, ends at or below 2^55, does not contain the return address and is not writable, including through tagged addresses. If the function calls others, this holds for the code of every function that it reaches, too. A copy of the function elsewhere is not covered, for example where the compiler has inlined it into a caller or made a variant of its own. To keep the compiler from copying a function into its callers, mark it `#[inline(never)]` in Rust or `__attribute__((noinline))` in C. That usually works, but the compiler can still make a variant of its own. Look in the machine code (`objdump -d`) which function your program really calls. The code is readable as well as executable. The return address is below 2^55. Physical addresses have fewer than 56 bits. The program cannot read the page tables, and they share no 4 KiB page with memory it can write.
- **The address.** The certificate speaks about the function at the address that it has in the ELF file. The tool accepts only static programs with fixed addresses (`readelf -h` shows the type EXEC). It refuses position-independent programs and shared libraries, because Linux normally loads them at another, random address. For those there is [a proof by hand](by-hand/README.md), which is never a pass. If you certify a function in a static build and use the same code in such a program or library, the certificate does not cover it there.
- **Arrays.** For a variable-length array the bound register holds the element count, or the end address with `endAt`. The count is the whole 64-bit register, also if the C parameter is a 32-bit type such as `unsigned int`. The calling convention does not clear the upper half, so your caller must. The tool usually stops on code that reads only the lower half, so use `size_t` for the count. The pointer is aligned to the element size (the largest field size for records), even for an empty array. The array ends at or below 2^55. For an element-wise write, the source bound applies per element. An empty source has no such bound, but its alignment and the destination bound still apply. For an array with read permission, every declared element is readable, including elements after an early exit. For records every declared field must be readable and the low-address bound includes padding.
- **Fixed tables.** Each list has the declared number of elements. Every element must be readable and the exclusive end at most 2^55. A 64-bit table read at least once and only by unsigned immediate-offset `LDR X` may start at any address. Every other table must be aligned to its element size. Overlapping tables must agree on the shared bytes.
- **Structs.** Each pointer is the address of the declared number of readable bytes, a multiple of the struct's alignment, and the end is at most 2^55. All of these bytes must be readable, also those that the function does not read. With `or null` the pointer may also be 0. Structs may overlap.
- **Written memory.** Every byte the function may write is ordinary (non-device) memory, separate from the code. It is readable by the program at one address only, apart from tagged forms of that address. The written memory holds no page-table entries. For example, a buffer that is also mapped at a second address is outside this guarantee.
- **Written arrays.** Every declared element of the destination is writable, and holds the listed values under `rwArray`. Each source is readable, holds its listed values and is placed as its `disjoint` or `disjointOrSame` clause says. Each pointer is aligned to its own array's element size. For an overlapping add both arrays are initialized and four-byte aligned, and the model receives a source word that lies inside the destination as an index. Any overlap is allowed, forward or backward. For `fixed 4` the 16 bytes are initialized, four-byte aligned and end at or below 2^55.
- **Stack frame.** For `frame N` with N above zero, SP is a multiple of 16, at least N and at most 2^55. The N bytes below SP are readable, and they are written memory as described above. For a function with an array that [calls others](#several-functions-and-calls-between-them), the array must not overlap these N bytes, also in a call that takes a path without a call of another function.
- **Arithmetic and widths.** Addition on `BitVec w` wraps modulo 2^w. For example, a `BitVec 32` sum wraps modulo 2^32. The model sees only the low bits declared for each scalar input. The proof covers every possible value of the remaining upper bits. The result guarantee likewise covers the declared width.
- **Libraries.** The CertiFFI, IsaWitness and OSWitness modules in this checkout are taken as built by Lake.

**Processor and system setup.** The theorem covers only processors and systems that meet all of these conditions. The checker does not test them.

- **Kernel.** The program runs directly under an operating system kernel at EL2 (VHE host mode). A kernel at EL1 is covered only on a processor without EL2. A program inside a virtual machine is outside this guarantee. We have not checked every hidden setting that a virtual machine can leave behind on the computer. So a virtual machine that ran earlier may break a condition.
- **Required features.** The processor has FEAT_LSE2, FEAT_RAS, FEAT_E0PD and EL3.
- **Excluded features.** It has no AArch32 support at any exception level, and none of FEAT_MTE2, FEAT_MTE_STORE_ONLY, FEAT_SME, FEAT_GCS, FEAT_S1PIE, FEAT_S1POE, FEAT_BRBE, FEAT_PFAR, FEAT_NMI, FEAT_NV2, FEAT_RME, FEAT_TME and FEAT_LS64. Its features are consistent: it also has neither FEAT_LS64_V nor FEAT_LS64_ACCDATA, FEAT_MTE4 comes only with FEAT_PAuth2, and FEAT_D128 only with FEAT_LPA2.
- **Processor state.** The program runs in Non-secure state with little-endian data and with alignment checking off. The illegal-execution bit PSTATE.IL is 0.
- **Address translation.** Translation is on and uses 64-bit descriptors, a page size the processor implements and a supported address-space size. The program is denied the upper virtual address range (E0PD1 = 1). These translation extensions are not in use: LPA2 addressing, permission indirection, permission overlays, AIE, MTX, PnCH and hardware access flags for table descriptors (HAFT). Linux can turn on HAFT on a processor that has it, so check this on newer processors.
- **Memory of the whole process.** Every page mapped in the program's address range is ordinary RAM, including pages that the program has no permission to access. All these pages have the same memory attributes, as Linux normally gives them. The theorem does not ask for this last point, but without it a load or store that touches two pages may behave differently on a real processor than in our model. One device mapping anywhere in the process, such as GPU registers mapped by a driver library, puts the program outside this guarantee. This also applies to a function that takes only scalar arguments.
- **Debugging and profiling.** No debugger or external debug hardware is active. Single-stepping, breakpoints, watchpoints, halting debug, statistical profiling and branch recording are off. The program has no access to the performance counters, the system performance monitors or the debug communications channel.
- **Register values.** The memory attribute register that is used for the program's own memory uses no reserved encodings and none that need a missing feature. That is MAIR_EL2 if Linux runs at EL2 in host mode (VHE), as on our GB10, and MAIR_EL1 otherwise. The other memory attribute registers may hold any value. Firmware leaves the EL3 controls for GCS, SME and permission indirection at zero. The sizes and counts that the processor reports are within the architecture's limits.
- **Model.** The proof reads the current page tables on every access. It does not model outdated TLB entries. That is why there is the condition on `madvise(MADV_DONTNEED)` and cached pages above. The Linux version we use also lacks the fix for a fault that no condition on the program helps against, see [Linux versions with known faults](#linux-versions-with-known-faults). We assume that this fault does not happen. Our model treats the physical addresses 0x2C000000 to 0x2C00FFFF and 0x3C000000 to 0x3C00FFFF as devices, so no page table and no page mapped in the program's address range may lie there.

What the theorem asks for is stated exactly in `Spec`, in `Gen.Image.lean` in the output directory. Our library states it in CertiFFI/Card/Entry/CallSafety/Claim.lean, for structs in StructClaim.lean and for a function with an array that calls others in ArrayCalls.lean beside it, and the definitions used there. A function that writes a struct has no `Spec` and no `Gen.Image.lean`. The program that checks the result writes the whole statement itself, from the claim in `Works.lean` in the same folder. `Called` asks for the code, the processor and the system. `Returns` and `Stops` ask for the return address. The definition for each form of the `certify` line asks for its arrays, structs, tables, stack frame and written memory. `At` in CertiFFI/Card/Walk/Region.lean, which `Called` uses, is only the part about the processor, the system and the code in memory.

**What we assume beside the theorem.** The theorem does not ask for these three points, because our model does not contain Arm's rules for them. The three points below are not the only assumptions of this kind. More are listed in [What you still have to trust](TRUST.md). They apply to every pass, unless an item there says otherwise. Two examples: our Arm model assumes more order between memory accesses than Arm guarantees, and a real chip can have faults that our model doesn't have.

- **Memory type.** Every page that the function uses is normal cached memory that all cores share (Write-Back, Inner Shareable), and so is every other mapping of it, also Linux's own. Memory that a device driver hands out is often not of this kind. All pages also have the same memory attributes, see "Memory of the whole process" above.
- **Code that the program loaded itself.** If the program itself put the code into memory, for example with its own loader or unpacker, it must have called `__builtin___clear_cache` on it before the call.
- **Page tables and system registers.** Linux follows Arm's rules for them, for example for the Contiguous bit, for tables that several cores share, and for changes to them. We know of one fault against this, see [Linux versions with known faults](#linux-versions-with-known-faults). We assume that it does not happen.

The examples show that the assumptions can hold together. For a straight-line scalar function they run one input. An array reduction runs on an empty array and a singleton. [Value-dependent loops](#value-dependent-loops) have separate cases for scalar and array inputs. A record fold runs the empty case and two single-row cases with matching and nonmatching selectors. For an element-wise write the examples use empty and two-element arrays. With `disjointOrSame` they also test a two-element update in place. An overlapping add runs three words with live reads, and the fixed case runs one four-word array. A search runs an empty input, one that stops at its second element and one that is read to the end. A function on structs runs with every struct present, and once for each combination of `or null` arguments that are 0. For a function that calls others, the tool builds one start state that meets the conditions. If the function takes an array, this array has at least one element in that state.

**Linked memory, only in a proof by hand.** A `certify` line can't describe nodes that point to each other. The claim `Memory.ShapeCertified` can, for a function that only reads them, see [the handbook](by-hand/shapes.md). The check command prints the nodes in words, and the condition on them as the author wrote it. The theorem then assumes more: every link is NULL or holds exactly the address of a node of the kind that the description names, and every node, also one that the function never reaches, can be read, begins at a multiple of its alignment and ends at or below 2^55. A damaged link or a wrong length is outside. Nobody compares the description with your C structs. Nobody checks whether the condition leaves out calls that you need, and Lean needs only one call that meets it.

**Tables and texts of the program file, only in a proof by hand.** With `--constant` the check command of [the handbook](by-hand/program-data.md) compares the bytes in the statement with those in the program file. The theorem then assumes one thing more: when the function starts, these bytes still stand in memory at their address, and the program can read them. The program itself, its start code or a debugger can change that. Nobody checks it.

## Interrupted runs

In every run the tool also tries to prove a second theorem for each function. Acceptance builds it from the claim of the library that the certificate was compared with. This works for every form of the certify line, also for functions that read or write structs, but not for every instruction. It is about a function that is called as its certificate allows, on a GB10 running Linux at EL2. Under the conditions below, however often a timer or device interrupt or a page fault stops the call, if it returns, then at its first return it has the certified result: the same registers and the same contents of its code, arrays, structs, tables and stack as the run without interruptions. Whether it returns or not, the function itself changes no byte outside the area that the certificate lets it write. The theorem looks at the memory between any two of its instructions and where an interruption begins. This is about bytes that the program can read.

"The same registers" are X0 through X30, SP, PC, the condition flags, DIT, SSBS, BTYPE, IL, FPCR, FPSR, the thread pointers and the low 128 bits of V0 through V31. The upper parts of the SVE registers are not promised. "Changes a byte" is about values: storing the value that is already there does not count.

The theorem also speaks of a call that has not returned yet. Such a call has completed at most as many instructions as the certified run, and in the same order. Between two of its instructions, its registers and the declared memory are as they are at one point of that run. If an instruction was cut off, some of the bytes that it writes may be written already. Before the first instruction has completed, BTYPE may differ, too. The theorem does not say that an interrupted call returns: Linux need not let the thread run again. It says nothing about time, about memory outside the declared parts, about hardware errors (SError) or fast interrupts (FIQ). It does not cover a run in which the function makes a system call.

If the tool can't write this theorem for a function, the pass message says so and, if it can, names the instruction. The certificate for runs without interruption still holds.

**What it assumes.** Everything that `f.certified` assumes must hold at entry. Everything under "Processor and system setup" applies, at entry and again after every interruption. In addition:

- **The models fit the real machine.** The processor runs each instruction as the Arm model describes and orders memory accesses as the Arm memory model allows. Between the function's instructions, Linux does only what our kernel model describes. We also assume that a write by others at the same moment as an instruction of this thread has the same effect as one just before or just after that instruction. `f.certified` is a statement about the model alone. This theorem is about real executions, so it needs these assumptions as well.
- **A GB10 with the settings that the theorem lists.** The core and its firmware must have these settings. They are part of `Entry`, which is named at the end of this list. `ChipPremises` alone is not the full list. A few of them we read on our own GB10, for example the type of each core. Others come from Arm's manuals or from what Linux reports. Some only the firmware itself can read, so neither you nor we can check them. One of these is that the firmware leaves ordinary interrupts to Linux (SCR_EL3.IRQ = 0). We expect this, because Linux receives its timer interrupts, but that is not a proof.
- **Page faults during the call.** The theorem that a pass gives you asks that everything is in memory at the start (see [What a pass means](#what-a-pass-means-and-assumes)). It then covers page faults on pages that Linux takes away, or makes read-only, during the call. If pages may be missing at the start, see "Pages that are missing at the start" below.
- **Loads and stores that are stopped halfway.** We assume that an interrupt never stops a load or store halfway. If a page fault does, we assume three things. The registers that the instruction loads still hold their old values. The address register does too, if the instruction changes it (`ldr x1, [x0], #8`). Each byte that it writes holds its old or its new value. Arm does not promise all of this. The instruction runs again afterwards.
- **Memory.** The declared memory is the code, arrays, structs, tables and stack. Every byte of a struct counts, also a field that the function does not read. So a lock or a counter in the same struct must not change during the call either. No byte of it can be reached through a second address if either address is writable, apart from tagged forms. No byte that the program can reach is part of a page table in use.
- **Only ordinary RAM in the whole process.** This holds at entry and during the call, for every page mapped in the program's address range, also one that the program may not access. A process with a device mapped anywhere, such as GPU or driver memory, is outside this theorem. The pages must also have the same memory attributes, see "Memory of the whole process" above.
- **Instruction fetch.** During the call, no instruction of the function, or of a function that it calls, is mapped by a page-table entry for which the Arm architecture leaves the behaviour open. For this, the code must lie in an ordinary executable mapping (program file, library, or normal memory), not in a device mapping, and nobody changes the protection of this mapping during the call.
- **Linux gives everything back.** After every interruption the function continues with the same registers, the same contents of the declared memory, the same permissions of its mappings and the same values of the hidden processor settings that the theorem compares. SCTLR_EL1 and TCR_EL1 are not among them, because they don't control the program when the kernel runs at EL2. This is an assumption: it rests on reading the Linux source, and nobody has measured it. In particular, the thread must not move to a core where the hidden settings differ. The GB10 has two kinds of core, and we haven't compared all of these settings between them. The permissions of a mapping are what the program asked for. Linux may still make a single page read-only for a time, see "Page faults during the call".
- **Page tables.** The proof reads the current page tables on every access, also after an interruption. See "Model" above.

The exact conditions are `Entry` and `Physical` in `CertiFFI/Card/Entry/Interrupted.lean`, `Others` in `CertiFFI/Card/Interrupt/Entry/Shared.lean` and `Fetches` in `CertiFFI/Card/Interrupt/Entry/Actual.lean`. The lists above and below describe them in words. Where the words and these definitions differ, the definitions decide. The second theorem of a pass has the form `InterruptibleFrom` in `CertiFFI/Card/Entry/InterruptedTwin.lean`. For a start with everything in memory it gives `Interruptible` in `CertiFFI/Card/Entry/CallSafety/InterruptedClaim.lean` (by `InterruptibleFrom.own`). For functions that write a struct, we have not yet checked with a test that their theorem has this form.

**What you must make sure of during the call.**

- No signal handler runs on the thread that makes the call, nobody traces it, and no uprobe, hardware breakpoint or watchpoint is set on it.
- Nobody else changes the declared memory, and nobody except Linux itself changes its pages or their permissions. The declared memory contains the code of the function. Other threads, other processes and devices may write to any other memory between two instructions of this thread, also to memory that the program can read. Other threads may map and unmap other ordinary memory. No thread may map device memory, such as GPU memory, or a new executable page with BTI. For example, `dlopen` of a library that was built with BTI does that. Nor may a page of such a library, or of the program itself if it was built with BTI, come into memory during the call if it was not there when the call began. Linux loads these pages only when they are first used, so this can happen when another thread first runs a part of the library or program. `readelf -n` on the file shows whether it was built with BTI. In general, no executable page anywhere in the process may have a different BTI mark during the call than at the start; a page that was not in memory then counts as unmarked. This also excludes `mprotect` with PROT_BTI, the first use of memory that was mapped with PROT_BTI before the call, and code without BTI at an address where code with BTI was at the start. We assume that Linux keeps the conditions on the page tables above while other threads do this. If, before or after the call, another thread or process writes memory that the function uses, it must be handed over properly, as described under "Nobody else changes the memory" above.
- The call is not inside a restartable sequence (rseq), and the declared memory does not contain the thread's rseq area.
- Nobody unmaps, re-protects or truncates the declared memory or its file. It was not given up with `MADV_FREE` and left unwritten since, and it is not in a `userfaultfd` range.
- No virtual machine has run on this computer since it was started. A virtual machine can leave a flag of the debug communications channel set on a processor core. This is a hidden setting, and the theorem needs it to be the same after each interruption as at the start of the call. We have not checked every other setting. The theorem may then no longer apply.

**What may happen to the page tables.** Linux or the processor may set the access flag in one of these page table entries. For the certificate, such a flag counts as a change if the call uses the entry (see "The result" in [What a pass means and assumes](#what-a-pass-means-and-assumes)); for this theorem it does not. Linux itself may also take pages away or make them read-only, see "Page faults during the call" above.

**Pages that are missing at the start.** Linux often brings a page into memory only when it is first used. The library has a theorem that carries the result over to such a start: `AbsentStart.interrupted` in `CertiFFI/Card/Entry/InterruptedTwinUse.lean`. The tool does not apply it for you. A pass alone does not cover such a call. You, or your AI agent, must do this step in Lean for your function. The result is then the one described above, for a start at which pages of the declared memory, or all of them, are missing.

It assumes three more things about Linux:

- For the memory you declare, Linux gives permissions to whole pages, and the tag (the top byte of an address) changes neither the permissions nor the stored contents.
- Linux sets the processor to ignore the tag of user addresses.
- If a page of the declared memory is not in memory at the start, its contents are already fixed: what the program wrote, the bytes of its file, or zeros. Linux brings in exactly these.

We take the first two from reading the public source of Linux 6.14 and 7.0. We have not read NVIDIA's own changes to it. For the third we know no single place in the source. We tried it on our GB10 with a few pages, which is not a proof.

You must make sure of the following. All conditions above still apply, except that the declared memory need not be in memory.

- All of the declared memory is mapped and readable when the function is entered. The code must also be executable. Memory that the function writes must also be writable, and not executable. `/proc/self/maps` shows this.
- No declared byte lies in a page beyond the end of its file. Such a page has no contents.
- No guard page (`MADV_GUARD_INSTALL`) lies in the declared memory. `/proc/self/maps` does not show guard pages.
- The whole stack frame already lies in a mapping that `/proc/self/maps` shows. For the main thread that is the line `[stack]`. A stack that still has to grow is not covered.
- If the program or library that contains the code was built with BTI, the pages with the code of the function, and of every function that it calls, must be in memory when the function is entered.
- No declared byte can be reached through a second address if either address is writable. This holds for missing pages, too. If it fails for one of them, the theorem says nothing about the call, and nothing warns you.
- The declared memory is not too large: 2^32 + (8 * pages + 1) * page size is at most 2^48, and at most 2 to the number of physical address bits. With pages of 4 KiB and 40 bits this is about 127 GiB.

If no declared page at all is in memory at the start, two settings of the address translation, `enabled` and `base` in `AbsentStart`, are further assumptions about Linux. Otherwise they follow from a page that is there. The exact conditions are `AbsentStart` in `CertiFFI/Card/Entry/InterruptedTwinStartConditions.lean`, and `Writable` in `InterruptedTwinSupply.lean` in the same folder for memory that the function writes.

There is one complete example, `tools/regressions/CallerAbsent.lean`: a function that calls another one and writes 32 bytes of stack, with neither its code nor its stack in memory at the start. It shows how the step is done in Lean. It does not show that such a run exists, and its machine is constructed by hand like those below. The library also has the parts for arrays that are only read. For structs and for arrays that the function writes, we have no example.

**Two worked examples.** We have worked examples for two small functions; in each, all these conditions hold together, for any number of interruptions. The first is `mov x0, x1; ret`, a function of two instructions that returns its second argument and uses no arrays, tables or stack; every interruption comes between the two. The second is a function that calls another one and uses 32 bytes of stack; every interruption comes inside the called function, before its second instruction. The examples show that the conditions don't contradict each other. They do not show that they can hold for a function that uses arrays or tables, or in a run with page faults. They also do not show that a real Linux system meets them: the machine in them is constructed by hand, not measured on a GB10. Its page tables and its description of the Linux process were first built for the signing program. A single return instruction (`ERET`), placed on a page the program can read, stands in for the whole Linux kernel, and from the second interruption on, the kernel gives back the same state each time. [What is proved](WHAT-IS-PROVED.md#where-it-stands) describes six more examples: four for the signer's comparator, one of them with a page fault, and two for the signing function. They are built from the same parts, so the examples are not independent: a mistake in those parts would sit in all of them.

### Linux versions with known faults

Some Linux versions have faults that can break a condition of the theorem for an ordinary program, above all that Linux gives everything back. The theorem stays true, but it says nothing about a run that such a fault hits. The first fault below also concerns the certificate itself. We compared these faults with the source of the versions named here, and we did not reproduce them. We know of more that need special circumstances, and there may be others. If your kernel is on the list, take one with the fix, or use the way out that the item names. The kernel of a distribution can have a fault or a fix that its version number does not show: look for the fix in its list of changes.

- **Outdated address translations: Linux 7.0 to 7.0.14 and 7.1 to 7.1.8**, and 7.0.0-1019-nvidia, the kernel of our own GB10. When Linux frees a page table, the processor may go on using it for a while. This can change the memory of any program on the machine, also during a call without interruption. It needs special circumstances; we don't know how often it happens. The program itself can't avoid it, also not by locking its memory. Fix: `478a1c3abebf`. Ubuntu's NVIDIA kernel has it from 7.0.0-1028.29. If you build this whole project on a GB10: by default the build works only with 7.0.0-1019-nvidia, so it stops after such an update. [Building and checking](BUILDING.md#read-this-first) names the two commands for that case. We have not tried them.
- **Wrong vector registers: Linux 6.8.0 to 6.8.11 and 6.9.0 to 6.9.2.** Under special circumstances, a program that moves between processor cores while Linux uses the vector registers itself gets back wrong values in V0 to V31. This matters also for a function that uses no vector instruction, because the theorem promises the low 128 bits of these registers. A way out, as we read the source, is to keep the thread on one core; we have not tested it. Fix: `e92bee9f861b`.
- **Old data from compressed swap: Linux 6.12 and later, in every version we looked at up to 7.4, if zswap is on.** A page that was overwritten with zeros can come back with its earlier contents. No released version that we looked at has the fix (`bf48a9b4fc64`). Until one does, switch zswap off, or lock the memory: memory that is private, not backed by a file, already used and locked with `mlock` is not swapped out. `cat /sys/module/zswap/parameters/enabled` shows whether zswap is on.

## What the signer's two functions give back

This section is about the comparison and the signing function in [What is proved](WHAT-IS-PROVED.md), not about functions that you check with the tool. If one of them returns and its claim covers the run, these have the same values at the return as at the start:

- the general registers X19 to X29 and the stack pointer SP,
- the processor settings FPCR, DIT and SSBS,
- the thread pointers TPIDR_EL0 and TPIDRRO_EL0.

**The claims do not say this for D8 to D15**, although the calling convention demands that a function gives them back. We looked at the instructions of both functions in the program file whose SHA-256 is in [programs.tsv](../CertiFFI/Programs/Signer/Evidence/programs.tsv), row signer-v2: neither uses a vector or floating-point register. But that is not part of the claims, and after an interruption it is Linux that has to give these registers back.

The claims also don't promise that X30, the flags, FPSR and the other vector registers keep their values. The signing function sets X1 to X18 to zero. For the comparison, the claims don't say which values X1 to X18 have at the return.

## Reading the result

**If you are an AI agent and use this tool for somebody.** The first sentence of your report says, in the words of the person who asked, whether the function does what they asked: yes, no, only if (name the condition), or not shown. The same paragraph says what the tool has certified, or that it has certified nothing. If you found that the function does something wrong, say there too what goes wrong, for which input, and how you know it, also when the tool refused the function. A pass alone is not a yes. It compares the program with your model, not with the request. If the message has a line that begins with `PROVISIONAL` instead of `PASS`, say in the same paragraph that the tool gave no pass, and why: the tool reports that Lean has checked the proof, but the tool's check for this form is not fully reviewed. Do not write that the function passed. Say also everything that this paragraph asks you to say after a pass. If the tool passed, say also that the certificate covers only runs that Linux does not interrupt. Say also that it does not cover a program in a virtual machine, as on many rented servers. If you don't know where the program will run, ask. If the pass message has a paragraph that begins with INTERRUPTED RUNS, say that interrupted runs are covered only if Linux gives back the registers, the memory and the processor settings after every interruption, and only under the other conditions in [Interrupted runs](#interrupted-runs), for example that nobody else changes the memory that the function uses, and no virtual machine since the computer was started. Say that it does not promise that an interrupted call returns. Say that signal handlers, system calls and debuggers are not covered, and point to this paragraph of the pass message. If the message has a paragraph that begins with NO RESULT FOR INTERRUPTED RUNS, say that the pass proves nothing about a call that Linux interrupts, and that on Linux this can happen at any time. In both cases say that the pass assumes conditions at the start of the call and during it that the tool does not test, and point to [What a pass means and assumes](#what-a-pass-means-and-assumes). If you name some of them, say that they are only a selection. One belongs in every report: the processor must have the feature FEAT_LSE2 and must not have FEAT_MTE2. Say also in a short report that a call during which a signal handler runs on the same thread is not covered, by neither theorem. Name the program file that you checked, with its whole sha256. Copy it from the pass message, don't type or shorten it. If the person uses another file, for example after a new build, or if you changed the function, say in the same paragraph that the pass is not about theirs.

Exit code zero is the only sign of a pass. With any other code there is no pass. After a pass, `result.json` has status `pass` and an `accepted` entry with the theorem, the model and the axioms. For a form that is not fully reviewed yet, at present functions that write a struct, a result that the tool reports as checked by Lean and acceptance ends with exit code 3 and status `provisional`. Its entry is called `checked`, not `accepted`, so that no script takes it for a pass. Its message begins with `PROVISIONAL`, not with `PASS`, and says what nobody but the author has reviewed. Do not treat it as a pass. After any failure there is neither entry, even if Lean had already built the author file.

The last step does not rely on the author file's own Lean session. A separate program reads the compiled modules of this run and sends every definition and proof in them to a new Lean kernel. It writes down the expected statement itself, with your model's name and the registers, bounds and overlap relation of your `certify` line, and asks the kernel whether the certificate proves exactly that. The definition of that statement, `Spec`, comes from the generator. You find it in `Gen.Image.lean` in the output directory. Lean also proves that `Spec` gives a claim of our library, with the registers, bounds and overlap of your `certify` line, and that this claim asks no more of the caller than `Spec` does. A function that writes a struct has no `Spec` and no `Gen.Image.lean`. The program that checks the result writes the whole statement itself, from the claim in `CertiFFI/Card/Entry/CallSafety/Works.lean`. The library's claims do not come from the generator. They are in `CertiFFI/Card/Entry/CallSafety/Claim.lean`, for structs in `StructClaim.lean` and for a function with an array that calls others in `ArrayCalls.lean` beside it. Four details are still filled in by the generator: the number of steps, from which register on the registers are kept (X18 at the latest), whether a table may start at any address, and for a function that calls others, which functions must be loaded. Lean proves the claim with these details, but you did not choose them. The second theorem, about interrupted calls, is not compared in this way. The same program writes its statement itself, from that claim of our library with the same four details. Apart from them, this statement does not come from the generator either. If a function has no claim of our library, the tool stops. The address and the instructions are compared: a second reader, which shares no code with the generator, takes them from your binary again, and the kernel checks that both readings agree. Both readers trust the binary's symbol table for the address and size of the function. The program also collects the axioms from the same data and allows only `propext`, `Classical.choice` and `Quot.sound`. This step checks the proofs again. In tests of functions that write arrays, the final check took 1.8 to 4 minutes. It maps several GB of library files and needs about 3 GB of memory of its own. If the run ends without a message, look for an out-of-memory stop.

| Where it stopped | Meaning and next step |
| --- | --- |
| Inventory | Check the full commit, tracked changes, input files and output location. |
| Declaration | Check the layout, argument types, distinct registers, frame and proof syntax for the selected pass. |
| Author syntax | The message gives the line that is not allowed. See "What an author file may contain". |
| Generation (ELF or symbol) | Check architecture, static linkage, symbol name and size, section flags, mapping and relocations. |
| Generation | Read `reason` in `result.json`. A structured gap also identifies the instruction, phase and any available paths. Match access width and bound to the listing. Report unsupported instructions or control flow with that path. |
| Witness generation | The concrete placement or example inputs cannot be constructed. Check the reported address interval and layout. |
| Toolchain | Check the pinned versions using `lake --version` and `lean --version`. |
| Gen.Paths or Gen.Image | Read the message first. The types in your `certify` line may not fit the code, the program may be wrong, or it is a build problem or a limit of the tool. In the last two cases save the log and generated Lean for the tool owner. |
| Author | Read the compact error or `Author.log`. Check the model first. For a true residual equality try a pure pass-2 proof. |
| Model | The message names what is wrong in the model, for example a number that does not fit its type, a definition with the name of a library definition, or an instance that is not the library's. For an instance: remove it, or define the operation as a function and call it by name. |
| Gen.Cases, Gen.Witnesses or acceptance | No certificate was accepted. Read `reason`. If it names your model, remove what the model takes from the generated program. Otherwise keep the output directory and report the failing command. |
