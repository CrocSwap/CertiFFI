# Programs and libraries that Linux loads at any address

Linux normally loads most installed programs, and shared libraries, at another address on each start. `readelf -h` shows the type DYN for such a file, and EXEC for a program with fixed addresses. The commands `listing`, `paths` and `check` read files of both types. For DYN the theorem holds **for every load address**.

`certify` still refuses these files, so there is no pass. The command `memory` reads them if you put `anywhere` into the description, see [memory.md](memory.md#signed-return-addresses-and-any-load-address). What it refuses, you write by hand, as in the example. A function name with `from` (chapter 1) works here, too, including behind `--assumed` with the [joint claim](joint-claim.md#when-a-symbol-is-missing).

**Only for functions that use nothing but their arguments, the memory that these point to, their own stack, and constant tables or texts of the file.** Not variables in the file, not the stack guard, and not the address of another function: `listing` refuses such a function and names the instruction. Your function may call functions of the same file, see [Called functions](#called-functions). Without calls and without a table this leaves few functions: in `/usr/bin/bash` 68 of the 1,671 that the file names. Tables add little for installed packages. In 300 programs and libraries of Ubuntu 24.04 with 120,342 functions, `listing` writes the Lean text of 14,933 without a call and without a table, and of only 7 more with a table. Another 691 read a table but also sign their return address, and that does not work together yet. A Lean text does not mean that the function can be proved. Tables help with files that you build yourself without branch protection. For a table or a text give `--constant NAME` to `listing`, `paths` and `check`, see [A table of the file](#a-table-of-the-file).

**If the file is built for BTI, only direct calls are covered.** `readelf -n` shows it, and `check` says it in its first lines. Then the theorem covers only a direct call (`bl`) in the same file. It does not cover a call through a function pointer or through the loader's table, and that is how other files usually call a shared library. On one computer with Ubuntu 24.04, 2 of 2,506 installed programs and libraries were built that way, both of them libraries.

The example is [unset](examples/unset): it reads a number behind a pointer and compares it with -1. The program is [unset.c](examples/unset.c). The example with a table is [hexdigit](examples/hexdigit), from the shared library [hexdigit.c](examples/hexdigit.c).

## What is different

Three claim texts are new: `Anywhere`, `FrameSigned` and `WorksSigned`. Read them once, as you read the others. They stand in `CertiFFI/Card/Entry/CallSafety/Anywhere.lean`.

**1. The statement** begins with the load address:

```lean
theorem result : Claim.Anywhere fun base => Claim.Memory.WorksSigned (code base) [] [Ticket] ... := by
  intro base page small plan E s l good det start ⟨sign, user⟩ ...
```

`base` is the distance by which Linux moves the file: the address in memory is the address in the file plus `base`. The proof gets two facts about it: it is a multiple of 4096, and it is below 2^54. `listing` writes `code` as a function of `base`, and `paths` writes `image` that way. The step proofs need nothing else: in `path0.body` give `(img := image base)`.

`check` takes only this form. Directly behind `Claim.Anywhere` stands one of these claims:

| Your function | Claim |
|---|---|
| numbers only | `Claim.Scalar`, `Claim.Exact` |
| numbers and its own stack | `Claim.Frame` |
| the same, and it signs its return address (`paciasp`) | `Claim.FrameSigned` |
| structs and arrays | `Claim.Memory.Works` |
| the same, and it signs its return address | `Claim.Memory.WorksSigned` |
| any of these that reads tables or texts of the file and does not sign | `Claim.Memory.WorksWith`, see [A table of the file](#a-table-of-the-file) |

Almost every function of an Ubuntu package signs its return address. Then the proof gets two more facts, `sign` and `user` above. The steps of `paciasp` and `autiasp` need them. They are conditions of your theorem: read [Branch protection](../MATRIX.md#branch-protection), and name them in your letter.

**2. Your own conditions can't speak of the load address.** Otherwise a theorem could hold for one address only and look as if it held for all. So `check` refuses if:
- `base` stands anywhere but in `code base` and in the list of called codes (in `WorksWith` it is also the second argument),
- `allowed` uses the state in another way than `Claim.arg bits s r` with a number r from 0 to 7. Definitions of your own are opened and read, too,
- `blocks`, `arrays` or `inputs` name another register than x0 to x7, or there are more than 64 blocks and arrays,
- the fields (`parts`) of a block are not in order, overlap, reach beyond its end, or have another size than 1, 2, 4 or 8 bytes. Each must start at a multiple of its size. Write a field of 16 bytes as two of 8, and one at an odd place as single bytes,
- a pointer or a length is read from memory, but no block that you declare has it as a field and is read. One other form is allowed: the first element of an array says how long the array is, and the array has at least this one element,
- `stack` or `frame` is not a number, or `frame` is above 8 MiB.

**3. The example must be small.** `Example.can_hold` shows a call that meets all conditions. It uses the load address 0x10000000, and the stack and all blocks and arrays together may have at most 8 MiB. That is what `Small` says in its type. `check` prints the whole type if yours is another one. Why: a claim could ask for an array so large that no room is left for the program, and it would then say nothing about any call. This shows it for one load address, not for all. The example also shows one call only. So take an ordinary one: no null pointer, and at least two elements in each array.

**4. Every run.** `always` of [every-run.md](every-run.md) works here, too, for each load address. That page shows how to write it. Every.lean has it also for `FrameSigned` and `WorksSigned`. Nobody has tried `interrupted` with these files, and for the two signed claims there is no such theorem.

**5. If the kernel can't decide something about `base`,** say first what it is about. `base` is a variable, and `decide` works only without variables. Example: `(show Layout.retOK Steps.unset.listing 8 = true by decide +kernel)` in place of `by decide +kernel`.

## A table of the file

Read part A of [program-data.md](program-data.md) first: how to find the table, and how to see that it is constant. Then these things are different:

- **The commands.** Give `--constant NAME` to `listing`, `paths` and `check`, the same each time. `listing` then takes an `adr`, or an `adrp` with the `add` or the load that belongs to it, if the address lies in a table that you named. At most 7 instructions may stand in between, no branch among them, and none that names the register.
- **The claim.** `Claim.Anywhere fun base => Claim.Memory.WorksWith [] base [table] (code base) [] blocks arrays …`. Both `[]` stay empty. In `def table : Constant := ⟨0x530, [48, 49, …]⟩` the number is the address that `readelf -sW` prints, without the load address. In memory the table lies at `base + 0x530`. Import `CertiFFI.Card.Entry.CallSafety.AnywhereConstants`.
- **The address.** `adrp_add_moved`, `adrp_off_moved` (a load directly behind `adrp`) and `adr_moved` in that file say which address the register holds. Their premise `file` speaks of the file only: `by decide +kernel`. `FileData.at_entry` gives `span…` and `perm…` for a load from the table.
- **`value` and `steps`,** too, may use the state only as `Claim.arg bits s r` with a number r from 0 to 7.
- **The example** says `SmallWith` in the place of `Small`: at most 16 tables, and a stricter limit on the sizes. The stack and all blocks and arrays count once, and once more for each table; the code and the tables count, too. `check` prints the whole type.

`check` compares the bytes with the file, as for a program with fixed addresses. It refuses `--constant` here together with `--any-address`, `--callee`, `--assumed`, `--library` or `--never`, and in a function that signs its return address. The [joint claim](joint-claim.md) has room for a function that signs, and for one that calls others: give `--joint`.

**What the statement leaves out.** It speaks only of load addresses at which the code and the tables don't overlap the caller's memory or the stack. `check` does not count how many addresses that leaves for a call. With the limit in the example only few are left out, but the statement has no such limit: with very large blocks and many tables, few addresses or none can be left.

## Called functions

Give `--callee NAME` to `paths` and `check` for each function that yours reaches, also through other functions. Each needs its own four files, as [chapter 11](README.md) says, and its statement, too, begins with `Claim.Anywhere fun base =>`. The command `memory` can write the statement and the steps over the calls for you, see [memory.md](memory.md#signed-return-addresses-and-any-load-address).

```lean
theorem result : Claim.Anywhere fun base =>
    Claim.Memory.WorksSigned (OpenDoor.f.code base) [OpenDoor.g.code base] ... := by
```

- **The list** names every function that yours reaches, each once, written out in place and with the same `base`. All functions of a file move by the same distance.
- **The claim.** Only `Scalar`, `Memory.Works` and `Memory.WorksSigned` have such a list and can stand behind `Anywhere`. Take `WorksSigned` if your function signs its return address, or one that it reaches.
- **The call.** `SignedCall.callWorksSignedKeepKey` is the step over a call of a function with `WorksSigned`, `SignedCall.callWorksKeepKey` over one with `Works`. Both also prove that the signing key is still the same, which the `autiasp` behind the call needs. They are in `CertiFFI/Card/Entry/CallSafety/SignedCall.lean`. `callOK_shift`, `returnsToSigned_shift` and `allFit_moved` in `AnywhereCalls.lean` turn their conditions on the addresses into conditions on the file, and `by decide +kernel` proves those.

**Refused for now with the claims of this page,** each with its reason: a call of a function in another library (it goes through a stub, `@plt`), a call or jump through a register, a jump to another function at the end, a function that calls itself, a function that the loader chooses (`GNU_IFUNC`), and `--callee` together with `--constant`, `--never`, `--assumed` or `--library`. If you build the file yourself, `-fno-optimize-sibling-calls` avoids the jump at the end. The joint claim takes several of these, see [joint-claim.md](joint-claim.md).

## What you can tell the person

These are the words for `unset`. Change the names, the number of instructions and the address, and leave out the signing if your function has none.

> **For every load address.** The theorem holds for every load address that is a multiple of 4,096 and below 2^54. Linux places programs far below that. The 9 instructions of `unset` lie at 0x920 in the file.
>
> *Not proved, but trusted:* Linux and the loader place the whole file moved by one distance, a multiple of 4,096. (In a static program the start code of the program itself does the loader's work.) They write only to the places that the file names for this, and `check` has seen that none of them is code.
>
> *Not covered:* a call that runs other code. That can happen if Linux starts another loader, if the loader takes another library of the same name, or if another file takes over the name `unset`.

If the file is built for BTI, add under *Not covered*: "a call through a function pointer or through the loader's table".

## A program with fixed addresses that uses shared libraries

`gcc -no-pie` without `-static` makes such a program: `readelf -h` shows the type EXEC, and `readelf -lW` shows INTERP and DYNAMIC. Its own code always stands at the same address, so nothing on this page about the load address applies: write the statement as for a static program. `listing`, `paths`, `memory` and `check` take the file without another option.

- **Trusted, not proved:** the loader of Linux leaves this program at its addresses, and before the start it writes only to the places that the file itself names. The commands read all these places, and refuse if one of them lies in code or if they don't know an entry. `check` says this in its answer.
- **Not covered:** a process in which other code makes the pages of this function writable and changes them. Start functions of the program and its libraries, files from `LD_PRELOAD` or `LD_AUDIT`, and a debugger could do that. And if another file takes over the name of your function, a library that calls it by name can run other code.
- **Calls of other libraries aren't covered.** `paths` leaves out the ways to such a call and names the function, for example `puts`. If you use `--callee` for other calls, give `--never puts`, too. Your statement must exclude these runs by a condition, or your proof must show that the branch is not taken. `--callee` and `--library` don't take such a function: its code is not in this file. Without these options `check` does not refuse because of such a call; it only says that the code of `puts` was not compared.
- **The stack guard** of such a program stands in another library. There is no claim for it yet.
- **Variables** stand at fixed addresses, as in a static program, also one of a library that the linker has copied into the program, such as `environ`. Your statement must name the address and the contents.
