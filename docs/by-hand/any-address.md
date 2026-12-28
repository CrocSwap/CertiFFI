# Programs and libraries that Linux loads at any address

Linux normally loads most installed programs, and shared libraries, at another address on each start. `readelf -h` shows the type DYN for such a file, and EXEC for a program with fixed addresses. The commands `listing`, `paths` and `check` read files of type DYN, and static programs of type EXEC. For DYN the theorem holds **for every load address**.

`certify` still refuses these files, so there is no pass. The command `memory` does not read them yet: write the statement by hand, as in the example.

**Only for functions that use nothing but their arguments, the memory that these point to, and their own stack.** Not their own data in the file (constants, tables, variables, the stack guard), not the address of another function, and no calls. `listing` refuses such a function and names the instruction. This leaves few functions: in `/usr/bin/bash` 68 of the 1,671 that the file names.

**If the file is built for BTI, only direct calls are covered.** `readelf -n` shows it, and `check` says it in its first lines. Then the theorem covers only a direct call (`bl`) in the same file. It does not cover a call through a function pointer or through the loader's table, and that is how other files usually call a shared library. On one computer with Ubuntu 24.04, 2 of 2,506 installed programs and libraries were built that way, both of them libraries.

The example is [unset](examples/unset): it reads a number behind a pointer and compares it with -1. The program is [unset.c](examples/unset.c).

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

Almost every function of an Ubuntu package signs its return address. Then the proof gets two more facts, `sign` and `user` above. The steps of `paciasp` and `autiasp` need them. They are conditions of your theorem: read [Branch protection](../MATRIX.md#branch-protection), and name them in your letter.

**2. Your own conditions can't speak of the load address.** Otherwise a theorem could hold for one address only and look as if it held for all. So `check` refuses if:
- `base` stands anywhere but in `code base`,
- `allowed` uses the state in another way than `Claim.arg bits s r` with a number r from 0 to 7. Definitions of your own are opened and read, too,
- `blocks`, `arrays` or `inputs` name another register than x0 to x7, or there are more than 64 blocks and arrays,
- the fields (`parts`) of a block are not in order, overlap, reach beyond its end, or have another size than 1, 2, 4 or 8 bytes. Each must start at a multiple of its size. Write a field of 16 bytes as two of 8, and one at an odd place as single bytes,
- a pointer or a length is read from memory, but no block that you declare has it as a field and is read. One other form is allowed: the first element of an array says how long the array is, and the array has at least this one element,
- `stack` or `frame` is not a number, or `frame` is above 8 MiB.

**3. The example must be small.** `Example.can_hold` shows a call that meets all conditions. It uses the load address 0x10000000, and the stack and all blocks and arrays together may have at most 8 MiB. That is what `Small` says in its type. `check` prints the whole type if yours is another one. Why: a claim could ask for an array so large that no room is left for the program, and it would then say nothing about any call. This shows it for one load address, not for all. The example also shows one call only. So take an ordinary one: no null pointer, and at least two elements in each array.

**4. Every run.** `always` of [every-run.md](every-run.md) works here, too, for each load address. That page shows how to write it. Every.lean has it also for `FrameSigned` and `WorksSigned`. Nobody has tried `interrupted` with these files, and for the two signed claims there is no such theorem.

**5. If the kernel can't decide something about `base`,** say first what it is about. `base` is a variable, and `decide` works only without variables. Example: `(show Layout.retOK Steps.unset.listing 8 = true by decide +kernel)` in place of `by decide +kernel`.

## What you can tell the person

These are the words for `unset`. Change the names, the number of instructions and the address, and leave out the signing if your function has none.

> **For every load address.** The theorem holds for every load address that is a multiple of 4,096 and below 2^54. Linux places programs far below that. The 9 instructions of `unset` lie at 0x920 in the file.
>
> *Not proved, but trusted:* Linux and the loader place the whole file moved by one distance, a multiple of 4,096. (In a static program the start code of the program itself does the loader's work.) They write only to the places that the file names for this, and `check` has seen that none of them is code.
>
> *Not covered:* a call that runs other code. That can happen if Linux starts another loader, if the loader takes another library of the same name, or if another file takes over the name `unset`.

If the file is built for BTI, add under *Not covered*: "a call through a function pointer or through the loader's table".
