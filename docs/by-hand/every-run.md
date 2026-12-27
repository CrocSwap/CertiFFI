# From "there is a run" to every run, and to interrupted calls

A claim text such as `ReadsBlocks` says: **there is** a run without interruption that ends with this result. Two stronger theorems follow from your finished proof. You prove nothing again about the instructions. Copy what you need from [Every.lean](Every.lean) into your `Proof.lean`, with its `import` lines.

| Theorem | It speaks of | It asks in addition |
|---|---|---|
| `always` | every run without interruption | nothing |
| `interrupted` | calls that Linux interrupts | `retryable [code] = true`, which Lean's kernel computes from your instructions, and the conditions on the processor, the memory and Linux named below |

Every.lean has both for `Scalar`, `ReadsBlocks`, `Frame`, `Calls` and `Works`. With `Scalar`, `Calls` and `Works` the list for `retryable` is `code` followed by the code of every function that it reaches. For `FrameSigned` and `WorksSigned`, the claims for functions that sign their return address, it has only `always`.

## Every run

```lean
theorem every_run : type_of% (Every.ReadsBlocks.always result) := Every.ReadsBlocks.always result
```

If the statement begins with `Claim.Anywhere`, the theorem is about each load address:

```lean
theorem every_run : type_of% (fun base page low => Every.WorksSigned.always (result base page low)) :=
  fun base page low => Every.WorksSigned.always (result base page low)
```

Write the name of your claim in place of `WorksSigned`.

`type_of%` takes over the statement, so that you don't have to write it out. Print it with `#check` and read it. **`check` does not show these two theorems.** A new kernel accepts them with the rest of the file, but you must put their statements into the letter yourself, from `#check`, and look at `#print axioms`. What you may tell the person, here for `draw` (with a stack or arrays, name these, too; for a function that signs its return address, also the two conditions of `CanSign`):

> Every run without interruption of a call that meets the conditions above returns after exactly 3 + 4 * count instructions, with this result: it cannot get stuck, run forever or return something else. This also holds if others write to memory meanwhile, as long as they leave alone what the call uses: its code, the struct and the page table entries for them. The number counts the function's own instructions. How long the system or other programs keep it waiting is not said.

"It cannot get stuck" is a statement of the model: the processor carries out the next instruction. The theorem speaks of the run up to its first return. If others write meanwhile, the registers and the bytes that the call uses are as stated; other memory is as the others left it.

If you use this theorem, the letter changes in two places: point 2 of chapter 11 ("there is a run") and the last paragraph ("This theorem speaks of one"). Name both theorems there, `result` and `every_run`.

## Interrupted calls

```lean
theorem interrupted_calls : type_of% (Every.ReadsBlocks.interrupted result (by decide +kernel)) :=
  Every.ReadsBlocks.interrupted result (by decide +kernel)
```

> If Linux interrupts a call that meets the conditions, however often, and the call returns, then it returns the same result, and the declared memory is as in the run without interruption. We assume that Linux gives back registers, memory and settings after every interruption. [MATRIX.md](../MATRIX.md) names Linux versions with a fault that can break this. Signals are not covered. The theorem does not say that the call returns. We have shown a start state, but no machine with interruptions, for this example.

- **Which interruptions:** timer and device interrupts and page faults, any number, anywhere in the call. Not covered: a signal handler on this thread, a system call, a debugger that changes registers, a virtual machine, and an interrupt that is already pending when the function is entered.
- **The declared memory** is chosen by whoever uses the theorem. It must contain the code and the struct. It may be more, and then the conditions on Linux and on the memory hold for all of it.
- **The conditions stand inside `Interruptible`,** so your theorem's own list doesn't show them. Name them in the letter: a GB10 core with the settings that the library lists, Linux at EL2, the declared memory is ordinary RAM, a writable byte of it has no second mapping, and Linux gives back the same registers, the same bytes and permissions, and the same machine settings. This rests on reading Linux. Nobody has measured it. The full list is in [MATRIX.md](../MATRIX.md).
- **The number of instructions** counts the run without interruption (if `Works` names no number, neither do these theorems), not Linux's own instructions and not an instruction that starts again.

**The start state.** `OpenDoor.draw.Example.entry` in [Interrupted.lean](Interrupted.lean) shows that the conditions at the start can hold together, for the start state of `draw`. The general theorem `entryHolds` serves every start state that is built as in chapter 10. It asks for three facts about your `mapping`, which the kernel computes. What Linux gives back at each interruption is a second thing, and no example here shows it.

**Never write** "safe under interrupts", "always returns", or "memory unchanged" without the word "declared".
