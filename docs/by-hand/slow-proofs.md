# When Lean does not come to an end: seven causes, each with its cure

Each was found by cutting a real proof until one line was left. The times are from one machine and only show the difference. None of the cures changes a statement. Causes 1 to 5 were found in proofs that the tool wrote; the same lines can stand in a proof by hand.

**1. One step proved for the real registers.** Lean unfolds the whole chain of states behind them.
- Slow: `have h := step_lemma (after9 img t).g; change _ = wanted at h`
- Fast: first `have stepEq := fun (r : Vector (BitVec 64) 31) => (show _ = r[1] &&& r[4] from step_lemma r)`, then `have h := stepEq (after9 img t).g`, then `rw` with the known values.
- A function with 38 steps: the proof stopped at Lean's limit after about 400 s; now 11 s.
- The same with `change`, `show` or `exact` on a goal that names a late state. Slow: `change condHolds 13#4 (FlagValue.arithmetic true (lo (after15 img t).g[6]) 0#32) = false`. Fast: first `generalize (after15 img t).g = v at h ⊢`, with `h` about `(after15 img t).g[6]`, then the `change` with `v[6]`.
- The time grows with the number of steps before: 1.7 s, 13 s and 44 s for three such lines in one proof, each later than the one before. So if one such line takes more than a second, write it in the fast form before you go on.
- Five theorems for ways of about 45 steps, stopped after 115 to 119 s each: with this one line, files of 4 to 6 s.

**2. A shift by a constant, with the wanted value given first.** Lean opens `x <<< 40` bit by bit, and each bit doubles the work.
- Slow: `show _ = b <<< 40 from congrArg (BitVec.setWidth 64) (lemma ...)`
- Fast: `show _ = b <<< 40 from (congrArg (BitVec.setWidth 64) (lemma ...) :)`. The `( :)` makes Lean read the lemma first.
- By 3: 1.6 s both ways. By 20 or 40: limit after 12 s; now 1.3 to 1.7 s.

**3. A new state handed on without its type.** Lean then searches how the two states fit and opens the values of the whole path.
- Slow: `exact next_block (g := out.g) (fl := out.fl) cur snap ...`
- Fast: first `have typed : atSnap s ⟨out.g, s.regs.SP_EL0, out.fl, (initial s).V⟩ u := snap`, then `exact next_block ... cur typed ...`.
- NOT enough: `(show atSnap ... from snap)` or `(id (α := ...) snap)` inside the call. Measured: still no end after 180 s.
- One block of a loop: limit after 98 s; now 6 s.

**4. A model with many `let` lines given to `simp`.** `simp` copies each value to every place where it is used.
- First try `unfold code_value my_model; with_reducible rfl`. If both are written in the same steps, it takes 1 s. If not, it says no in 1 s.
- The function with 38 steps again: `simp` stopped at its limit, although code and model were the same in all 39 lines.
- Don't give a model the name of its own argument (`def m (m : ...)`). `unfold m` then means the argument, and a right model fails.

**5. A sum of three or more signed divisions given to `omega`.** The number of cases explodes.
- Split the decisions first, then `grind only` on the words:
```
(repeat' (split <;> (try simp only [*, ite_true, ite_false, not_true_eq_false, not_false_eq_true]))) <;> grind only
```
- A date function with /4, /100 and /400: more than 15 GB of memory; now 208 s, everything included.

**6. A fact about the memory used many steps after it was stated.** A step that changes only registers leaves the memory as it was, but Lean finds that out by unfolding every register write in between, again at each use.
- State the equality once, before the use, and rewrite all facts with it:
```
have view : (path0.out image t).V = t.V := by delta path0.out path0.after9 path0.after8; dsimp only
rw [← view] at mem rest h104
```
- NOT enough: `have view : (path0.out image t).V = t.V := rfl`. Lean first tries whether the two WHOLE states are equal, registers too. With six steps behind a call the whole file took 307 s with this line, and 43 s with the one below.
- The same without `delta`: `theorem snapV (g : Vector (BitVec 64) 31) (sp : BitVec 64) (fl : Option (BitVec 4)) (V : Bytes) : (StateSnap.mk g sp fl V).V = V := rfl`, and then `(snapV _ _ _ _).trans <| (snapV _ _ _ _).trans <| ...`, once for each step. If the state has a name from `let`, `clear_value` it afterwards.
- Which facts: all that name a memory: `mem`, `rest`, what the fields and the ARRAY ELEMENTS hold at the start, and what you stored yourself. The same for the stack pointer.
- Slow, too: `show ReadOK s u.V _ _ _` when the goal names the memory of a later state (13 s and 49 s). Fast: `simp only [after18, after17, …]` with all states in between.
- When: at each load, store, call, and at the return. After a store, carry the facts stated behind the store.
- How to see it: the lines up to the return are quick, and `exact` at the return takes minutes.
- One function with loads, stores and a call: 190 s, now 23 s. Most of it was ONE fact that was missing in the list behind `at`. So put every fact about memory that you need later into the list.
- After `sub sp` this can still fail: Lean accepts the step, and then the kernel runs out of memory. Then state the lemma for variables instead of real states (`snap_regs` and `snap_memory` in [one](examples/one/Proof.lean)). In one example 131 s and 7 GB became 14 s and 0.3 GB.

**7. Your files compile quickly, but `check` finds no end and says `not judged`.** A file that begins with `module` doesn't see the inside of every definition of the library. `check` sees all of them. So a `change` or `rfl` that Lean settles at once in your file can send the kernel into a very long computation in `check`. It can also use more and more memory, and then it looks as if the computer had too little.
- How to find the theorem: copy the file under another name, in the same folder. In the copy delete the line `module` and the word `public` in front of `import`, and make `@[expose] public noncomputable section` a plain `noncomputable section`. Compile the copy. If this is the cause, Lean stops with `(kernel) deterministic timeout` and names the theorem. Try `Proof.lean` and each file of your own that it imports. Delete the copies afterwards.
- We met it at `movk`. Slow: `change MoveWide.moveResult .MoveWideOp_K 0 65279 (rd64G 4 g) = _` on a goal with `moveWideG .MoveWideOp_K ⟨1,0,65279,4⟩ g`. Fast: `rw [movkX _ _ _ _ (by decide)]`, with the theorem `movkX` copied from [Values.lean](Values.lean).
- For another definition: open it by name with `unfold`, and choose the branch of its `if` with `ite_eq_left rfl`, in place of `change` or `rfl`.
- A function with 22 instructions: the theorem took 1.4 s with `module`. Without it Lean gave up after 63 s, and `check` was still at it after 14 minutes, with 14 GB. With this step opened by hand (`unfold`, then the branch) `check` came through all theorems in 113 s and 7.5 GB; it then refused that proof for the form of its statement, which has nothing to do with `movk`.

**`(deterministic) timeout at whnf` at the word `theorem`, also in a loop that only reads:** run `python3 -B -m tools.open_door.states --function NAME --out work` after `paths`. What it adds and how you use it stands in the table of chapter 12 in [README.md](README.md).

**An example with a large table takes more than 12 GB:** don't prove with `decide +kernel` that its bytes can be read. That walks the page tables again for each byte. `Mapping.rangeOK_of_readPagesOK` in `PlatformConstants.lean` asks only once for each page. With a table of 2048 bytes Lean was stopped at 12 GB before, and needed 5.6 GB after.

```lean
public import CertiFFI.Card.Entry.CallSafety.PlatformConstants
theorem range : mapping.rangeOK START SIZE = true := Platform.Linked.Mapping.rangeOK_of_readPagesOK (by decide +kernel)
```

The first line belongs to the imports. `mapping` is as in the examples; write numbers for `START` and `SIZE`.

**How to find the line:** put `sorry` after the first half of the proof and measure, then halve again. If you have several cores, try several cuts at the same time.
