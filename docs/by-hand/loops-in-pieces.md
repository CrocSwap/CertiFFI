# A function with several loops, proved in pieces

`memory` gives you a theorem for each way through the code. For one loop you put them together by hand. With several loops, or loops inside loops, that is a lot of writing. The command `join` does it for you: you say what holds at each cut, and it writes one small goal for each way. The goals speak of lists and numbers, no longer of machine code.

Use it if the program is loaded at a fixed address, `memory` accepts the function, and it returns one number of 64 bits. It can't do these yet: a function that returns 32 bits or nothing, tables of the program (`constants`), a file loaded at any address, a signed return address, vector registers, assumed functions, `--never`, and the joint claim. For them put the ways together by hand, see [memory.md](memory.md).

The example is `nested`: a loop over an array, and in it a second loop that may end early.

```c
u64 nested(const u64 *d, u64 n, u64 w) {
    u64 s = 0;
    for (u64 i = 0; i < n; i++) {
        u64 t = d[i];
        for (u64 j = 0; j < w; j++) { if (t & 1) t = t * 3 + 1; else t >>= 1; if (t == j) break; }
        s ^= t;
    }
    return s;
}
```

## 1. Choose the cuts

Every loop needs a cut. `listing` writes the file `DIR/OpenDoor/nested.json`, and `cuts` reads it and proposes them. F is your program file, DIR a folder for the results:

```
python3 -B -m tools.open_door.listing --elf F --function nested --out DIR
python3 -B -m tools.open_door.cuts DIR/OpenDoor/nested.json
--cut 5 --cut 12
```

The line is a proposal. It leaves at most 16 ways from each cut and 400 in the function; if it finds no such cuts, it says so, and you choose them by hand, one in each loop. You may always add more. Give the same cuts to `paths` and `memory`:

```
python3 -B -m tools.open_door.paths  --elf F --function nested --cut 5 --cut 12 --out DIR
python3 -B -m tools.open_door.memory --elf F --function nested --cut 5 --cut 12 --memory nested.mem --out DIR
```

The file `nested.mem` says what the arguments are, see [memory.md](memory.md):

```
memory (d : roArray U64 @ x0 length n) (n : U64 @ x1) (w : U64 @ x2) returns U64 @ x0
```

In code of more than 150 instructions without a branch, `paths` and `memory` set cuts of their own if you set none there. `join` takes them, but it asks for a condition and a rank at each of them, as at yours. `--only-my-cuts` leaves them out; Lean then needs longer.

## 2. Let `join` write the files

```
python3 -B -m tools.open_door.join DIR/OpenDoor/nested/Memory.lean --out DIR/OpenDoor/nested
```

| File | What it is | Who writes it |
|---|---|---|
| `Author.lean` | the model, and for each cut N a condition `condN` and a number `rankN` | you fill in each `_` |
| `Pieces.lean` | for each cut a list of what is to be shown, and the proof that this is enough | the tool; don't change it |
| `Proof.lean` | the goals, already split into the ways, and `theorem result` | you fill in each `?_` and each `exact _` |

You can run it again at any time: it never writes over `Author.lean` or `Proof.lean`. If `Memory.lean` has changed so that other goals come out, it says so, stops and writes nothing. Then give another folder with `--out`, and copy your model, conditions and proofs into the new files, as far as they still fit.

From one cut `join` follows at most 64 ways, the ways behind a call included. If there are more, it stops and says behind which cut you should put another.

## 3. Write the model, the conditions and the ranks

**The model** is what the function returns, written as you would explain it, without registers. Try it on numbers before you prove anything: run the program on some inputs, and compare.

**`condN`** says what is true each time the code comes to instruction N. `m0`, `a1`, `a2` are the memory and the arguments at the call; `m`, `x0`, `x2` and so on are what is there now. The comment above each one proposes facts that hold on every way there. What you must add is the sentence that carries the result: *what the function still has to do from here gives the model's answer.* For the outer loop of `nested`:

```lean
  m = m0 ∧ x2 = a2 ∧ x6 = m.d.length ∧ x5 < m.d.length ∧
  model m0 a1 a2 = total x2.toNat (m.d.drop x5) x0
```

In words: the memory is the old one, x5 is a place in the array, and the answer is the total of the rest of the array, starting from x0.

**`rankN`** is a number that gets smaller on every way from one cut to another. It shows that the loops end. For a loop in a loop: (rounds of the outer loop that are still to begin) × (rounds of the inner loop + 1), plus the rounds left in the inner loop. At the outer cut nothing is left inside. In `nested`, x5 counts the outer rounds, x3 the inner ones, and x2 is the number of inner rounds:

```lean
rank5  := (m.d.length - x5) * (x2.toNat + 1)
rank12 := (m.d.length - (x5+1)) * (x2.toNat + 1) + (x2.toNat - x3.toNat)
```

The `+ 1` is what makes the step into the inner loop smaller, too: one outer round less is worth more than all rounds of the inner loop.

**The start of the function** counts as cut 0. `cond0` says what is true at the call, and `rank0` must be larger than the rank at every cut that is reached from there; for `nested`: `m0.d.length * (a2.toNat + 1) + 1`. In `Proof.lean`, `ready` asks you to show `cond0` from the arguments alone; the lengths of the arrays are given there.

## 4. Prove the goals

There is one theorem `openN` for each cut. For each way it asks that the condition at the next cut holds again and that the rank is smaller, or, at a return, that the value is the model's. Most of them end with `omega`, `simp` or one lemma about your model.

If a goal is false, look at the condition first: usually it says too little about a register, or it is true only from the second round on.

## 5. What decides

One file is still missing, `Example.lean`: give the `memory` command of section 1 once more with `--example` behind it, and it writes the file. Then run the check command of [chapter 11](README.md). It finds `Author.lean` and `Pieces.lean` by itself. `check` compiles all files anew and judges the statement of `result`, as for every proof by hand. `join` is only a help for writing, and a fault in it can't make a false theorem true. But read `theorem result` and your model yourself before you give the answer: they are what is proved.

Three functions of our own were finished in this way and accepted by `check`: `nested` (10 ways, 77 lines by the author), a reader of numbers with three states (20 ways, 122 lines), and a function with twelve branches one after another (48 ways, 151 lines).
