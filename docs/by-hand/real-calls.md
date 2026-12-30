# Does your statement cover your real calls?

A proof can be right and still leave out the calls that your program makes. `check` can't tell you: it compares the proof with the statement and the statement's code with your program file, not the conditions with the calls that your program makes. Every condition in `blocks`, `arrays`, `inputs` and `allowed` can leave calls out, and some conditions stand there without a word from you: areas lie apart, and addresses are multiples of the size.

## Three questions for each statement

1. **Can one area lie inside another?** A caller passes `&r` and a pointer to a field of `r`. A block that will be freed holds the counter that is still written.
2. **Can an address be odd?** Fields of an ordinary struct are not the problem; those of a packed one, or of a struct laid over bytes from outside, are. So are plain bytes from a file or the network: a 2-byte number behind a 1-byte kind stands anywhere. Look at every load of 2, 4 or 8 bytes whose address comes from such data.
3. **Can two pointers lead to one object?** A caller who wants neither result passes `&unused` twice. In a list with one element the node before and the node behind are the same.

If the answer is yes, it is no fault of your proof, but the person must know. What you can do:

- **One area is written, the other only read:** name the pair in `meet`.
- **Both are written:** `meet` refuses the pair. Prove a second statement, in which the memory is one block and `allowed` says how the pointers belong together.
- **Odd address:** `--any-address`, see [Loads at any address](README.md#loads-at-any-address). It doesn't take every load, and not for every statement; that section says which. If yours isn't among them, the last point applies.
- **None of these:** say in the first lines of your answer which calls are left out, and how many of the real ones.

## Count it

Reading finds what you think of. Counting finds the rest. [realcalls.py](examples/real-calls/realcalls.py) stops your program at each call of the function, looks up every condition, and compares the end with your model. Change the three parts marked HERE. **Only run programs that you trust.**

The example is [reader.c](examples/real-calls/reader.c). `take16(r, value, count)` takes a 2-byte number out of a message, stores it in `*value` and adds 1 to `*count`. The conditions are those that one writes down first.

```
gcc -O2 -g reader.c -o reader
gdb -q -batch -x realcalls.py --args ./reader
```

```
   1421  calls
    302  meet all
      0  NOT r at a multiple of 8
      0  NOT value and count at multiples of 4
      0  NOT value outside *r
    476  NOT count outside *r
    469  NOT value and count are two objects
      0  NOT the text outside all three
    525  NOT r->at even
    302  these end as stated
```

A correct proof under these conditions would say nothing about 1,119 of 1,421 calls. All three questions have the answer yes here: one caller counts in `r.taken`, one passes `&unused` twice, and the messages have odd lengths.

**Then run it once with a wrong expectation,** to see that the counter notices anything:

```
WRONG=1 gdb -q -batch -x realcalls.py --args ./reader
```

Now 183 calls must end otherwise. The other 119 found no number left; for them the wrong expectation is the same as the right one. If nothing changes, your script compares nothing.

## What to write, and what the count doesn't show

Write: "Of N real calls M meet the conditions that we looked up; for K of these we compared the end", which program ran with which input, and **which conditions you did not look up**. Usually these are: whether the memory is present, how much stack is free, and whether a signal came.

- The input decides what you see. Take the program's own tests, and unusual input: empty, one element, after a reset, very long.
- A condition that no call breaks may still be broken tomorrow. The count is no proof.
- Calls that you make up in gdb are a good trial of the model. They are not real calls; count them by themselves.
- If the last line says STOPPED EARLY, the numbers are not all calls. For a signal that your program expects, put `gdb.execute("handle SIGUSR1 nostop noprint pass")` in front of `start`.
- The script sees an end only at a `ret` of the function itself. If it ends with a jump into another function, or never returns, fewer ends than calls are counted. Then set a breakpoint behind the call, in the caller.
- A function that the compiler has copied into its caller is not seen there.
