# Plain equations for OpenDoor paths

Use `plain` to prove a register or memory value near the end of a long path.
Give it the same arguments as `paths`. It passes them on to `paths` in a
temporary folder, including any `--library` and `--variable` options.

```sh
python3 -B -m tools.open_door.paths --elf mix.elf --function mix10 --cut 4 --out work
python3 -B -m tools.open_door.plain --elf mix.elf --function mix10 --cut 4 --out work
```

The second command writes only `work/OpenDoor/mix10/Plain.lean`.
Compile `Paths.lean` first, then `Plain.lean`. If you ran `states`, run
`paths` again first. `plain` stops if it finds the extra lemmas from `states`
because some names coincide.

## Reading the file

* `plainN` gives the result or branch test for an arbitrary input. The first
  occurrence of each distinct instruction word supplies its name. Lean checks
  constant shifts and masks here, before any long chain of states enters the proof.
* `pathK.afterN_g`, `_sp`, `_fl` and `_V` describe the registers, stack pointer,
  flags and memory after step N in terms of the immediately preceding state.
  They also cover fields the instruction leaves alone. A load uses the value
  supplied to the path. Its read condition still has to be proved for `body`.
* `pathK.guardN_iff` rewrites the branch premise of `body` for that way.
  For a flag test, mapping `condHolds` over the optional flags preserves the
  requirement that the flags be known.
* `stpPre` changes the stack pointer and clears the recorded flags. An
  ordinary `stp` preserves both. Each keeps the same register vector.
  `paciasp` and `autiasp` use the link register value supplied to the path.

In this loop, step 12 adds eight to register 2. The comparison at 13 leaves
the registers alone. Two rewrites reach the state before the addition.

```lean
import OpenDoor.mix10.Plain
open CertiFFI.Card.Walk.OpStep
open OpenDoor.mix10 OpenDoor.mix10.Steps.mix10
open path2
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
theorem increment (img : Image) (t : StateSnap) (d : BitVec 64) :
    (after13 img t d).g =
      (after8 img t d).g.setIfInBounds 2
        ((after8 img t d).g[2] + 8#64) := by
  rw [after13_g, after12_g]
```

## Each path as one step

```sh
python3 -B -m tools.open_door.steps --function mix10 --out work
```

This reads `Paths.lean` and `Plain.lean` and writes `Steps.lean`. `pathK.step` has the
conditions and the result of `pathK.body`, written with the start and the loaded values only.
If the function signs its return address, the conditions on the key and the link register x30 stay, too.
You need not trust this command: Lean checks each step. It stops at an expression that it
doesn't know, names the instruction, and goes on with the next path. `test_steps.py` runs
without Lean. See chapter 5 of [the handbook](../../docs/by-hand/README.md).

## Limits

The counts cover distinct words with an `afterN` in a generated path.
Returns, calls, separate vector steps and omitted ways have no such step.
Plain forms include 32 and 64 bit arithmetic, comparisons, conditional selects,
constant shifts, masks, pairs and common loads and stores with writeback.
Other forms such as `rev` keep the library expression.
Look for `-- No plain form` and the count at the end of the command.
Lean checks the equations. The function's specification and proof remain yours.
