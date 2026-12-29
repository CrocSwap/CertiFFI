# How to show that a claim is false

When a proof doesn't go through, there are two possible reasons: the proof is not finished, or the claim is wrong. An open goal does not tell you which. You can find out for certain: prove that the claim is false. You then have a theorem `¬ Claim`.

**When it is worth it.** Work out by hand what the function does with one input. If that differs from the claim, one of the two is wrong. If the claim doesn't say what the person asked for, change the claim. If it does, the function has a fault: tell the person. A proof that it is false is for the case that somebody else has to believe it, or that you do not trust your own reading.

**What you need**

1. An example call, as in `Example.lean`: a start state that meets every condition of the wrong claim. If no state meets them, the claim is not false. It is empty, and that is a different mistake.
2. Something about the same call that you can prove and that contradicts the claim.

## Way 1: the function returns something else

Prove the right claim first. Then use both claims for the same start state. A machine without interruptions has only one way to run, so both calls end in the same state:

```
theorem one_return {E : Env} {n m : Nat} {s t u : State}
    (a : Run E n s t) (ra : t.regs._PC = E.ret) (b : Run E m s u) (rb : u.regs._PC = E.ret) : u = t := by
  obtain ⟨xs, ks, os, path, _, each⟩ := b.path 0 (OSWitness.Standard.v1QuietK 1 0)
  exact (Claim.Run.only a ra 0 _ _ xs ks os u path (fun x h => (each x h).1)).2.1 rb
```

The library does not have this lemma; copy it into your file, with `import CertiFFI.Card.Entry.CallSafety.StepLimit` and `import OSWitness.Standard.V1CallLinuxDefs`. The rest is short:

```
theorem claim_is_false : ¬ Wrong := by
  intro claim
  -- 1. use the right claim for the example call: state t, result 11
  -- 2. use `claim` for the same call: state u, result 17
  -- 3. have same : u = t := one_return go stop go' stop'
  -- 4. so 11 = 17: `absurd eq (by decide +kernel)`
```

The numbers here are from a wrong claim about [sum](examples/sum), which takes the number of elements from `room` instead of `count`. Choose the input so that the two results differ. With the number of elements taken from the wrong field, `count` and `room` must be different, and the elements between them must not add up to 0.

**A register that does not stay.** The right claim usually does not say what is in a register that the function changes, so there is nothing to contradict. Prove the right claim once more with that register as the result: "x1 is `cap - 1` at the end". The wrong claim says that x1 is as before. In another example, x1 is 0 before the call and 16 after it.

## Way 2: the function touches memory that the claim does not name

Here the result may be right, for example if the claim lends 16 bytes of stack and the function uses 32. `Recorded` says that every access lies in the named memory. So one access outside is enough, and the first one is the easiest:

1. use `claim` for the example call and take `Recorded` from it;
2. `Recorded.visits` gives the list of instructions that ran, with the access of each;
3. the first instruction is a store at SP - 32;
4. show that this address is not in the 16 bytes, and not in the struct.

This needs no second proof of the function. It becomes long if the access comes late in the run.

## Way 3: the run comes to a call that the claim does not allow

A claim allows only the instructions of the functions that it names. If some input leads to another call, for example of `abort` or `__stack_chk_fail`, the claim is false. The complete example is [bytefar](examples/bytefar/False.lean), a wrong program from the page on the [stack guard](stack-guard.md#a-wrong-program-that-the-guard-misses):

1. prove with the step proofs that the run comes to the call, and after how many instructions (`reached`; there it is 122);
2. use `claim` for the example call. It gives a second run from the same state, one that returns;
3. two such runs go through the same states (`comparePaths`; copy it, the library keeps it private). So compare the two numbers of instructions. If the claim's number is smaller, the first run went on after the return address. If it is equal, the return address is the start of the called function. If it is larger, the claim's run went through the call, but `Recorded.visits` says that it uses only allowed instructions. None of the three is possible.

You need no result and no right claim for this. So the theorem can say more: false for every number of steps and every result.

## With the joint claim

`WorksJoint` promises an end with certain contents, reached through called functions that are only described. To refute it, take one state in which all premises hold. Prove with the step proofs where the run returns, and what stands in memory there. `firstHome` (JointVectorJump.lean) says that the run which the claim gives comes to the first return, too, and `Library.first_unique` that there is only one first return. So the two states are the same, and their contents must agree. `firstHome` is for one called function that makes no system call. In the example [keep](examples/keep/Example.lean), `not_zero` refutes in this way the claim that 0 stands at `*to` at the end.

## What such a proof does not say

- It says that this one claim is false. It does not say that the function is wrong, nor what the right claim is.
- A failed proof is not a proof that the claim is false. Neither is a `check` that refuses.
