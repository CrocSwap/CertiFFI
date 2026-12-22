# CertiFFI

**Prove that the program you ship does what it should, down to the machine code.**

When software is formally verified, the proof is usually about its source code. The compiler, the processor and the
operating system are taken on trust. But nobody runs source code. What runs is a compiled binary, on a real chip, under
an operating system that interrupts it whenever it likes.

CertiFFI proves things about that binary. It takes the actual Arm instructions in the file you ship and shows, in
[Lean](https://lean-lang.org), that running them gives the right answer.

## Why you might care

For most software, tests and code review are enough. For some, one wrong instruction means a forged signature, a leaked
key or lost money, and an attacker will go looking for it.

CertiFFI may be useful if you:

- **ship cryptography, wallets or signing software** and want assurance about the binary, not only the source;
- **depend on hand-written assembly or an optimizing compiler**, and don't want to take either on faith;
- **audit or certify security-critical code** and want claims that a computer can recheck;
- **do verification research** and want a worked example that goes all the way from mathematics to a real chip.

## Where it stands

**This is early, active work.** Here is what is and isn't done:

| | Status |
|---|---|
| **Comparing two 256-bit numbers** | **Proved.** This 35-instruction function sits inside a real signing program. Whenever it returns, the answer is right, even if Linux interrupted it along the way |
| **The same function, constant time** | **Proved, with stated limits.** Uninterrupted runs that differ only in their secrets take the same path and touch the same addresses |
| **ECDSA signing on secp256k1** | **In progress.** We have proofs that the individual parts compute the right result when nothing interrupts them, given five standard facts about the curve. We are now extending them to cover interruptions and joining them into one result for the whole signer |

CertiFFI isn't ready to certify your own code out of the box. If you'd like to follow the method or build on it, this is
a good time to look.

## How it works

1. **Start from the binary.** We pin the exact file and pull out its instructions. If a byte changes, the claim no
   longer covers that file.
2. **Generate the routine parts.** Tools turn the instructions into Lean and prove much of the step-by-step detail.
3. **Prove what it means.** A person supplies the interesting part: what the function is supposed to compute, and why it
   does.
4. **Account for the real world.** The final claim covers runs that the operating system interrupts and resumes.

Our aim is for step 2 to do nearly all the work, so that each new program is much cheaper to verify than the last.

## See a result

```lean
import CertiFFI.Programs.Signer.Function.Card.EntryResult
open CertiFFI.Programs.Signer.Runtime.EntryCard

#check @comparatorResult
#print axioms comparatorResult
-- depends on axioms: [propext, Classical.choice, Quot.sound]
```

This is the comparison function's proof. It rests on Lean's three standard axioms, with nothing skipped. What it assumes
about the machine appears in the statement itself.

## Try it

**One limitation first:** a full build currently works only on an NVIDIA GB10 (DGX Spark) running the kernel we pinned,
because [OSWitness](https://github.com/CrocSwap/OSWitness) records facts from the machine it runs on. Making it portable
is on our list.

On a matching machine with Python 3.11 or later:

```sh
git clone https://github.com/CrocSwap/CertiFFI.git
cd CertiFFI
python3 tools/fetch-inputs.py
lake env true
python3 tools/prebuild.py
lake build
```

[Building and checking](docs/BUILDING.md) covers requirements, the Docker image, build times and the test suite.

## What you still have to trust

- **Lean's proof checker** and its three standard axioms.
- **The specification.** A proof shows that code matches its description. Someone still has to read the description and
  agree that it says the right thing.
- **The processor and operating system** behave as [IsaWitness](https://github.com/CrocSwap/IsaWitness) and
  [OSWitness](https://github.com/CrocSwap/OSWitness) describe.
- **For ECDSA, five facts about secp256k1**, such as "point addition is associative". They are backed by proofs in a
  separate project, but CertiFFI doesn't recheck them, so here they count as assumptions.

Constant-time results cover the path a program takes and the addresses it touches. They don't rule out leaks through
power use, speculation or the chip's own prediction hardware.

## The bigger picture

CertiFFI is the top layer of three:

1. **[IsaWitness](https://github.com/CrocSwap/IsaWitness)** covers the processor: what each instruction does.
2. **[OSWitness](https://github.com/CrocSwap/OSWitness)** covers the operating system: what Linux may do to a program
   while it runs.
3. **CertiFFI** covers the program: proofs that real compiled code does its job.

To see how a function goes from binary to proof, read [Proving a function card](docs/design/card-pipeline.md).

## License

[Apache 2.0](LICENSE). Arm is a registered trademark of Arm Limited (or its subsidiaries or affiliates) in the US and/or
elsewhere. NVIDIA and DGX Spark are trademarks of NVIDIA Corporation. CertiFFI is an independent project.
