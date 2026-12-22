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

CertiFFI checks three claims about the pinned Arm signing program. Each starts at a function entry with
specific register, memory and machine conditions. For a run with interruptions, the proof also assumes
that the processor and OS meet the execution and instruction fetch conditions for that function.

| Function | What the proof establishes |
|---|---|
| [256-bit comparison](CertiFFI/Programs/Signer/Function/Card/EntryResult.lean) | The comparison returns the right answer in 35 uninterrupted steps. If Linux interrupts it, the answer is still correct when it first returns. |
| [Comparison with different secrets](CertiFFI/Programs/Signer/Function/Card/EntryCT0.lean) | Given the same public inputs, each uninterrupted run has a matching run with the same path and memory addresses. For interrupted runs that return, the proof establishes only that the sequences of retired instruction addresses match. |
| [ECDSA signing on secp256k1](CertiFFI/Programs/Signer/Function/Card/CTKernel/KernelClaim.lean) | **Conditional on five mathematical assumptions.** On success, the 64-byte signature verifies for the message and the secret key is valid. On failure, all 65 output bytes are zero. |

### What the signing claim covers

The proof starts at the signing function in the v3 binary. The model adds a fixed 4 MiB offset to the addresses in the binary.
An uninterrupted run returns within a proved bound. If Linux interrupts the run, the same result holds
at the first return provided the processor and OS satisfy the [execution and instruction fetch conditions](CertiFFI/Programs/Signer/Function/Card/CTKernel/EntryCard.lean).
The proof does not guarantee that an interrupted run will return or that a deployed process reaches this entry.

On both success and failure, the function clears its 4 KiB scratch area and registers x1 through x18 before returning.
On success the extra output byte is outside the signature guarantee. The proof makes no constant-time claim
for signing and gives no separate guarantee for nonce generation.

CertiFFI isn't ready to certify your own code out of the box. If you'd like to follow the method or build on it, this is
a good time to look.

## How it works

1. **Start from the binary.** We pin the exact file and pull out its instructions. If a byte changes, the claim no
   longer covers that file.
2. **Generate the routine parts.** Tools turn the instructions into Lean and prove much of the step-by-step detail.
3. **Prove what it means.** A person supplies the interesting part: what the function is supposed to compute, and why it
   does.
4. **Account for the real world.** Each claim spells out what still holds when Linux interrupts and resumes the program.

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
- **For signing, [five mathematical assumptions](CertiFFI/Programs/Signer/Evidence/premises.tsv).** Two concern
  arithmetic in the underlying field, two concern addition of curve points, and one connects the verification
  check to the ECDSA equation. CertiFFI takes these as hypotheses.

The comparison's constant-time result concerns observable execution paths and addresses. It does not rule out
leaks through power use, speculation or the chip's prediction hardware.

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
