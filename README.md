# CertiFFI

**Prove that a function in the program you ship does what it should, down to the machine code.**

When software is formally verified, the proof is usually about its source code. The compiler, the processor and the
operating system are taken on trust. But nobody runs source code. What runs is a compiled binary, on a real chip, under
an operating system that interrupts it whenever it likes.

CertiFFI proves things about that binary. It takes the actual Arm instructions in the file you ship and shows, in
[Lean](https://lean-lang.org), that running them gives the right answer under conditions that each statement names, and
under assumptions about the real machine that the statements don't contain (see [What you still have to
trust](#what-you-still-have-to-trust)). Today these conditions are narrow (see [Where it stands](#where-it-stands)).

## Three parts

CertiFFI has three parts, and each is as important as the others.

1. **The foundation.** A description in Lean of what Arm instructions, memory and Linux do, and the theorems built on
   it.
2. **The generator.** It reads the binary and your description of what a function should compute. From them it writes
   the exact claim and most or all of the proof. For a function of your own, it accepts only static programs with fixed
   addresses, not position-independent programs or shared libraries. Lean checks every proof, so a wrong proof can't
   slip through. A second program reads the address and the machine code from your binary again, and Lean checks that
   they agree with the generator's copy. Lean also checks that the generated claim gives the claim that our library
   states for this kind of function. The library's claims do not come from the generator. Read them once: together with
   your description they say what a pass means, apart from a few details that the generator still chooses. The guide
   names them. If a pass also has a theorem about interrupted runs, the last step writes its statement itself, from the
   same claim of our library, with the same few details. Apart from them, this statement does not come from the
   generator either.
3. **Protection against misleading claims.** A proof can be correct and still say something else than you think. For
   example, `x < 256` on an 8-bit number is never true, because 256 wraps around to 0. The tool refuses this and some
   other traps. For a second group it only prints a note with the pass, so read the message. A third group it does not
   find. The guide names more.

The third part has a limit. The tool can't check that your description says what you meant. Somebody still has to read
it.

## Why you might care

For most software, tests and code review are enough. For some, one wrong instruction means a forged signature, a leaked
key or lost money, and an attacker will go looking for it.

CertiFFI may be useful if you:

- **ship cryptography, wallets or signing software** and want assurance about the binary, not only the source;
- **depend on hand-written assembly or an optimizing compiler**, and don't want to take either on faith;
- **audit or certify security-critical code** and want claims that a computer can recheck;
- **do verification research** and want to see how far a proof can go today from the mathematics towards a real chip,
  and what is still missing.

## Where it stands

**This is early, active work.** So far there are three results, all about one real signing program compiled for Arm.
Each covers one function, from its first instruction until it first returns. Each applies only on an NVIDIA GB10, under
a Linux kernel running at EL2 (VHE host mode), not inside a virtual machine, and only in a single-threaded process that
blocks every signal that can be blocked and has no device memory mapped. A virtual machine that ran earlier on the
computer can also break the conditions (see [What you still have to trust](#what-you-still-have-to-trust)). The process
must have registered an area for restartable sequences (rseq) with Linux. Programs with glibc 2.35 or later normally do
this by themselves. When the function is called, the fields `rseq_cs` and `flags` of this area must be 0. In two small
test programs on our GB10 they were. If your program uses restartable sequences itself, `rseq_cs` can still be set after
one has ended. The function must be called directly, not through a pointer or a dynamic-linking stub. No interrupt may
be waiting when it starts. One that arrives after that, even before the first instruction, is allowed for the comparison
and for signing, but not for the constant-time result. For the two results about the comparison, both numbers must start
at addresses that are multiples of 8. The registers, memory, processor settings and Linux must also meet the conditions
written in the statement. All of the function's code and tables, and all memory that it may read or write, must already
be in RAM when it starts. If a page is still missing then, for example a stack page that was never used, the claim does
not cover the run. This list is not complete. For example, the process must not be in seccomp's strict mode, and
single-stepping, breakpoints and watchpoints must be off. No memory that a claim speaks about may be reachable by the
program at a second address if the program can write it at either address. Addresses that differ only in their top byte
count as one address here. While the comparison or the signing function runs, nobody else may change memory that the
program can see, for example another process through shared memory. This holds also for memory that the function does
not use. Linux's own updates of the page in which it keeps the time and of the rseq area do not count. For the
constant-time result, another condition takes the place of this one (see below). For all three results: if another
process writes, before or after the run, memory that it may not change during the run, this memory must be handed over
properly, for example with a lock. For the comparison, the claims speak about nearly all memory of the process. For
signing, the claim speaks only about the function's code and tables, its inputs and output, and 4,128 bytes of stack.
Signing also needs the processor flag SSBS set to 1. The full conditions are in the statements. A pass on a function of
your own has its own list, in the [guide](docs/MATRIX.md#what-a-pass-means-and-assumes).

**We don't claim for any of the three results that it covers what the signing program does when you start it normally.**
The program calls the comparison once, while it starts up. We don't know whether this call meets all our conditions. We
found none that a normal start would break, but several we could not check, for example those on the hidden processor
settings. We have watched this call only with a debugger or with a small program of our own. Both set breakpoints, and
the claims exclude such runs. All of the function's code and both numbers must also be in RAM at that moment. In 12 of
these runs, on one slow core, all the pages it needs were there. We found nothing in the program that makes sure of it:
it locks its memory only later.

The program calls the signing function twice: first as a trial with a fixed test key, before it has locked itself down,
and then with the real key. We don't know whether these two calls meet all our conditions. Among those that we could
check, we found none that they break. Several we could not check. The program locks its memory only after the first
call, the trial, and we found nothing else that makes sure that the pages the trial needs are in RAM then. In the same
12 test runs they were. [What we don't know](#what-we-dont-know-about-the-real-signing-call) lists those that we know of
for the second call. The same points are open for the trial, and also whether its pages are in RAM. We compared the code
and tables in memory with the file only at the second call, not at the trial. We saw these calls in the program's code
and in test runs.

**For the result of the comparison function and for signing, we also claim runs that Linux interrupts. This does not
include the constant-time result. For the comparison function only, we also claim runs that Linux pauses for page
faults. For all these runs we assume that Linux gives everything back each time. We have not proved or measured
that.** We know one case on the GB10 where it does not: if a program has set the fields LEN or STRIDE of the register
FPCR, they are lost when it moves from a Cortex-A725 to a Cortex-X925 core. The claims don't cover such a run. In
64-bit programs these fields have no effect on calculations. We don't claim runs with a page fault for signing,
although its formal statement includes them, because no worked example for signing has one. The third result is the
constant-time result for the comparison. For it we claim only runs without interruption during which nobody else
changes memory that the comparison itself uses: its code, the two numbers and the page table entries for the code and
the numbers. It also counts as a change if Linux on another core only sets a flag in one of these entries. Others may
write to all other memory of the computer, in each run something else. In our model such a write falls between two
instructions, never inside one. This result compares two runs of the function with different numbers. At the start,
both must have the same general registers, except X8 to X14, the same stack pointer, and the same system registers and
settings of the processor. The vector registers and the flags N, Z, C and V may differ. The memory that the comparison
uses must be the same, too, except for the two numbers. All other memory may differ. And where Arm leaves open what
the processor does, the result assumes the same choice in both runs. For two real calls at different times we don't
know whether all of this is so. So we claim the result only for pairs that meet all these conditions, not for any two
calls. For runs that Linux pauses for page faults or interrupts, the formal statement of the constant-time result says
less: only that, if both runs return, they execute the same instructions in the same order. It does not say that they
touch the same data addresses. We don't count that as a result yet, also because no worked example shows that all the
conditions for such runs can hold together.

This is about interrupts from a device or from the timer that Linux uses to switch between programs and, for the
comparison, about page faults. The page faults meant here happen when the function needs a page of memory that Linux
has taken away since the function started. For runs that Linux interrupts or pauses, the claims say what is true if the
function returns. We don't prove that it does. They say nothing about such a run if another process, a timer or Linux
itself sends the program a signal during the call. This is so even if the program blocks the signal, so that it only
waits. Without interruptions, we prove for all three results that there is a run that returns, if the conditions hold.
What Linux must give back is the registers, the memory and the hidden processor settings (see the kind of machine
below). The claims about runs that Linux interrupts or pauses also assume something that Arm does not promise about
loads and stores that are stopped halfway (see [What you still have to trust](#what-you-still-have-to-trust)). They
also assume that, during the call, no instruction of the function, or of a function that it calls, is mapped by a
page-table entry for which the Arm architecture leaves the behaviour open. If a virtual machine has run on the
computer since it was started, it is possible that none of the three results applies, not even to a run without
interruption (see [What you still have to trust](#what-you-still-have-to-trust)). For runs that Linux interrupts or
pauses, more settings count. They must be the same after every interruption as before, and a virtual machine may be
able to change some of them. Hardware errors (SError) and fast interrupts (FIQ) are not covered, because the processor
model never raises them.

For runs that Linux interrupts or pauses, we have six small worked examples. Five have interrupts: three for the
comparison and two for signing. Each of the three results also has an example without an interruption. In each of the
five with interrupts, all conditions on the machine, the start and Linux hold together, for any number of interrupts. In
the first, the function compares two numbers that are both 0, and the interrupts come before its first instruction. In
the next two, they come between its first and second instruction. One of these compares 0 with 0 again. The other
compares two different numbers, and the two values that the first instruction has loaded are still there after the
interrupts.

The two signing examples use the secret keys 1 and 2, a message hash of 32 zero bytes and no extra data. In the first,
the interrupts come before the first instruction. In the second, they come at one place near its end: the function
already has its result, a signature that it has checked or a failure, but has not yet begun to clear its scratch memory.
After the interrupts, the function runs to its end without another one. Neither example shows that the conditions can
also hold when an interrupt comes while the function is still computing the signature. This gap matters. We counted
interrupts in 600 starts of the signing program, 300 on one slow core and 300 on one fast core. For this count we wrote
a second small program, the observer. Unlike the first, it sets no breakpoints. It stopped the program before and after
its second signing call, but not during it. The time between the two stops, a little longer than the call itself, was
usually about 0.75 milliseconds on the slow core and 0.45 on the fast one. In 451 of the 600 runs Linux counted at least
one interrupt in this time, nearly always from the timer. Some of these come from the counting itself: in a very short
stretch without a signing call, Linux counted at least one interrupt in 173 of 600 runs. That is far fewer than 451, so
we expect that many calls are interrupted while they sign. The examples don't say whether the function reports success
or failure. Their results need the same five mathematical facts as the signing claim. We prove these facts, so neither
example assumes them. For the second example, we also use them to show that the function gets as far as the interrupts.

The sixth example is for the comparison and has one page fault and no interrupts. The function compares 0 with 0. After
the start, the page with both numbers is taken away. The first instruction reads from this page, so it faults. In the
next step the page is back, and the function continues at the same instruction and returns the right answer. All
conditions of the claim hold together there too. But the example contains no kernel code that takes the page away or
brings it back. Both are single steps that our conditions on Linux allow. So the example doesn't show how Linux gets
from the fault to the return. No example has more than one page fault, a page fault at a later instruction or on the
function's code, or page faults and interrupts together.

The examples for the comparison don't show that the conditions can also hold when an interrupt comes later in the
function. In the five examples with interrupts, a single return instruction stands in for the Linux kernel. It does not
change the function's general registers, so no example tests how Linux saves and restores them. The machine and the
starting states are built by hand. They are not the signing program's real launch, and nothing in the examples was
measured on a GB10.

We don't know for any of the three results whether the signing program's own calls meet all conditions (see above and
[What we don't know](#what-we-dont-know-about-the-real-signing-call)).

| Function | What is proved |
|---|---|
| [Comparing two 256-bit numbers: is the first one smaller?](CertiFFI/Programs/Signer/Function/Card/EntryResult.lean) ([conditions](CertiFFI/Programs/Signer/Function/Runtime/EntryCard/Defs.lean), [for interrupted runs also these](CertiFFI/Programs/Signer/Function/Runtime/EntryCard/Physical.lean)) | When it returns, the answer is right. This covers runs without interruption and runs that Linux pauses for page faults or for interrupts from the timer or a device, if Linux gives everything back each time (see above) |
| [The same comparison, constant time](CertiFFI/Programs/Signer/Function/Card/EntryCT0Actual.lean) | Take two calls that differ only in the two numbers, in registers X8 to X14, in the vector registers, in the flags and in memory that the comparison does not use. Then, in our model, any two runs that return, and in which nothing comes in between, take the same path and touch the same addresses. Nothing comes in between means: no interrupt, no page fault, and nobody else changes memory that the comparison itself uses: its code, the two numbers and the page table entries for the code and the numbers. Others may write to other memory. If another general register, the stack pointer or a system register differs at the start, for example because the caller keeps a copy of the numbers in a register, the claim does not cover the two runs. It also assumes that the processor makes the same choice in both where Arm leaves one open |
| [ECDSA signing on secp256k1](CertiFFI/Programs/Signer/Function/Card/CTKernel/FactsProved/PageAddress.lean) ([exact outcome](CertiFFI/Programs/Signer/Function/Card/CTKernel/FactsProved/Exact.lean)) | When it returns, it has either written a valid 64-byte signature of the given 32-byte message hash, under the given secret key, or reported failure and cleared the output. If it returns, it reports success exactly when the secret key is valid and the first usable one among the first 256 one-time numbers (nonces) of our Lean model of RFC 6979 passes the function's own final check; the 65 bytes are then the signature made with that number and its recovery byte. This covers runs without interruption and runs that Linux pauses only for interrupts from the timer or a device, if Linux gives everything back each time (see above). We have no worked example with an interrupt during the computation. The program may be loaded at any address that is a multiple of 4096, as long as the function's code and tables lie below 2^48. The proof needs five mathematical facts, and we prove them in Lean too (see [below](#what-you-still-have-to-trust)). One of them is that a signature which passes the function's own final check is valid. What we assume about the processor, Linux and the call is not affected. None of this shows that ECDSA itself is secure |

In the runs that the claims cover, both functions also give the caller back the general registers X19 to X29, the
stack pointer and the settings [listed in the guide](docs/MATRIX.md#what-the-signers-two-functions-give-back). The
claims don't promise this for D8 to D15.

### What the signing claim covers

- **The signing function only.** It doesn't cover how the program starts or gets there. It does not hash the message.
- **It covers interrupted runs only if they return.** If Linux pauses the function only for interrupts from the timer
  or a device, and it returns after that, the result above holds, if Linux gives everything back each time. We don't
  claim anything yet for a run with a page fault. We don't prove that an interrupted run always returns. An
  interrupted run in which the program is sent a signal during the call is not covered, even if the program blocks
  this signal. We have no worked example with an interrupt during the computation. Without interruptions, we prove
  that there is a run that returns, if the conditions hold. We don't prove that every run returns. The proof also
  gives a limit for its number of steps, but that limit is so large that it says nothing about time.
- **When it succeeds, and when not.** The claim looks at the first 256 one-time numbers (nonces) of our Lean model of
  RFC 6979 for this key, message hash and extra data, in order. A number k is usable if it lies between 1 and n−1, k·G
  is not the point at infinity, and r and s are not 0. If the function returns, it reports success exactly when the key
  is valid and the first usable number among these 256 passes the function's own final check of the signature. Then the
  65 bytes are r, s (low s) and the recovery byte made with that number. Otherwise it reports failure: the key was
  invalid, or the first usable number failed the final check, or none of the 256 was usable. The return value and the
  output are the same in all three cases. So for a run that returns, X0 and all 65 bytes are fixed by the key, the hash
  and the extra data alone. We don't claim this for the running time, for other registers or for the stack. We don't
  prove that the final check never fails, and we give no chance of failure.
- **"Valid" has an exact meaning.** The signature passes the ECDSA check of the standard SEC 1 (section 4.1.4), from the
  32-byte hash on, for the public key that belongs to the given secret key. In addition, its second part, s, is at most
  half the group order. That every signature which passes the function's own final check meets both is one of the five
  mathematical facts that we prove (see [below](#what-you-still-have-to-trust)). The function neither takes nor returns a
  public key. If the secret key in memory is not the one that the caller means, the signature is valid for that other key.
- **The caller has duties.** The output (65 bytes) and the 4,128 bytes of stack below the stack pointer must not
  overlap each other, the inputs or the program. All addresses lie below 2^48. The program's code and tables, the
  inputs, the output and these 4,128 bytes of stack must all be in RAM when the function starts, and the output and the
  stack must be writable. The processor flag SSBS is 1, and no interrupt is waiting when the function starts. This list
  is not complete. The rest is in the conditions linked below.
- **It clears its scratch memory and some registers.** Whether signing succeeds or fails, it clears its 4 KiB of
  scratch memory and registers x1 to x18. This does not cover copies that Linux makes of registers or memory if it
  pauses the function.
- **It isn't a constant-time result.** The claim is about the output. It doesn't say that nothing else gives away
  something about the secret key, for example the running time or what is left in registers that the function doesn't
  clear.
- **The one-time secret number (the nonce) is fixed.** On success, it is the first usable one among the first 256
  candidates of our Lean model of RFC 6979, not merely one of them. The model always uses HMAC-SHA256, without an
  algorithm tag, also if the message was hashed with something else. Our Lean model and the standard were compared by
  script, not by proof. No Lean example shows a run that ends in success: that the first candidate succeeds for keys 1
  and 2, with a hash of 32 zero bytes and no extra data, was only computed in Python.
- **It is about one exact program file** ([programs.tsv](CertiFFI/Programs/Signer/Evidence/programs.tsv) has its
  SHA-256, in the row signer-v2). It may be loaded at any address that is a multiple of 4096, as long as the function's
  code and tables lie below 2^48. Linux normally picks such an address at random. Our worked examples with interrupts
  use one fixed address. For a second address, which Linux chose in a start that we recorded, we have a starting state
  built by hand that meets all our conditions on the start of the call. It is not the recorded state, and it says
  nothing about the conditions for interrupted runs.
- **It is about one kind of machine.** The conditions name the processor cores of the NVIDIA GB10 and a Linux kernel
  running at EL2. Other Arm processors and virtual machines are outside the claim. If Linux pauses the comparison or
  the signing function, its claim covers the run only if the hidden processor settings that the claim compares are the
  same as before. The GB10 has two kinds of core, and we haven't compared all of these settings between them.
- **It is about one kind of process.** The process has a single thread and blocks every signal that can be blocked. It
  has no device memory mapped, and the function is called directly, not through a pointer or a dynamic-linking stub. It
  may have a system-call filter or none, but it must not be in seccomp's strict mode. For a process without one we have
  worked examples for all three results, but only without interruptions. They are built by hand and are not runs of the
  real signing program.
- **It does not cover several threads.** The conditions ask for a single one. The library also contains theorems about
  several threads, but no claim in this README uses them, and we don't offer them as results here. For programs with
  certain instructions, among them some atomic ones such as `SWPA`, `SWPL` or `CASA` and vector loads of the SVE kind,
  they may not hold on a real processor, because our Arm model assumes more ordering than Arm guarantees (see [What you
  still have to trust](#what-you-still-have-to-trust)). The same is true for theorems about several threads that
  contain steps of Linux, if several threads, or Linux and another thread, use the same memory at the same time. That
  comes from our own steps for Linux. Both are known defects, and they are not repaired yet.
- **The output is 65 bytes long.** On success, the first 64 are the signature: r and then s, 32 bytes each, highest byte
  first. This is not the DER form. The last one is the recovery byte, a number from 0 to 3. Some formats expect 27 more.
  We have not proved that this byte leads back to the right public key, and the function's own final check does not look
  at it. On failure, all 65 are zero. The function returns 1 in X0 for success and 0 for failure.

For the full details, see the [theorem](CertiFFI/Programs/Signer/Function/Card/CTKernel/FactsProved/Exact.lean)
(`ctSignPageAddressExactFactsProved`), its [statement](CertiFFI/Programs/Signer/Function/Card/CTKernel/FactsProved/ExactStatement.lean),
[what it promises](CertiFFI/Programs/Signer/Function/Card/CTKernel/KernelExact.lean) (`CtSignExactContract`) and its
[conditions](CertiFFI/Programs/Signer/Function/Card/CTKernel/EntryCard.lean),
[memory](CertiFFI/Programs/Signer/Function/Card/CTKernel/EntryMemOS.lean),
[process](CertiFFI/Programs/Signer/Function/Runtime/EntryCard/Defs.lean).

### What we don't know about the real signing call

We watched the signing program on our GB10. It was not started normally: a debugger or another tracing program started
it. At first we used a debugger, on slow cores only. In every run in which we watched the signing call itself that way,
the debugger had set hardware breakpoints, and the claim excludes such runs. Later we watched 600 starts, on one slow
core and one fast core, with the observer described above. It uses the same interface of Linux as a debugger (ptrace),
but it sets no breakpoints, and it stops the program only at system calls. The signing call makes none. In all 600 runs
Linux counted no page fault during the call, and in 149 it counted no interrupt either. This does not show that the
claim covers any of these calls: we can't check all of its conditions. The observer can also change the timing. For the
program's second signing call, the one with the real key, at least these points are open:
- **Hidden processor settings.** We have not read the settings for address translation, traps, debugging and profiling
  at the moment of the call.
- **Firmware settings.** Some settings belong to the firmware. Nobody but the firmware can read them on this machine.
- **Page tables.** We have not looked at them at the exact moment of the call.
- **A waiting interrupt.** The claim asks that no interrupt is waiting when the function starts, and that can't be seen
  from outside.
- **Interruptions.** Linux must give back registers, memory and settings each time. We have only read this in its
  source. We expect many signing calls to be interrupted, and we have no worked example with an interrupt during the
  computation of the signature.
- **What else Linux does.** Our model allows Linux only certain steps while the function runs, for example no change to
  the function's memory. That Linux keeps to them is our reading of its source.
- **Cached pages of the program file.** No other process may be able to invalidate them. We have no evidence yet that
  this holds, see "Cached address translations" below.
- **A known fault in our Linux version.** It can change the memory of any program, see "Faults in Linux" below. We
  assume that it does not happen.
- **Fetching instructions.** The processor must fetch the same code that is in memory. We saw that the code in memory
  was that of the file. For the fetching itself we have an argument from Linux's source, not a proof.
- **Memory mapped twice or marked as free.** We saw no sign of either, but did not check every page.
- **The other cores.** The claim asks that the processor flag SSBS is 1. We saw this on one fast core and on slow cores,
  but not on all 20 cores of the machine.
- **Faults in the chip.** The processor must behave as our Arm model says. For two faults that Arm has published (X925
  3273600 and A725 3711914) we don't know whether this machine's firmware protects against them.

This list may not be complete.

CertiFFI isn't ready to certify a whole program of your own. The tool can already check some small functions, of the
kinds listed in the [guide](docs/MATRIX.md). Expect it to refuse many others. For functions that
write a struct, the tool so far gives only a provisional result, not a pass, because parts of its check have been
reviewed only by their author ([guide](docs/MATRIX.md#functions-that-write-one-struct)). If you'd like to follow the
method or build on it, this is a good time to look.

## How it works

1. **Start from the binary.** We pin the exact file and pull out its instructions. If a byte changes, the claim no
   longer covers that file.
2. **Generate the routine parts.** Tools turn the instructions into Lean and prove much of the step-by-step detail.
3. **Prove what it means.** A person supplies the interesting part: what the function is supposed to compute, and why it
   does.
4. **Account for the real world.** Each claim spells out which interruptions by Linux it covers and what still holds
   after them. Today the comparison function has such a claim for page faults and for interrupts from the timer or a
   device, and the signing function for these interrupts only. For the constant-time result we claim nothing yet about
   runs that Linux interrupts or pauses. This is about our own results above. In a pass of the tool, the certificate says nothing
   about runs that Linux interrupts or pauses. For them the tool also tries to prove a second theorem, with more
   conditions.

Our aim is for step 2 to do nearly all the work, so that each new program is much cheaper to verify than the last.

## See a result

```lean
import CertiFFI.Programs.Signer.Function.Card.EntryResult
import CertiFFI.Programs.Signer.Function.Card.CTKernel.FactsProved.Exact
open CertiFFI.Programs.Signer.Runtime.EntryCard

#check @comparatorResult
#print ComparatorContract
#print ComparatorResult
#print axioms comparatorResult
-- depends on axioms: [propext, Classical.choice, Quot.sound]

#check @CertiFFI.Programs.Signer.Function.Card.CTKernel.ctSignPageAddressExactFactsProved
```

This prints what the comparison proof says, which axioms it uses, and the statement of the exact signing claim. The
comparison proof rests on Lean's three standard axioms, with nothing skipped. What it assumes about the machine appears
in the statement itself. That the real machine behaves like our model can't be part of a statement. See
[What you still have to trust](#what-you-still-have-to-trust).

## Try it

**Where you can build.** We build on an NVIDIA GB10 (DGX Spark). We have also built everything from nothing on two
rented servers with Ubuntu 24.04, one with an Arm processor and one with an Intel processor. The Lean source files
were the same there, byte for byte. We have not tried AMD, macOS or Windows.
[OSWitness](https://github.com/CrocSwap/OSWitness) needs facts about our GB10. On another computer the build takes
them from our records, so it says nothing about the computer it runs on. If you have a GB10 of your own, read
[this](docs/BUILDING.md#read-this-first) first. All this is about building. Our three results are limited to the GB10,
as described above. A pass on your own function is not limited to the GB10, but it has its own [conditions on the
processor and the system](docs/MATRIX.md#what-a-pass-means-and-assumes). For example, it doesn't cover a program in a
virtual machine, and most rented servers are virtual machines. You can build and run the tool there, but a pass doesn't
speak about programs that run there. The second theorem, about interrupted runs, is again only for the GB10.

With Python 3.11 or later and [the packages you need](docs/BUILDING.md#what-you-need):

```sh
git clone https://github.com/CrocSwap/CertiFFI.git
cd CertiFFI
python3 tools/fetch-inputs.py
lake env true
python3 tools/prebuild.py
lake build
```

The last command, `lake build`, takes about an hour: in four runs on rented Arm servers with 16 cores (Neoverse-V2) and
61 GB of memory it took 65 to 67 minutes. If you are an AI agent, start it in the background and wait with one long
command. Looking every few minutes costs you more than it tells you.

After every update of the checkout, for example with `git pull`, run the last four commands again before you use the
tools. Until then a result can rest on old parts of the library. [More](docs/BUILDING.md#building).

[Building and checking](docs/BUILDING.md) covers requirements, the Docker image, build times and the test suite.

## What you still have to trust

This list brings together what our three results and every pass of the tool rest on and what we can't check or have not
checked. Unless an item says otherwise, it holds for all of them. On top of it, each statement has its own conditions,
for example on the caller; they stand in the statement and, for a pass, in the
[guide](docs/MATRIX.md#what-a-pass-means-and-assumes). Where an item speaks about our machine or our version of Linux,
check your own if you use another one. The list may not be complete. If you miss something, please tell us.

- **Lean's proof checker** and its three standard axioms.
- **The specification.** A proof shows that code matches its description. Someone still has to read the description and
  agree that it says the right thing.
- **Our Python scripts.** Lean does not read the program file itself. Python scripts check the file's SHA-256 and copy
  its code and tables into Lean. If they copied wrong bytes, the theorem would be about other code. For a pass of the
  tool, a second script reads the address and the code again, and Lean compares the two copies. The function's address
  and size come from the file's symbol table. Our own programs also decide what the message says. Lean checks the
  proofs, not the message.
- **The processor and operating system** behave as [IsaWitness](https://github.com/CrocSwap/IsaWitness) and
  [OSWitness](https://github.com/CrocSwap/OSWitness) describe.
- **Hidden settings.** The conditions name settings of the processor that only Linux or the firmware can read. Your
  program can't check them, and some of them we have not read ourselves.
- **The moment of the call.** No interrupt may be waiting when the function starts, and all its memory must be in RAM.
  A program can't see the first. It can prepare the second by using and locking its memory, but the tool does not check
  that.
- **Fetching instructions.** The processor must run the code that is in memory. For this we have an argument from
  Linux's source, not a proof.
- **Our Arm model and the GB10.** We know of four places where they differ. In one of them the model allows more than
  the GB10: if a program runs the cache instruction `IC IVAU` on memory that it may execute but not read, it goes on in
  the model, and the GB10 stops it. The others are about traps for floating-point errors, two fields of the register
  FPCR, and the cache instruction `DC CVAU` on an address without memory. Lean checks that the code of our three results
  has none of these instructions. So these four differences don't keep the results from fitting a real call. The tool
  gives no pass for code with such an instruction. If you prove code with such an instruction by hand, the result says
  nothing about these cases on a GB10.
- **Faults in the chip.** Real processors have faults that our Arm model doesn't have. For at least two that Arm has
  published (X925 3273600 and A725 3711914) we don't know whether the firmware of our machine protects against them.
- **Virtual machines that ran before.** They can leave hidden settings of the processor changed. We know one that
  counts: a flag of the debug channel, which must not differ between the start of a call and the end of an interruption.
  So it counts for runs that Linux interrupts or pauses. We have not checked every other setting that they can change.
- **A known defect in our Arm model.** It assumes more order between memory accesses than Arm guarantees. It is not
  repaired yet. This matters most for theorems about several threads, and none of our three results and no pass uses
  those. For a single thread it matters if Linux, a device or another process uses the same memory at the same time, or
  if this memory, or memory close beside it, is also mapped in another way, for example uncached. We assume that
  neither happens.
- **Rules of Arm that our model leaves out.** Our Arm model does not contain every rule of Arm's manual. So we assume
  three more things that no theorem asks for: about the type and the attributes of the memory, about code that a program
  loaded itself, and about Linux's page tables and system registers. They stand in the
  [guide](docs/MATRIX.md#what-a-pass-means-and-assumes), under "What we assume beside the theorem". The first and the
  third also apply to our three results. The second does not, because Linux loads the signing program.
- **Other programs.** Root and other privileged programs can change the program's memory. Depending on the system's
  settings, an ordinary program of the same user can do it too, for example a debugger or the program that started it.
  We assume that none of them does.
- **Where the assumptions are listed.** Those that we track have a row each, with the evidence that we have: for Linux
  and the GB10 in [OSWitness](https://github.com/CrocSwap/OSWitness) (deploy/hosts/gb10/premises.tsv), for the Arm model
  in [IsaWitness](https://github.com/CrocSwap/IsaWitness) (premises.tsv), and for the signing program in two files:
  [processor model](CertiFFI/Programs/Signer/Evidence/premises.tsv) and [the program and its
  process](CertiFFI/Programs/Signer/Evidence/programs/signer-v2/premises.tsv). The second file was written for the
  comparison function, and its rows are still marked as pending. Most of them speak about the time after the program has
  locked itself down. The comparison and the trial signing call come before that.
- **Cached address translations.** Our model reads the page tables on every memory access. A real processor keeps
  copies of earlier translations. We assume that such a copy gives the program the same bytes as the current page
  tables would, and never more permissions. If it gives fewer, the access faults and is repeated. That counts as a page
  fault, and of our three results only the comparison covers runs with page faults. This depends on Linux. The Linux
  version we use lacks some later fixes, so we assume it only for a program that does not call
  `madvise(MADV_DONTNEED)`, and only if no other process can invalidate the cached pages of a file that the program
  maps privately. Its own program file is such a file. For the signing program we have no evidence yet for the second
  condition. One more fault of our Linux version breaks this assumption, and no condition on the program helps against
  it, see "Faults in Linux". We take all this from reading Linux's source and have not measured it. All three results
  and every pass of the tool rest on it.
- **Faults in Linux.** Some versions have [known faults](docs/MATRIX.md#linux-versions-with-known-faults) that can
  break our conditions. The version that we use has two of those listed there. One needs a setting that is off on our
  machine (zswap). The other one can change the memory of any program, without that program doing it. Another program
  can trigger this. It needs special circumstances, and we don't know how often it happens. We assume that it does not
  happen, and we have not looked for signs of it. For this machine Linux 7.0.0-1028.29 has the fix. We have not built
  with it yet. By default the build stops there, see [Building and checking](docs/BUILDING.md#read-this-first).
- **For runs that Linux interrupts or pauses:** Linux gives back the registers, the memory and the hidden processor
  settings each time. This concerns the comparison function, the signing function (interrupts only) and the second
  theorem of a pass. We take it from reading Linux's source. Nobody has measured it. These
  theorems also need the processor and Linux to behave between two instructions as our models describe.
- **Loads and stores that are stopped halfway.** We assume that an interrupt never stops a load or store halfway. If a
  page fault does, we assume that its target registers still hold their old values, and that each byte it writes holds
  its old or its new value. Arm does not promise this. The instruction runs again afterwards. This concerns the same
  functions and theorems as the item before.
- **For signing: we don't show that ECDSA itself is secure, and the claim doesn't assume it.** We prove that in the
  runs that the claim covers, a reported success comes with a valid signature. Whether somebody can forge one without
  the key is another question, and nothing here answers it. You also have to read our model of the one-time numbers of
  RFC 6979 and our definitions of
  [the curve](CertiFFI/Programs/Signer/Function/CTKernel/ECDSA/Carrier.lean) and of
  [a valid signature](CertiFFI/Programs/Signer/Function/CTKernel/ECDSA/Secp.lean).
  The theorems use the last two under the name
  [`curveSpec`](CertiFFI/Programs/Signer/Function/CTKernel/ECDSA/Facts/CurveSpec.lean).
  The five mathematical facts that the proof needs are
  [proved in Lean](CertiFFI/Programs/Signer/Function/CTKernel/ECDSA/Facts/Proved.lean): two about the
  arithmetic underneath the curve, two about adding points on it, and one about checking signatures: that a signature
  which passes the function's own final check is valid. For this we prove that the curve's base point G has order n. We
  don't prove how many points the curve has, and the claim doesn't need it.

The constant-time result covers only the comparison, and only runs in which nothing comes in between: no interrupt, no
page fault, and no change by others to memory that the comparison itself uses. It doesn't rule out leaks through power
use, speculation or the chip's own prediction hardware. It doesn't require the processor's constant-time mode (DIT), and
it says nothing about how long a single instruction takes. In our test runs this mode was off when the program called
the comparison.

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
