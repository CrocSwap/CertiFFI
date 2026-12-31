# What is proved, and what is not

The [README](../README.md) has the short version. This page covers the details.

When software is formally verified, the proof is usually about its source code. The compiler, the processor and the
operating system are taken on trust. But nobody runs source code. What runs is a compiled binary, on a real chip, under
an operating system that interrupts it whenever it likes.

CertiFFI proves things about that binary. It takes the actual Arm instructions in the file you ship and shows, in
[Lean](https://lean-lang.org), that running them gives the right answer under conditions that each statement names, and
under assumptions about the real machine that the statements don't contain (see [What you still have to
trust](TRUST.md)). Today these conditions are narrow (see [Where it stands](#where-it-stands)).

## Where it stands

**This is early, active work.** So far there are three results, all about one real signing program compiled for Arm.
Each covers one function, from its first instruction until it first returns. Each applies only on an NVIDIA GB10, under
a Linux kernel running at EL2 (VHE host mode), not inside a virtual machine, and only in a single-threaded process that
blocks every signal that can be blocked and has no device memory mapped. A virtual machine that ran earlier on the
computer can also break the conditions (see [What you still have to trust](TRUST.md)). The process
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
your own has its own list, in the [guide](MATRIX.md#what-a-pass-means-and-assumes).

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
that.** We know two cases on the GB10 where it does not. If a program has set the fields LEN or STRIDE of the register
FPCR, they are lost when it moves from a Cortex-A725 to a Cortex-X925 core. If it has set bits 28 to 31 of the register
FPSR, they are lost when it moves the other way. We measured both. The claims don't cover such runs. In 64-bit programs
none of these bits has an effect on calculations, unless the program reads the register itself. We don't claim runs with
a page fault for signing, although its formal statement includes them, because no worked example for signing has one.
The third result is the constant-time result for the comparison. For it we claim only runs without interruption during
which nobody else changes memory that the comparison itself uses: its code, the two numbers and the page table entries
for the code and the numbers. It also counts as a change if Linux on another core only sets a flag in one of these
entries. Others may write to all other memory of the computer, in each run something else. In our model such a write
falls between two instructions, never inside one. This result compares two runs of the function with different numbers.
At the start, both must have the same general registers, except X8 to X14, the same stack pointer, and the same system
registers and settings of the processor. The vector registers and the flags N, Z, C and V may differ. The memory that
the comparison uses must be the same, too, except for the two numbers. All other memory may differ. And where Arm leaves
open what the processor does, the result assumes the same choice in both runs. For two real calls at different times we
don't know whether all of this is so. So we claim the result only for pairs that meet all these conditions, not for any
two calls. For runs that Linux pauses for page faults or interrupts, the formal statement of the constant-time result
says less: only that, if both runs return, they execute the same instructions in the same order. It does not say that
they touch the same data addresses. We don't count that as a result yet, also because no worked example shows that all
the conditions for such runs can hold together.

This is about interrupts from a device or from the timer that Linux uses to switch between programs and, for the
comparison, about page faults. The page faults meant here happen when the function needs a page of memory that Linux
has taken away since the function started. For runs that Linux interrupts or pauses, the claims say what is true if the
function returns. We don't prove that it does. Without interruptions, we prove for all three results that there is a
run that returns, if the conditions hold.
What Linux must give back is the registers, the memory and the hidden processor settings (see the kind of machine
below). The claims about runs that Linux interrupts or pauses also assume something that Arm does not promise about
loads and stores that are stopped halfway (see [What you still have to trust](TRUST.md)). They
also assume that, during the call, no instruction of the function, or of a function that it calls, is mapped by a
page-table entry for which the Arm architecture leaves the behaviour open. If a virtual machine has run on the
computer since it was started, it is possible that none of the three results applies, not even to a run without
interruption (see [What you still have to trust](TRUST.md)). For runs that Linux interrupts or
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
| [Comparing two 256-bit numbers: is the first one smaller?](../CertiFFI/Programs/Signer/Function/Card/EntryResult.lean) ([conditions](../CertiFFI/Programs/Signer/Function/Runtime/EntryCard/Defs.lean), [for interrupted runs also these](../CertiFFI/Programs/Signer/Function/Runtime/EntryCard/Physical.lean)) | When it returns, the answer is right. This covers runs without interruption and runs that Linux pauses for page faults or for interrupts from the timer or a device, if Linux gives everything back each time (see above) |
| [The same comparison, constant time](../CertiFFI/Programs/Signer/Function/Card/EntryCT0Actual.lean) | Take two calls that differ only in the two numbers, in registers X8 to X14, in the vector registers, in the flags and in memory that the comparison does not use. Then, in our model, any two runs that return, and in which nothing comes in between, take the same path and touch the same addresses. Nothing comes in between means: no interrupt, no page fault, and nobody else changes memory that the comparison itself uses: its code, the two numbers and the page table entries for the code and the numbers. Others may write to other memory. If another general register, the stack pointer or a system register differs at the start, for example because the caller keeps a copy of the numbers in a register, the claim does not cover the two runs. It also assumes that the processor makes the same choice in both where Arm leaves one open |
| [ECDSA signing on secp256k1](../CertiFFI/Programs/Signer/Function/Card/CTKernel/FactsProved/PageAddress.lean) ([exact outcome](../CertiFFI/Programs/Signer/Function/Card/CTKernel/FactsProved/Exact.lean)) | When it returns, it has either written a valid 64-byte signature of the given 32-byte message hash, under the given secret key, or reported failure and cleared the output. If it returns, it reports success exactly when the secret key is valid and the first usable one among the first 256 one-time numbers (nonces) of our Lean model of RFC 6979 passes the function's own final check; the 65 bytes are then the signature made with that number and its recovery byte. This covers runs without interruption and runs that Linux pauses only for interrupts from the timer or a device, if Linux gives everything back each time (see above). We have no worked example with an interrupt during the computation. The program may be loaded at any address that is a multiple of 4096, as long as the function's code and tables lie below 2^48. The proof needs five mathematical facts, and we prove them in Lean too (see [What you still have to trust](TRUST.md)). One of them is that a signature which passes the function's own final check is valid. What we assume about the processor, Linux and the call is not affected. None of this shows that ECDSA itself is secure |

In the runs that the claims cover, both functions also give the caller back the general registers X19 to X29, the
stack pointer and the settings [listed in the guide](MATRIX.md#what-the-signers-two-functions-give-back). The
claims don't promise this for D8 to D15.

### What the constant-time result covers

The constant-time result covers only the comparison, and only runs in which nothing comes in between: no interrupt, no
page fault, and no change by others to memory that the comparison itself uses. It doesn't rule out leaks through power
use, speculation or the chip's own prediction hardware. It doesn't require the processor's constant-time mode (DIT), and
it says nothing about how long a single instruction takes. In our test runs this mode was off when the program called
the comparison.

### What the signing claim covers

- **The signing function only.** It doesn't cover how the program starts or gets there. It does not hash the message.
- **It covers interrupted runs only if they return.** If Linux pauses the function only for interrupts from the timer
  or a device, and it returns after that, the result above holds, if Linux gives everything back each time. We don't
  claim anything yet for a run with a page fault. We don't prove that an interrupted run always returns. We
  have no worked example with an interrupt during the computation. Without interruptions, we prove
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
  mathematical facts that we prove (see [What you still have to trust](TRUST.md)). The function neither takes nor returns a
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
- **It is about one exact program file** ([programs.tsv](../CertiFFI/Programs/Signer/Evidence/programs.tsv) has its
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
- **No system calls.** The code of both functions has no instruction that makes a system call. We prove this in
  [SystemCalls.lean](../CertiFFI/Programs/Signer/Function/Card/SystemCalls.lean).
- **It does not cover several threads.** The conditions ask for a single one. The library also contains theorems about
  several threads, but no claim on this page uses them, and we don't offer them as results here. The one that replays
  the steps in the recorded order covers hardly any program with a lock. For programs with certain instructions, among
  them every compare-and-swap, such as `CAS` or `CASA`, because it can fail, these theorems may not hold on a real
  processor, because our Arm model assumes more ordering there than Arm guarantees (see [What you still have to
  trust](TRUST.md)). The same is true for theorems about several threads that contain steps of Linux, if several
  threads, or Linux and another thread, use the same memory at the same time. That comes from our own steps for Linux.
  Both are known defects. The first is repaired in part, the second not yet.
- **The output is 65 bytes long.** On success, the first 64 are the signature: r and then s, 32 bytes each, highest byte
  first. This is not the DER form. The last one is the recovery byte, a number from 0 to 3. Some formats expect 27 more.
  We have not proved that this byte leads back to the right public key, and the function's own final check does not look
  at it. On failure, all 65 are zero. The function returns 1 in X0 for success and 0 for failure.

For the full details, see the [theorem](../CertiFFI/Programs/Signer/Function/Card/CTKernel/FactsProved/Exact.lean)
(`ctSignPageAddressExactFactsProved`), its [statement](../CertiFFI/Programs/Signer/Function/Card/CTKernel/FactsProved/ExactStatement.lean),
[what it promises](../CertiFFI/Programs/Signer/Function/Card/CTKernel/KernelExact.lean) (`CtSignExactContract`) and its
[conditions](../CertiFFI/Programs/Signer/Function/Card/CTKernel/EntryCard.lean),
[memory](../CertiFFI/Programs/Signer/Function/Card/CTKernel/EntryMemOS.lean),
[process](../CertiFFI/Programs/Signer/Function/Runtime/EntryCard/Defs.lean).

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
  this holds, see "Cached address translations" in [What you still have to trust](TRUST.md).
- **A known fault in our Linux version.** It can change the memory of any program, see "Faults in Linux" in [What you still have to trust](TRUST.md). We
  assume that it does not happen.
- **Fetching instructions.** The processor must fetch the same code that is in memory. We saw that the code in memory
  was that of the file. For the fetching itself we have an argument from Linux's source, not a proof.
- **Memory mapped twice or marked as free.** We saw no sign of either, but did not check every page.
- **The other cores.** The claim asks that the processor flag SSBS is 1. We saw this on one fast core and on slow cores,
  but not on all 20 cores of the machine.
- **Faults in the chip.** The processor must behave as our Arm model says. For two faults that Arm has published (X925
  3273600 and A725 3711914) we don't know whether this machine's firmware protects against them.

This list may not be complete.

## A function of your own

CertiFFI isn't ready to certify a whole program of your own. The tool can already check some small functions, of the
kinds listed in the [guide](MATRIX.md). Expect it to refuse many others. For functions that
write a struct, the tool so far gives only a provisional result, not a pass, because parts of its check have been
reviewed only by their author ([guide](MATRIX.md#functions-that-write-one-struct)). If you'd like to follow the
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
[What you still have to trust](TRUST.md).
