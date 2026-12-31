# What you still have to trust

The [README](../README.md) has the short version. This page covers the details.

This list brings together what our three results and every pass of the tool rest on and what we can't check or have not
checked. Unless an item says otherwise, it holds for all of them. On top of it, each statement has its own conditions,
for example on the caller; they stand in the statement and, for a pass, in the
[guide](MATRIX.md#what-a-pass-means-and-assumes). Where an item speaks about our machine or our version of Linux,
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
- **Our Arm model and the GB10.** We know of one point where they differ: the bits that two registers keep. If a
  program writes bit 13 of the register FPCR, the model keeps it, and both core types of the GB10 drop it. If it
  writes bits 28 to 31 of the register FPSR, the model keeps them, and a Cortex-A725 drops them. So the program can
  read back another value than the model says. Not every answer of the model was tested, so there can be more
  differences that we don't know. Lean checks that the code of our three results neither reads nor writes these
  registers. So this difference doesn't keep the results from fitting a real call. For runs that Linux interrupts, see
  [WHAT-IS-PROVED.md](WHAT-IS-PROVED.md). The tool gives no pass for code that reads or writes them. If you prove code
  by hand that writes one of these bits and reads the register back, the result says nothing about that case on a
  GB10.
- **Faults in the chip.** Real processors have faults that our Arm model doesn't have. For at least two that Arm has
  published (X925 3273600 and A725 3711914) we don't know whether the firmware of our machine protects against them.
- **Virtual machines that ran before.** They can leave hidden settings of the processor changed. We know one that
  counts: a flag of the debug channel, which must not differ between the start of a call and the end of an interruption.
  So it counts for runs that Linux interrupts or pauses. We have not checked every other setting that they can change.
- **A known defect in our Arm model.** In some places it assumes more order between memory accesses than Arm
  guarantees. Models v12 and v13 have repaired this for most atomic instructions and, as we read Arm's manual, for
  vector loads of the SVE kind. Still wrong are, among others, compare-and-swap instructions when they fail. A program
  that contains one of them counts as affected; IsaWitness has
  [the list](https://github.com/CrocSwap/IsaWitness/blob/064b14e366a03d9fbb12078fea59bc7260644889/docs/TRUST-BASE.md#known-defect-more-ordering-than-arm-guarantees).
  This matters most for theorems about several threads, and none of our three results and no pass uses those. For a
  single thread it matters if Linux, a device or another process uses the same memory at the same time, or if this
  memory, or memory close beside it, is also mapped in another way, for example uncached. We assume that neither
  happens.
- **Rules of Arm that our model leaves out.** Our Arm model does not contain every rule of Arm's manual. So we assume
  three more things that no theorem asks for: about the type and the attributes of the memory, about code that a program
  loaded itself, and about Linux's page tables and system registers. They stand in the
  [guide](MATRIX.md#what-a-pass-means-and-assumes), under "What we assume beside the theorem". The first and the
  third also apply to our three results. The second does not, because Linux loads the signing program.
- **Other programs.** Root and other privileged programs can change the program's memory. Depending on the system's
  settings, an ordinary program of the same user can do it too, for example a debugger or the program that started it.
  We assume that none of them does.
- **Where the assumptions are listed.** Those that we track have a row each, with the evidence that we have: for Linux
  and the GB10 in [OSWitness](https://github.com/CrocSwap/OSWitness) (deploy/hosts/gb10/premises.tsv), for the Arm model
  in [IsaWitness](https://github.com/CrocSwap/IsaWitness) (premises.tsv), and for the signing program in two files:
  [processor model](../CertiFFI/Programs/Signer/Evidence/premises.tsv) and [the program and its
  process](../CertiFFI/Programs/Signer/Evidence/programs/signer-v2/premises.tsv). The second file was written for the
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
- **Faults in Linux.** Some versions have [known faults](MATRIX.md#linux-versions-with-known-faults) that can
  break our conditions. The version that we use has two of those listed there. One needs a setting that is off on our
  machine (zswap). The other one can change the memory of any program, without that program doing it. Another program
  can trigger this. It needs special circumstances, and we don't know how often it happens. We assume that it does not
  happen, and we have not looked for signs of it. For this machine Linux 7.0.0-1028.29 has the fix. We have not built
  with it yet. By default the build stops there, see [Building and checking](BUILDING.md#read-this-first).
- **For runs that Linux interrupts or pauses:** Linux gives back the registers, the memory and the hidden processor
  settings each time. This concerns the comparison function, the signing function (interrupts only) and the second
  theorem of a pass. We take it from reading Linux's source. Nobody has measured it. These
  theorems also need the processor and Linux to behave between two instructions as our models describe.
- **Loads and stores that are stopped halfway.** We assume that an interrupt never stops a load or store halfway. If a
  page fault does, we assume three things. The registers that it loads still hold their old values. The address register
  does too, if the instruction changes it (`ldr x1, [x0], #8`). Each byte that it writes holds its old or its new value.
  Arm does not promise all of this. The instruction runs again afterwards. This concerns the same functions and theorems
  as the item before.
- **For signing: we don't show that ECDSA itself is secure, and the claim doesn't assume it.** We prove that in the
  runs that the claim covers, a reported success comes with a valid signature. Whether somebody can forge one without
  the key is another question, and nothing here answers it. You also have to read our model of the one-time numbers of
  RFC 6979 and our definitions of
  [the curve](../CertiFFI/Programs/Signer/Function/CTKernel/ECDSA/Carrier.lean) and of
  [a valid signature](../CertiFFI/Programs/Signer/Function/CTKernel/ECDSA/Secp.lean).
  The theorems use the last two under the name
  [`curveSpec`](../CertiFFI/Programs/Signer/Function/CTKernel/ECDSA/Facts/CurveSpec.lean).
  The five mathematical facts that the proof needs are
  [proved in Lean](../CertiFFI/Programs/Signer/Function/CTKernel/ECDSA/Facts/Proved.lean): two about the
  arithmetic underneath the curve, two about adding points on it, and one about checking signatures: that a signature
  which passes the function's own final check is valid. For this we prove that the curve's base point G has order n. We
  don't prove how many points the curve has, and the claim doesn't need it.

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
