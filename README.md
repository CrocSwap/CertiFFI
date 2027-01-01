# CertiFFI

**Prove that a function in the program you ship does what it should, down to the machine code.**

Tests show that some inputs work. A proof covers every input that meets its conditions. Most proofs about software are
about the source code, but what runs is a compiled binary. CertiFFI works on that binary. You write down in a few lines
what a function should return. The tool reads the function's Arm instructions from your compiled file and tries to
prove that they do exactly this. [Lean](https://lean-lang.org), a proof checker, checks every proof. The proofs rest on
our descriptions of the processor and of Linux, and these have [known gaps](docs/TRUST.md).

**This is early work.** The tool can check some kinds of small functions and refuses many others.

## Is it for you?

It may be useful if you:

- **ship cryptography, wallets or signing software** and want to know what the binary does;
- **use hand-written assembly or an optimizing compiler** and don't want to take either on faith;
- **audit critical code** and want claims that a computer can check again;
- **do research on verification** of real machine code.

For most software, tests and code review are enough.

## A small example

This C function returns the length of a token, or 0 if there is none:

```c
typedef struct { uint8_t kind; uint32_t len; uint64_t pos; uint16_t line; } Token;

uint32_t token_len(const Token *t) { return t ? t->len : 0; }
```

You, or an AI agent, describe in Lean how the struct lies in memory and what the function should return:

```lean
--| Give me the length of the token. If there is no token (NULL), the answer is 0.
layout Demo from image using AAPCS64
  struct Token size 24 [kind : U8 @ 0, len : U32 @ 4, pos : U64 @ 8, line : U16 @ 16]
def tokenLen : Option Token → BitVec 32
  | some t => t.len
  | none => 0
certify Demo.token_len (t : roStruct Token @ x0 or null) returns U32 @ x0 frame 0 keeps abi models tokenLen
```

The tool answers `PASS  Demo.token_len.certified`. The pass is about this one compiled file. It says that the function
returns what `tokenLen` says, for NULL and for every pointer to a token, if the call meets [the
conditions](docs/MATRIX.md#what-a-pass-means-and-assumes). It uses the struct as you described it: the tool doesn't
compare your description with the C type. It covers runs that Linux doesn't interrupt. For interrupted runs the tool
tries to prove a second theorem, with more conditions and only for an NVIDIA GB10. The
[guide](docs/MATRIX.md#structs-behind-pointers-read-only) goes through this example step by step, also through the
comparison with the C type.

## What is proved today

Besides the tool there are three results of our own, about two functions of one real signing program:

- **Comparing two 256-bit numbers:** when the function returns, its answer is right.
- **The same comparison, constant time:** in our model, for two calls that otherwise start alike, the two numbers change
  neither the path through the code nor the addresses that it touches. This covers only runs without any interruption.
  It says nothing about how long a single instruction takes, and it doesn't rule out leaks through power use or
  speculation.
- **ECDSA signing on secp256k1:** when the function returns, it has written a valid signature of the given message hash,
  or it has reported failure and cleared the output. This doesn't show that ECDSA itself is secure.

The first and the third also cover runs that Linux interrupts. For these we assume, and have not proved, that Linux
gives back registers, memory and hidden processor settings unchanged. All three hold only on an NVIDIA GB10 and under
narrow conditions. **We don't know whether the signing program's own calls meet all of them.** [What is
proved](docs/WHAT-IS-PROVED.md) has the exact claims and what is still open.

## What it does not do

- **It doesn't know what you meant.** A pass says that the code does what your description says. Somebody must read the
  description.
- **It doesn't prove whole programs.** It checks single functions and small groups that call each other. The tool itself
  takes only static Arm programs (AArch64) with fixed addresses. For functions that write a struct, its result is so far
  only provisional.
- **For an ordinary program or a shared library there is no pass, but there is a second way.** Linux loads such files at
  any address. You or your AI agent can prove a function of them by hand: our commands write a part of the proof, and a
  check of ours judges it. Its answer is "checked", or "conditional" if the proof assumes what a called function does.
  Start with [the handbook](docs/by-hand/README.md).
- **It doesn't cover every computer.** For example, programs in a virtual machine are not covered, and most rented
  servers are virtual machines. Nor are processors with the feature FEAT_MTE2, or programs that have device memory
  mapped, such as that of a graphics card. The guide has [the full list](docs/MATRIX.md#what-a-pass-means-and-assumes).
- **It doesn't cover everything that can happen during a call.** A pass doesn't cover, for example, a call that is the
  first to use a page of memory, such as a struct fresh from `malloc`, or a run in which another program changes the
  function's memory.
- **It says nothing about speed.** Nor does a pass tell you whether the running time gives away secrets.

[What you still have to trust](docs/TRUST.md) says what all this rests on, with the faults and gaps that we know.

## Try it

You need Python 3.12 or later, 16 GB of memory (more with many cores), about 40 GB of disk and [a few
packages](docs/BUILDING.md#what-you-need). We have built it only on Linux, on a GB10 and on rented Arm and Intel
servers. On a GB10 with another kernel than ours, read [this](docs/BUILDING.md#read-this-first) first.

```sh
git clone https://github.com/CrocSwap/CertiFFI.git
cd CertiFFI
python3 tools/fetch-inputs.py
lake env true
python3 tools/prebuild.py
lake build
```

The last command takes about an hour with 16 cores. Then follow the [guide](docs/MATRIX.md), or give it to your AI
agent. After every update of the checkout, run the last four commands again, or a result can rest on old parts of the
library.

If you only want to see what a proof by hand tells you, you don't have to build anything: read the answer for a small
function, [sum_ab](docs/by-hand/examples/sum_ab/letter.md).

## Read more

- [Guide](docs/MATRIX.md): check a function of your own
- [Handbook](docs/by-hand/README.md): prove a function by hand if the tool refuses it
- [How a function goes from binary to proof](docs/design/card-pipeline.md)
- [Building and checking](docs/BUILDING.md) and the [list of changes](CHANGELOG.md)

CertiFFI is the top layer of three projects. [IsaWitness](https://github.com/CrocSwap/IsaWitness) describes what each
instruction of the processor does, and [OSWitness](https://github.com/CrocSwap/OSWitness) what Linux may do to a program
while it runs.

## License

[Apache 2.0](LICENSE). Arm is a registered trademark of Arm Limited (or its subsidiaries or affiliates) in the US and/or
elsewhere. NVIDIA and DGX Spark are trademarks of NVIDIA Corporation. CertiFFI is an independent project.
