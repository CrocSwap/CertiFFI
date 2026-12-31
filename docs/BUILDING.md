# Building and checking CertiFFI

The [README](../README.md) has the short version. This page covers the details.

**Where you can build.** We build on an NVIDIA GB10 (DGX Spark). We have also built everything from nothing on two
rented servers with Ubuntu 24.04, one with an Arm processor and one with an Intel processor. The Lean source files
were the same there, byte for byte. We have not tried AMD, macOS or Windows.
[OSWitness](https://github.com/CrocSwap/OSWitness) needs facts about our GB10. On another computer the build takes
them from our records, so it says nothing about the computer it runs on. If you have a GB10 of your own, read
[this](#read-this-first) first. All this is about building. Our three results are limited to the GB10,
as described in [What is proved](WHAT-IS-PROVED.md#where-it-stands). A pass on your own function is not limited to the GB10, but it has its own [conditions on the
processor and the system](MATRIX.md#what-a-pass-means-and-assumes). For example, it doesn't cover a program in a
virtual machine, and most rented servers are virtual machines. You can build and run the tool there, but a pass doesn't
speak about programs that run there. The second theorem, about interrupted runs, is again only for the GB10.

## Read this first

CertiFFI builds [OSWitness](https://github.com/CrocSwap/OSWitness), which needs two facts about a machine: the ID
registers of its processor and 8 KB of kernel text. It accepts only those of our NVIDIA GB10 (DGX Spark) with the kernel
we pinned. Where they come from depends on your computer:

- **On x86-64, or on Arm with other processor cores than the GB10,** the build uses the values that we recorded on our
  GB10, checks their hashes, and says so. `fetch-inputs.py` downloads a kernel package of Ubuntu for this (285 MB,
  GPL-2.0) and keeps 8 KB made from it. Such a build says nothing about the computer it runs on.
- **On a GB10, or on Arm if the script can't tell which cores it has,** the build reads the machine and stops if the
  facts are not those of our GB10 and its kernel. Then you can build with the recorded values. We have not tried this on
  another GB10:
  ```sh
  python3 tools/fetch-inputs.py --kernel-text
  python3 tools/prebuild.py --recorded-machine-facts
  ```

We have built everything from nothing on two rented servers with Ubuntu 24.04 and Linux 7.0.0-1021-aws. With an Intel
Xeon 8488C and 48 virtual cores `lake build` took about 43 minutes. With an Arm Neoverse-V2, on 72 cores and beside
other work, it took about 65 minutes. With 16 cores of the same kind and nothing else running, it took 65 to 67 minutes
in four runs. The Lean source files, also the generated ones, were the same as on our GB10, byte for byte. The compiled
`.olean` files were the same on both servers. In a folder with another path a few of them can differ, because they
contain the path of the folder in which they were built. Some side files, such as `.olean.private`, can differ from
build to build, too; we have not looked into the reason. On both servers the tool then passed the example `token_len`
of the [guide](MATRIX.md) and refused a wrong model of it. We have not tried AMD, macOS or Windows.

## What you need

- **[`elan`](https://github.com/leanprover/elan)**, which installs the Lean version in [`lean-toolchain`](../lean-toolchain):
  ```sh
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
  export PATH="$HOME/.elan/bin:$PATH"
  ```
- **Git**, **`curl`** and **Python 3.12 or later**.
- **Compilers and binary tools:** `build-essential`, `clang`, GNU binutils and `dpkg-dev` on Ubuntu.
  On an x86-64 computer also `binutils-aarch64-linux-gnu`.
  On a fresh Ubuntu 24.04:
  ```sh
  sudo apt-get update
  sudo apt-get install -y git curl python3 build-essential clang binutils dpkg-dev
  ```
- **16 GB of memory** and **about 45 GB of disk**, including Lean, the other two projects, downloaded inputs, and all
  of IsaWitness compiled for the checks (about 3 GB). Many cores at once need more memory: with 48 the build used up to
  about 80 GB, with 32 (Neoverse-V2) up to about 60 GB.

The [`Dockerfile`](../Dockerfile) sets this up on Ubuntu 24.04. A container shares its host's kernel and processor, so
[the first section](#read-this-first) applies to it, too. On an x86-64 computer the image lacks
`binutils-aarch64-linux-gnu`. We have not tried the image on a computer other than a GB10.

Clone the repository first, see [Building](#building), and run these in its folder:

```sh
docker build -t certiffi-env .
docker run --rm --security-opt seccomp=unconfined -it certiffi-env
```

The `seccomp` option is there because some tests set up their own system-call filter.

## Building

```sh
git clone https://github.com/CrocSwap/CertiFFI.git
cd CertiFFI
python3 tools/fetch-inputs.py   # downloads the binaries and evidence the proofs refer to, and checks their hashes
lake env true                  # checks out the dependencies pinned in lake-manifest.json
python3 tools/prebuild.py       # generates Lean files from those inputs, and checks their hashes too
lake build
```

The last command, `lake build`, takes about an hour: in four runs on rented Arm servers with 16 cores (Neoverse-V2) and
61 GB of memory it took 65 to 67 minutes. With 32 cores of the same kind it took 47 and 51 minutes. If you are an AI
agent, start it in the background and wait with one long command. Looking every few minutes costs you more than it
tells you.

It prints about 21,500 warnings. Nearly all of them are hints of Lean on style, on names that are used in two places,
or on old names. None of them says `sorry`, Lean's word for a gap in a proof. The build is good if the last line says
"Build completed successfully".

**After every update of the checkout,** for example with `git pull`, run the last four commands again before you use
the tools. Until then a result can rest on old compiled parts of the library, even if the message names the new
commit. The tools do not always notice this. If you have a result from a checkout that was updated and not built
again, build and run it again.

If a run of the tool was stopped in the middle, it can leave a folder `CertiFFI/Programs/Matrix…` behind. The commands
for proofs by hand can then say that the library is not up to date, although nothing is wrong with it. If no run of the
tool is going on in this checkout, delete that folder. `git status` shows it.

Run `lake env true` before `prebuild.py` so the OSWitness generator is available. Without it `prebuild.py` stops with
exit code 3 and says what to do.
The prebuild step prepares both the CertiFFI sources and the OSWitness machine profile.

On a 20-core GB10, allow about 45 minutes for IsaWitness. With IsaWitness already built,
OSWitness v0.15 took 90 seconds on 15 cores. With both dependencies already built,
a cold build of all CertiFFI libraries at revision `4c48d66f` took about 51 minutes on GB10.
These measurements exclude downloads and checks.

Downloads go to `~/.cache/certiffi-inputs`. Set `CF_INPUTS_DIR` to use another folder. To use local copies of the other
two projects:

```sh
git config --global url."/path/to/local/IsaWitness".insteadOf "https://github.com/CrocSwap/IsaWitness.git"
git config --global url."/path/to/local/OSWitness".insteadOf "https://github.com/CrocSwap/OSWitness.git"
```

## Checking

After building, compile the rest of IsaWitness, too: `lake build` makes only what CertiFFI uses, and nine checks need
all of it (5 to 6 minutes with 32 cores, and about 3 GB of disk):

```sh
lake build @IsaWitness
python3 tools/gates.py
```

If all are OK, or all but `C-constraint`, this confirms, among other things, that no extra axioms or shortcuts appear,
that every claim matches what was proved, that every assumption is recorded, and that generated files match their
source binaries.

Each of the 27 checks ends with OK, NOT RUN or FAILED. **On a computer that isn't a GB10 the best result is "26 OK, 0
failed, 1 not run", with exit code 3.** The one is `C-constraint`: one part of it needs the kernel of our own computer.
That says nothing against your build. On a GB10 of your own with another kernel than ours, or on Arm if the script
can't tell which cores it has, `C-constraint` says FAILED instead, and the exit code is 1. If it has just two findings,
one that begins with `VDSO:` and one that names `registry.py` and ends with `kernel text drift`, they come from the
kernel, not from your build. We have not tried these checks on x86-64.

Only OK says something about your copy, and "ran only in part" names what is left out. NOT RUN means that something the
check needs isn't there; the lines below it say what, and how to get it. If you leave out `lake build @IsaWitness`,
nine more checks are NOT RUN. FAILED means that a check found something wrong, or that something it
needs is there but damaged or incomplete, for example if one of the downloaded files is missing. If git, binutils, lake,
a package or all downloaded files are missing, the checks that need them say NOT RUN. The first lines then name what is
missing, with the word MISSING, and how to get it.

The exit code is 0 if all checks ran and are OK, 1 if at least one failed (also if others did not run), 2 for wrong
arguments, and 3 if none failed, but some did not run. Add `--no-semantic` for a quicker check that doesn't need a
build. Four checks are then left out, and others run only in part; the last line says how many. One of the four is
`G-exec`, which looks for extra axioms and for `sorry`: so the quicker check does not tell you whether there are any.
The exit code doesn't show this: checks that `--no-semantic` leaves out don't change it.

## Finding your way around

| Path | What's there |
|---|---|
| `CertiFFI/Card/`, `CertiFFI/Abi/`, `CertiFFI/Math/` | Reusable machinery for any program |
| `CertiFFI/Programs/Signer/` | The signing program: specifications, proofs and evidence |
| `CertiFFI/Programs/Signer/Evidence/claims.tsv` | The proved statements. [What is proved](WHAT-IS-PROVED.md) says which part of each we claim. |
| `CertiFFI/Programs/Signer/Evidence/premises.tsv` | The recorded assumptions about the processor model. The conditions on machine, Linux and process are in the theorem statements; [What is proved](WHAT-IS-PROVED.md) and [What you still have to trust](TRUST.md) explain them. |
| `tools/walk_gen/` | The tools that turn instructions into Lean |
| `docs/design/card-pipeline.md` | How a function goes from binary to proof |
