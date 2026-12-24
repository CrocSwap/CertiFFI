# Building and checking CertiFFI

The [README](../README.md) has the short version. This page covers the details.

## Read this first

A full build currently works only on an NVIDIA GB10 (DGX Spark) running the exact kernel we pinned, because CertiFFI
builds [OSWitness](https://github.com/CrocSwap/OSWitness), which has that limit today. We plan to remove it.

## What you need

- **[`elan`](https://github.com/leanprover/elan)**, which installs the Lean version in [`lean-toolchain`](../lean-toolchain):
  ```sh
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
  export PATH="$HOME/.elan/bin:$PATH"
  ```
- **Git** and **Python 3.11 or later**.
- **Compilers and binary tools:** `build-essential`, `clang`, GNU binutils and `dpkg-dev` on Ubuntu.
- **16 GB of memory** and **about 18 GB of disk**, including the other two projects and downloaded inputs.

The [`Dockerfile`](../Dockerfile) sets all of this up on Ubuntu 24.04. It still needs a matching GB10 underneath,
because a container shares its host's kernel and processor:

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

Run `lake env true` before `prebuild.py` so the OSWitness generator is available.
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

After building:

```sh
python3 tools/gates.py
```

This confirms, among other things, that no extra axioms or shortcuts appear, that every claim matches what was proved,
that every assumption is recorded, and that generated files match their source binaries. If an input is missing, a check
fails instead of being skipped. Add `--no-semantic` for a quicker check that doesn't need a build.

## Finding your way around

| Path | What's there |
|---|---|
| `CertiFFI/Card/`, `CertiFFI/Abi/`, `CertiFFI/Math/` | Reusable machinery for any program |
| `CertiFFI/Programs/Signer/` | The signing program: specifications, proofs and evidence |
| `CertiFFI/Programs/Signer/Evidence/claims.tsv` | The proved statements. The README says which part of each we claim. |
| `CertiFFI/Programs/Signer/Evidence/premises.tsv` | The mathematical facts and processor-model assumptions. The conditions on machine, Linux and process are in the theorem statements; the README explains them. |
| `tools/walk_gen/` | The tools that turn instructions into Lean |
| `docs/design/card-pipeline.md` | How a function goes from binary to proof |
