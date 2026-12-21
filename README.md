# CertiFFI

Machine-checked end-to-end verification of compiled AArch64 programs over [OSWitness](https://github.com/CrocSwap/OSWitness) and [IsaWitness](https://github.com/CrocSwap/IsaWitness).

## Prerequisites

- **Lean 4 toolchain** (exact version in [`lean-toolchain`](lean-toolchain), currently `leanprover/lean4:v4.35.0`), installed via [`elan`](https://github.com/leanprover/elan):
  ```sh
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
  export PATH="$HOME/.elan/bin:$PATH"
  ```
- **Git**, **Python 3.10+**, **GNU binutils** (`objdump`, `readelf`, `nm`; override with `OBJDUMP`/`READELF`/`NM` if prefixed, e.g. `aarch64-linux-gnu-objdump` or Homebrew `gobjdump`), and **`dpkg-dev`** (`dpkg-source`, for unpacking the pinned Ubuntu kernel source).
- Or use the included [`Dockerfile`](Dockerfile) (`ubuntu:24.04` with all prerequisites pre-installed):
  ```sh
  docker build -t certiffi-env .
  ```

## Clone, Fetch Inputs, and Build

```sh
git clone https://github.com/CrocSwap/CertiFFI.git
cd CertiFFI
python3 tools/fetch-inputs.py   # downloads + SHA-256-verifies ELFs, capture blobs, and Ubuntu kernel source into ~/.cache/certiffi-inputs
python3 tools/prebuild.py       # generates and SHA-256-verifies the 528 derived Lean/TSV inputs before Lake resolves imports
lake build
```

- Set `CF_INPUTS_DIR=/path/to/dir` (or `--cache-dir`) to customize the external inputs cache directory.
- `lake build` automatically fetches the pinned `IsaWitness` and `OSWitness` commits from GitHub. For offline/local mirrors, configure Git URL rewriting before `lake build`:
  ```sh
  git config --global url."/path/to/local/IsaWitness".insteadOf "https://github.com/CrocSwap/IsaWitness.git"
  git config --global url."/path/to/local/OSWitness".insteadOf "https://github.com/CrocSwap/OSWitness.git"
  ```

### Resource Expectations

- **RAM:** >= 16 GiB (each Lean job uses `-M12288`, 12 GiB cap).
- **Disk:** ~18 GiB (checkout, `.lake/packages/{IsaWitness,OSWitness}`, build artifacts, and `~/.cache/certiffi-inputs`).
- **Build time:** ~5–15 min incremental (with `IsaWitness` and `OSWitness` already built); ~30–45 min cold on 20 cores (~60–90 min on 4 fast cores).

## Running the Gates

Run the full admission gate suite **after `lake build`** and `python3 tools/fetch-inputs.py`:

```sh
python3 tools/gates.py
```

Every gate is enforcing and fails closed if any external input is missing (naming `python3 tools/fetch-inputs.py`). For static/text-only checks before `lake build`, pass `--no-semantic`.
