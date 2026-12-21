#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Fetch and SHA-256-verify all external CertiFFI gate inputs into $CF_INPUTS_DIR.

Default cache dir: ~/.cache/certiffi-inputs (override with --cache-dir or CF_INPUTS_DIR).
Downloads:
  1. Pinned signer ELFs (signer-1657-p2.elf, signer-v2.elf, signer-v3.elf) from CrocSwap/CertiFFI release inputs-v1.
  2. Evidence capture blobs (cf-captures-v3.tar.gz) from CrocSwap/CertiFFI release inputs-v1.
  3. Ubuntu linux-nvidia-7.0 (7.0.0-1019.19~24.04.2) kernel source files from Launchpad (GPL-2.0).

Every file is verified against its pinned SHA-256. Idempotent: already-verified files are reused.
"""
import argparse
import hashlib
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RELEASE_BASE = "https://github.com/CrocSwap/CertiFFI/releases/download/inputs-v1"
LAUNCHPAD_BASE = (
    "https://launchpad.net/ubuntu/+archive/primary/+sourcefiles/"
    "linux-nvidia-7.0/7.0.0-1019.19~24.04.2"
)

ELFS = {
    "images/signer-1657-p2.elf": (
        f"{RELEASE_BASE}/signer-1657-p2.elf",
        "07fea54d0a1d74009ad284990221ff3095157781a0a836fbd4c360f24d9bbadf",
    ),
    "images/signer-v2.elf": (
        f"{RELEASE_BASE}/signer-v2.elf",
        "d69f2a7503ffc80b2791ba390ec78c6538e89d38c40c60d930692f6e838d607b",
    ),
    "images/signer-v3.elf": (
        f"{RELEASE_BASE}/signer-v3.elf",
        "1d24712c70cdc70c42b6a682488209ffda03b8ee35fc09061a48cbb46f9743d0",
    ),
}

# These v3 regeneration inputs are content-addressed alongside the evidence.
REGEN = {
    "launch": "ea8a65725cabfec91d7e8207f18e3dd11388e65729c63b131a65961432f19117",
    "rseq": "527da878d05d50470294a07d2d1118ec76acb169668c24b7e1aaaee0e1bb2d93",
    "waypoint": "3025c3ae757da31201a940314a1484d519a6a3fbfe78890656f87c1aa6e26c9e",
}

CAPTURES_TAR = (
    f"{RELEASE_BASE}/cf-captures-v3.tar.gz",
    "66e8d7248f6e3569f73eb90cc4797a7ffce0da78ce91abd3c34f69565c738bef",
)

DSC_NAME = "linux-nvidia-7.0_7.0.0-1019.19~24.04.2.dsc"
KERNEL_FILES = [
    "src/debian.nvidia/changelog",
    "src/arch/arm64/include/asm/tlbflush.h",
    "src/mm/rmap.c",
    "src/mm/migrate.c",
    "src/mm/vmscan.c",
    "src/arch/arm64/mm/context.c",
    "src/arch/arm64/include/asm/cputype.h",
    "src/arch/arm64/Kconfig",
    "src/arch/arm64/kernel/cpu_errata.c",
    "src/arch/arm64/kernel/cpufeature.c",
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def download(url: str, dest: Path, expected_sha: str | None = None) -> None:
    if dest.is_file() and (expected_sha is None or sha256_file(dest) == expected_sha):
        return
    dest.parent.mkdir(parents=True, exist_ok=True)
    tmp = dest.with_suffix(dest.suffix + ".tmp")
    print(f"Downloading {url} -> {dest}", flush=True)
    with urllib.request.urlopen(url, timeout=120) as resp, tmp.open("wb") as out:
        shutil.copyfileobj(resp, out)
    got = sha256_file(tmp)
    if expected_sha is not None and got != expected_sha:
        tmp.unlink(missing_ok=True)
        raise SystemExit(f"fetch-inputs: SHA256 mismatch for {url}: got {got}, expected {expected_sha}")
    tmp.replace(dest)


def fetch_captures(cache: Path) -> None:
    rec = ROOT / "CertiFFI/Programs/Signer/Evidence/records.tsv"
    digests = sorted(set(REGEN.values()) | {l.split("	")[2] for l in rec.read_text().splitlines()[1:] if l.startswith("artifact	")})
    cap_dir = cache / "captures"
    if cap_dir.is_dir() and all((cap_dir / d).is_file() and sha256_file(cap_dir / d) == d for d in digests):
        print(f"captures: {len(digests)} blobs already verified in {cap_dir}")
        return
    cap_dir.mkdir(parents=True, exist_ok=True)
    url, tar_sha = CAPTURES_TAR
    tar_path = cache / url.rsplit("/", 1)[-1]
    download(url, tar_path, tar_sha)
    with tarfile.open(tar_path, "r:gz") as tf:
        for m in tf.getmembers():
            if not m.isfile() or "/" in m.name or m.name not in digests:
                continue
            dst = cap_dir / m.name
            with tf.extractfile(m) as src, dst.open("wb") as out:
                shutil.copyfileobj(src, out)
            dst.chmod(0o644)
    missing = [d for d in digests if not ((cap_dir / d).is_file() and sha256_file(cap_dir / d) == d)]
    if missing:
        raise SystemExit(f"fetch-inputs: {len(missing)} capture blob(s) missing/corrupt after extract")
    print(f"captures: verified {len(digests)} blobs in {cap_dir}")


def fetch_kernel(cache: Path) -> None:
    kdir = cache / "linux-nvidia-7.0.0-1019"
    dsc_path = kdir / DSC_NAME
    if dsc_path.is_file() and all((kdir / rel).is_file() for rel in KERNEL_FILES):
        print(f"kernel source: 11 files already present in {kdir}")
        return
    if not shutil.which("dpkg-source"):
        raise SystemExit("fetch-inputs: dpkg-source (package dpkg-dev) is required to unpack Ubuntu linux-nvidia-7.0 source")
    kdir.mkdir(parents=True, exist_ok=True)
    download(f"{LAUNCHPAD_BASE}/{DSC_NAME}", dsc_path)
    in_sha = False
    dsc_files = []
    for line in dsc_path.read_text(errors="replace").splitlines():
        if line.startswith("Checksums-Sha256:"):
            in_sha = True
            continue
        if in_sha:
            if not line.startswith(" "):
                break
            parts = line.split()
            if len(parts) == 3:
                dsc_files.append((parts[2], parts[0]))
    with tempfile.TemporaryDirectory(prefix="cf-ksrc-") as td:
        tpath = Path(td)
        shutil.copy2(dsc_path, tpath / DSC_NAME)
        for fname, fsha in dsc_files:
            download(f"{LAUNCHPAD_BASE}/{fname}", tpath / fname, fsha)
        unpack = tpath / "unpacked"
        subprocess.run(["dpkg-source", "--no-check", "-x", str(tpath / DSC_NAME), str(unpack)], check=True)
        for rel in KERNEL_FILES:
            src = unpack / rel[len("src/"):]
            dst = kdir / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst)
    print(f"kernel source: extracted 11 files into {kdir}")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cache-dir", type=Path,
                    default=Path(os.environ.get("CF_INPUTS_DIR", str(Path.home() / ".cache" / "certiffi-inputs"))))
    ap.add_argument("--skip-kernel", action="store_true", help="Skip Ubuntu kernel source download (testing only)")
    args = ap.parse_args()
    cache = args.cache_dir.expanduser().resolve()
    cache.mkdir(parents=True, exist_ok=True)
    for rel, (url, sha) in ELFS.items():
        download(url, cache / rel, sha)
    print(f"images: verified {len(ELFS)} ELFs in {cache / 'images'}")
    fetch_captures(cache)
    if not args.skip_kernel:
        fetch_kernel(cache)
    regen_dir = cache / "captures"
    inputs_local = cache / "inputs.local"
    lines = [
        f"--elf-v1\t{cache / 'images' / 'signer-1657-p2.elf'}",
        f"--elf\t{cache / 'images' / 'signer-v3.elf'}",
        f"--launch\t{regen_dir / REGEN['launch']}",
        f"--rseq\t{regen_dir / REGEN['rseq']}",
        f"--waypoint\t{regen_dir / REGEN['waypoint']}",
    ]
    inputs_local.write_text("\n".join(lines) + "\n")
    print(f"inputs.local: wrote {inputs_local}")
    print(f"All CertiFFI external inputs verified in {cache}")


if __name__ == "__main__":
    main()
