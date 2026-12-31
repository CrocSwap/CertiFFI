#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Fetch and SHA-256-verify all external CertiFFI gate inputs into $CF_INPUTS_DIR.

Default cache dir: ~/.cache/certiffi-inputs (override with --cache-dir or CF_INPUTS_DIR).
Downloads:
  1. Current and historical signer ELFs from CrocSwap/CertiFFI release inputs-v1.
  2. Evidence captures from the pinned inputs-v1 archives.
  3. Ubuntu linux-nvidia-7.0 (7.0.0-1019.19~24.04.2) kernel source files from Launchpad (GPL-2.0).
  4. The same kernel's package of modules (285 MB, GPL-2.0), of which 8 KB are kept.
     On a GB10 it is not downloaded, unless you pass --kernel-text.

Every file is verified against its pinned SHA-256. Idempotent: already-verified files are reused.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import urllib.request
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import machine_facts

ROOT = Path(__file__).resolve().parents[1]
RELEASE_BASE = "https://github.com/CrocSwap/CertiFFI/releases/download/inputs-v1"
LAUNCHPAD_BASE = (
    "https://launchpad.net/ubuntu/+archive/primary/+sourcefiles/"
    "linux-nvidia-7.0/7.0.0-1019.19~24.04.2"
)

SIGNER = ROOT / "CertiFFI/Programs/Signer"


def signer_images():
    """Resolve the historical reference and current binary by their recipe digests."""
    recipe = json.loads((SIGNER / "Inputs/recipe.json").read_text())
    rows = (SIGNER / "Evidence/images.tsv").read_text().splitlines()
    if not rows or rows[0] != "elf_sha256\tpath":
        raise SystemExit("fetch-inputs: bad image registry header")
    images = {}
    for row in rows[1:]:
        digest, ref = row.split("\t")
        if not re.fullmatch(r"[0-9a-f]{64}", digest) or digest in images:
            raise SystemExit("fetch-inputs: invalid or duplicate image digest")
        if not re.fullmatch(r"@inputs/images/[A-Za-z0-9][A-Za-z0-9_.-]*\.elf", ref):
            raise SystemExit("fetch-inputs: invalid image path")
        images[digest] = ref.removeprefix("@inputs/")

    pins = (recipe["sha256_v1"], recipe["sha256"])
    if any(pin not in images for pin in pins):
        raise SystemExit("fetch-inputs: missing recipe image")
    reference, current = (images[pin] for pin in pins)
    # Keep the intermediate release available to existing consumers.
    intermediate = "images/signer-v2.elf"
    if len({reference, intermediate, current}) != 3:
        raise SystemExit("fetch-inputs: image paths must be distinct")
    files = {
        reference: pins[0],
        intermediate: "d69f2a7503ffc80b2791ba390ec78c6538e89d38c40c60d930692f6e838d607b",
        current: pins[1],
    }
    return reference, current, {
        name: (f"{RELEASE_BASE}/{Path(name).name}", sha) for name, sha in files.items()
    }


REFERENCE_ELF, CURRENT_ELF, ELFS = signer_images()

# These v3 regeneration inputs are content-addressed alongside the evidence.
REGEN = {
    "launch": "ea8a65725cabfec91d7e8207f18e3dd11388e65729c63b131a65961432f19117",
    "rseq": "527da878d05d50470294a07d2d1118ec76acb169668c24b7e1aaaee0e1bb2d93",
    "waypoint": "3025c3ae757da31201a940314a1484d519a6a3fbfe78890656f87c1aa6e26c9e",
}

# Each archive contains regular files named by their SHA-256 digest.
CAPTURE_ARCHIVES = [
    ("cf-captures-v3.tar.gz", "66e8d7248f6e3569f73eb90cc4797a7ffce0da78ce91abd3c34f69565c738bef"),
    ("cf-evidence-v1.tar.gz", "7c3ef329761deb04a8d66d7a6da45af6610e4f883588f44d6a2d770a95ac3240"),
    ("cf-evidence-v2.tar.gz", "750f1ccd532bf9cae6f7070780189ff2293efff611f3eb00e0af55d39b372a86"),
    ("cf-evidence-v3.tar.gz", "1aa6e933e8584a9e0456b840a6e54ab2aa86dd387fccf27147ff0d143115c119"),
    ("cf-evidence-v4.tar.gz", "7da7d02461050e2b6a3dfecdd14cc8a315a220677397a0367e3d588c17c887af"),
    ("cf-evidence-v5.tar.gz", "29ce21942cc7fb8e1d62b23281f2b58a07e06727383ddab06d2193c3d3ee6ce6"),
    ("cf-evidence-v6.tar.gz", "f4485031e5777abff278e9ae5481bb18a0dc824795c5b3e71b7e363f9e316f45"),
]

DSC_NAME = "linux-nvidia-7.0_7.0.0-1019.19~24.04.2.dsc"
MODULES_DEB = "linux-modules-7.0.0-1019-nvidia_7.0.0-1019.19~24.04.2_arm64.deb"
MODULES_URL = f"https://launchpad.net/ubuntu/+archive/primary/+files/{MODULES_DEB}"
MODULES_SHA = "067503b70a8e7ed2a519292a8d2423e904fa0440690b51ffb5164f215b542ce1"
VDSO_MEMBER = "./lib/modules/7.0.0-1019-nvidia/vdso/vdso.so"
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
    rec = SIGNER / "Evidence/records.tsv"
    digests = set(REGEN.values())
    for row in rec.read_text().splitlines()[1:]:
        kind, _, digest = row.split("\t")
        if kind == "artifact":
            digests.add(digest)
    if any(not re.fullmatch(r"[0-9a-f]{64}", d) for d in digests):
        raise SystemExit("fetch-inputs: invalid capture digest")

    cap_dir = cache / "captures"
    cap_dir.mkdir(parents=True, exist_ok=True)
    missing = {d for d in digests if not (cap_dir / d).is_file() or sha256_file(cap_dir / d) != d}
    for filename, tar_sha in CAPTURE_ARCHIVES:
        if not missing:
            break
        tar_path = cache / filename
        download(f"{RELEASE_BASE}/{filename}", tar_path, tar_sha)
        with tarfile.open(tar_path, "r:gz") as tf:
            for member in tf:
                if not member.isfile() or member.name not in missing:
                    continue
                with tf.extractfile(member) as src:
                    data = src.read()
                if hashlib.sha256(data).hexdigest() != member.name:
                    raise SystemExit(f"fetch-inputs: corrupt capture {member.name} in {filename}")
                with tempfile.NamedTemporaryFile(dir=cap_dir, delete=False) as out:
                    out.write(data)
                tmp = Path(out.name)
                tmp.chmod(0o644)
                tmp.replace(cap_dir / member.name)
                missing.remove(member.name)
    if missing:
        raise SystemExit(f"fetch-inputs: {len(missing)} capture blob(s) missing after extraction")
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


def fetch_kernel_text(cache: Path) -> None:
    """The kernel text of the pinned kernel, for prebuild.py on other computers (see machine_facts.py)."""
    target = cache / machine_facts.KERNEL_TEXT
    if not machine_facts.other_computer():
        print("kernel text: not fetched, because this may be a GB10, whose own kernel text is read")
        return
    get_kernel_text(target)


def get_kernel_text(target: Path) -> None:
    if target.is_file() and sha256_file(target) == machine_facts.KERNEL_TEXT_SHA:
        print(f"kernel text: verified {target}")
        return
    if not shutil.which("dpkg-deb"):
        raise SystemExit("fetch-inputs: dpkg-deb (package dpkg) is required to unpack Ubuntu's kernel package")
    with tempfile.TemporaryDirectory(prefix="cf-kmod-") as td:
        deb = Path(td) / MODULES_DEB
        download(MODULES_URL, deb, MODULES_SHA)
        with subprocess.Popen(["dpkg-deb", "--fsys-tarfile", str(deb)], stdout=subprocess.PIPE) as p:
            data = None
            with tarfile.open(fileobj=p.stdout, mode="r|") as tf:
                for member in tf:
                    if member.name == VDSO_MEMBER:
                        data = tf.extractfile(member).read()
                        break
            p.kill()
    if data is None:
        raise SystemExit(f"fetch-inputs: {VDSO_MEMBER} is not in {MODULES_DEB}")
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(machine_facts.kernel_text(data))
    print(f"kernel text: derived {target}")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cache-dir", type=Path,
                    default=Path(os.environ.get("CF_INPUTS_DIR", str(Path.home() / ".cache" / "certiffi-inputs"))))
    ap.add_argument("--skip-kernel", action="store_true", help="Skip Ubuntu kernel source download (testing only)")
    ap.add_argument("--kernel-text", action="store_true", help="Fetch the kernel text also on a GB10 (for one that is not the pinned one. On the pinned GB10 leave it out: there the build must read the machine and stop if it has changed)")
    args = ap.parse_args()
    cache = args.cache_dir.expanduser().resolve()
    cache.mkdir(parents=True, exist_ok=True)
    for rel, (url, sha) in ELFS.items():
        download(url, cache / rel, sha)
    print(f"images: verified {len(ELFS)} ELFs in {cache / 'images'}")
    fetch_captures(cache)
    if not args.skip_kernel:
        fetch_kernel(cache)
        if args.kernel_text:
            get_kernel_text(cache / machine_facts.KERNEL_TEXT)
        else:
            fetch_kernel_text(cache)
    regen_dir = cache / "captures"
    inputs_local = cache / "inputs.local"
    lines = [
        f"--elf-v1\t{cache / REFERENCE_ELF}",
        f"--elf\t{cache / CURRENT_ELF}",
        f"--launch\t{regen_dir / REGEN['launch']}",
        f"--rseq\t{regen_dir / REGEN['rseq']}",
        f"--waypoint\t{regen_dir / REGEN['waypoint']}",
    ]
    inputs_local.write_text("\n".join(lines) + "\n")
    print(f"inputs.local: wrote {inputs_local}")
    print(f"All CertiFFI external inputs verified in {cache}")


if __name__ == "__main__":
    main()
