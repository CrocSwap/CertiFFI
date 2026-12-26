#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""D2903: Machine-independent CT kernel build & never-tracked listing generator (D2177, D2881).

Compiles the 6 CT kernel units with pinned clang flags:
  -O2 -mgeneral-regs-only -fno-builtin -fno-vectorize -fno-slp-vectorize
  -ffreestanding -fno-stack-protector -fno-jump-tables
  (+ -march=armv8.5-a+sb for ct_envelope.S)
Packs libct_kernel.a and extracts generated per-function instruction-word listings
(JSON + text) into the build directory (never tracked in git).
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

C_UNITS = ["ct_fe.c", "ct_sc.c", "ct_ec.c", "ct_sha256.c", "ct_sign.c"]
S_UNITS = ["ct_envelope.S"]
TARGET = "--target=aarch64-unknown-linux-gnu"  # the same code on every computer
BASE_CFLAGS = [
    TARGET,
    "-O2",
    "-mgeneral-regs-only",
    "-fno-builtin",
    "-fno-vectorize",
    "-fno-slp-vectorize",
    "-ffreestanding",
    "-fno-stack-protector",
    "-fno-jump-tables",
    "-fno-optimize-sibling-calls",
    "-Wall",
    "-Wextra",
    "-Werror",
]
ENVELOPE_FLAGS = [TARGET, "-march=armv8.5-a+sb"]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def resolve_clang(explicit: str) -> Path:
    if explicit:
        p = Path(explicit)
        if not p.is_file():
            raise RuntimeError(f"clang not found at {p}")
        return p
    env_c = os.environ.get("CT_KERNEL_CLANG") or os.environ.get("LEAN_CLANG")
    if env_c and Path(env_c).is_file():
        return Path(env_c)
    # Try resolving Lean's bundled clang via `lean --print-prefix`
    lean_bin = shutil.which("lean") or str(Path.home() / ".elan/bin/lean")
    if Path(lean_bin).exists():
        r = subprocess.run([lean_bin, "--print-prefix"], capture_output=True, text=True,
                           cwd=Path(__file__).resolve().parents[2])  # the pinned Lean, not the default one
        if r.returncode == 0:
            cand = Path(r.stdout.strip()) / "bin/clang"
            if cand.is_file():
                return cand
    found = shutil.which("clang")
    if found:
        return Path(found)
    raise RuntimeError("Could not locate clang (pass --clang or set CT_KERNEL_CLANG)")


def resolve_tool(name: str, clang: Path) -> str:
    sib = clang.parent / name
    if sib.is_file():
        return str(sib)
    found = shutil.which(name)
    if found:
        return found
    raise RuntimeError(f"Could not locate {name}")


def parse_objdump_functions(obj_path: Path, objdump: str) -> list:
    """Parse `objdump -d -r` into per-function instruction word + relocation lists."""
    r = subprocess.run([objdump, "-d", "-r", str(obj_path)], capture_output=True, text=True, check=True)
    funcs = []
    cur = None
    fn_re = re.compile(r"^([0-9a-f]+)\s+<([^>]+)>:\s*$")
    ins_re = re.compile(r"^\s*([0-9a-f]+):\s+([0-9a-f]{8})\s+(.*)$")
    rel_re = re.compile(r"^\s*([0-9a-f]+):\s+(\S+)\s+(.*)$")
    for line in r.stdout.splitlines():
        m = fn_re.match(line)
        if m:
            cur = {
                "unit": obj_path.name,
                "name": m.group(2),
                "start_addr": int(m.group(1), 16),
                "words": [],
            }
            funcs.append(cur)
            continue
        if cur is None:
            continue
        m = ins_re.match(line)
        if m:
            cur["words"].append({
                "addr": int(m.group(1), 16),
                "word": int(m.group(2), 16),
                "hex": f"0x{m.group(2)}",
                "disasm": " ".join(m.group(3).split()),
                "relocs": [],
            })
            continue
        m = rel_re.match(line)
        if m and cur["words"]:
            rel_addr = int(m.group(1), 16)
            if rel_addr != cur["words"][-1]["addr"]:
                raise RuntimeError(
                    f"Relocation address {rel_addr:#x} != preceding instruction {cur['words'][-1]['addr']:#x} "
                    f"in {obj_path.name}:{cur['name']}"
                )
            cur["words"][-1]["relocs"].append({
                "addr": rel_addr,
                "type": m.group(2),
                "target": m.group(3).strip(),
            })
    return funcs


def main():
    ap = argparse.ArgumentParser(description="D2903 CT kernel build & listing generator")
    ap.add_argument("--src-dir", required=True, help="Directory containing ct_*.c, ct_kernel.h, ct_envelope.S")
    ap.add_argument("--out-dir", required=True, help="Generated output directory (never tracked in git)")
    ap.add_argument("--clang", default="", help="Explicit path to clang binary")
    ap.add_argument("--clang-sha256", default="", help="Optional pinned SHA-256 of clang binary")
    args = ap.parse_args()

    t0 = time.monotonic()
    src_dir = Path(args.src_dir).resolve()
    out_dir = Path(args.out_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    clang = resolve_clang(args.clang)
    clang_sha = sha256_file(clang)
    if args.clang_sha256 and clang_sha != args.clang_sha256:
        raise RuntimeError(f"clang sha256 mismatch: {clang_sha} != {args.clang_sha256}")
    clang_ver = subprocess.run([str(clang), "--version"], capture_output=True, text=True, check=True).stdout.splitlines()[0]

    try:
        ar = resolve_tool("llvm-ar", clang)
    except RuntimeError:
        ar = resolve_tool("ar", clang)
    # The plain objdump of an Intel or AMD Linux cannot read Arm code.
    objdump = shutil.which("aarch64-linux-gnu-objdump") or shutil.which("objdump") or resolve_tool("llvm-objdump", clang)
    headers = clang.parent.parent / "include" / "clang"  # shipped with Lean
    include = ["-isystem", str(headers)] if (headers / "stdint.h").is_file() else []

    objs = []
    all_funcs = []
    for unit in C_UNITS:
        src = src_dir / unit
        obj = out_dir / (src.stem + ".o")
        cmd = [str(clang), *BASE_CFLAGS, *include, "-I", str(src_dir), "-c", str(src), "-o", str(obj)]
        subprocess.run(cmd, check=True)
        objs.append(obj)
        all_funcs.extend(parse_objdump_functions(obj, objdump))

    for unit in S_UNITS:
        src = src_dir / unit
        obj = out_dir / (src.stem + ".o")
        cmd = [str(clang), *ENVELOPE_FLAGS, "-c", str(src), "-o", str(obj)]
        subprocess.run(cmd, check=True)
        objs.append(obj)
        all_funcs.extend(parse_objdump_functions(obj, objdump))

    archive = out_dir / "libct_kernel.a"
    if archive.exists():
        archive.unlink()
    subprocess.run([ar, "rcsD", str(archive), *[str(o) for o in objs]], check=True)

    listings = {
        "clang_path": str(clang),
        "clang_version": clang_ver,
        "clang_sha256": clang_sha,
        "cflags": BASE_CFLAGS,
        "envelope_flags": ENVELOPE_FLAGS,
        "archive": str(archive),
        "archive_sha256": sha256_file(archive),
        "functions": all_funcs,
    }
    (out_dir / "listings.json").write_text(json.dumps(listings, indent=2) + "\n", encoding="utf-8")

    # Human-readable generated listing
    lines = [
        f"# Generated CT kernel listing (D2177: generated, never tracked)",
        f"# clang: {clang_ver} (sha256 {clang_sha})",
        f"# archive: {archive.name} (sha256 {listings['archive_sha256']})",
        "",
    ]
    for fn in all_funcs:
        lines.append(f"## {fn['name']} ({fn['unit']}, {len(fn['words'])} words)")
        for w in fn["words"]:
            rel = f"  ; reloc={w['relocs']}" if w["relocs"] else ""
            lines.append(f"  {w['addr']:04x}: {w['hex']}  {w['disasm']}{rel}")
        lines.append("")
    (out_dir / "listings.txt").write_text("\n".join(lines), encoding="utf-8")

    dt = time.monotonic() - t0
    print(json.dumps({
        "status": "OK",
        "wall_s": round(dt, 3),
        "clang_version": clang_ver,
        "clang_sha256": clang_sha,
        "archive": str(archive),
        "archive_sha256": listings["archive_sha256"],
        "function_count": len(all_funcs),
        "total_words": sum(len(f["words"]) for f in all_funcs),
    }, indent=2))


if __name__ == "__main__":
    try:
        main()
    except Exception as e:
        print(f"ERROR: {e}", file=sys.stderr)
        sys.exit(1)
