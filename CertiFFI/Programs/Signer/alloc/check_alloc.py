#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Build, ABI-verify, disassembly-check, and unit-test CertiFFI/Programs/Signer/alloc/signer_alloc.c."""
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ALLOC_DIR = Path(__file__).resolve().parent

REQUIRED_DEFINED = {
    "signer_arena", "signer_arena_bump", "signer_arena_mark",
    "signer_arena_seal_mark", "signer_arena_scrub_reset",
    "lean_alloc_small_object_core", "lean_mi_theap_cache_init", "lean_g_tls",
    "mi_malloc", "mi_free", "mi_free_size", "mi_new_n",
    "malloc", "free", "calloc", "realloc",
    "aligned_alloc", "memalign", "posix_memalign", "valloc", "pvalloc", "malloc_usable_size",
}

def find_tool(env_name, candidates):
    val = os.environ.get(env_name)
    if val:
        return val
    for c in candidates:
        p = shutil.which(c)
        if p:
            return p
    raise SystemExit(f"check_alloc: missing tool ({env_name} / {candidates})")

def main():
    cc = find_tool("CC", ["aarch64-linux-gnu-gcc-13", "gcc", "cc"])
    nm = find_tool("NM", ["nm", "aarch64-linux-gnu-nm"])
    objdump = find_tool("OBJDUMP", ["objdump", "aarch64-linux-gnu-objdump"])

    with tempfile.TemporaryDirectory(prefix="cf-alloc-check-") as td:
        tmp = Path(td)
        obj = tmp / "signer_alloc.o"
        subprocess.run(
            [cc, "-O2", "-fPIC", "-D_FORTIFY_SOURCE=0", "-Wall", "-Wextra", "-Werror",
             "-c", str(ALLOC_DIR / "signer_alloc.c"), "-o", str(obj)],
            check=True,
        )

        # 1. Symbol ABI check
        nm_out = subprocess.check_output([nm, "-g", str(obj)], text=True)
        defined, undef = set(), set()
        for line in nm_out.splitlines():
            parts = line.split()
            if len(parts) == 2 and parts[0] == "U":
                undef.add(parts[1])
            elif len(parts) == 3:
                defined.add(parts[2])
        missing = REQUIRED_DEFINED - defined
        if missing:
            raise SystemExit(f"check_alloc: missing required symbols: {sorted(missing)}")
        bad_undef = [s for s in undef if "_mi_" in s or "mimalloc" in s or "memset_chk" in s]
        if bad_undef:
            raise SystemExit(f"check_alloc: forbidden undefined symbols: {bad_undef}")

        # 2. AArch64 disassembly checks (on aarch64 hosts/cross-compilers)
        if "aarch64" in subprocess.check_output([objdump, "-f", str(obj)], text=True):
            for fn in ("mi_free", "mi_free_size", "free", "lean_mi_theap_cache_init"):
                dis = subprocess.check_output([objdump, "-d", f"--disassemble={fn}", str(obj)], text=True)
                insns = [l for l in dis.splitlines() if re.match(r"^\s+[0-9a-f]+:\s+[0-9a-f]{8}\s+", l)]
                if len(insns) != 1 or not insns[0].strip().endswith("ret"):
                    raise SystemExit(f"check_alloc: {fn} is not a 1-instruction ret:\n{dis}")
            dis = subprocess.check_output([objdump, "-d", "--disassemble=lean_alloc_small_object_core", str(obj)], text=True)
            insns = [l for l in dis.splitlines() if re.match(r"^\s+[0-9a-f]+:\s+[0-9a-f]{8}\s+", l)]
            if len(insns) > 25:
                raise SystemExit(f"check_alloc: lean_alloc_small_object_core has {len(insns)} insns (> 25)")
            if any("mrs\t" in l or "tpidr_el0" in l or "ldxr" in l or "cas" in l or "ccmp\t" in l for l in insns):
                raise SystemExit(f"check_alloc: forbidden TLS/atomic insn in lean_alloc_small_object_core:\n{dis}")
            print(f"check_alloc: AArch64 disasm OK (lean_alloc_small_object_core={len(insns)} insns, free/mi_free=1 insn ret)")

        # 3. Compile and run unit tests (small 64 KiB arena for fast scrub/OOM tests)
        test_bin = tmp / "test_signer_alloc"
        subprocess.run(
            [cc, "-O2", "-D_FORTIFY_SOURCE=0", "-DSIGNER_ARENA_BYTES=65536",
             "-Wall", "-Wextra", "-Werror",
             str(ALLOC_DIR / "signer_alloc.c"), str(ALLOC_DIR / "test_signer_alloc.c"),
             "-o", str(test_bin)],
            check=True,
        )
        subprocess.run([str(test_bin)], check=True)
        print("check_alloc: ALL CHECKS PASSED")

if __name__ == "__main__":
    main()
