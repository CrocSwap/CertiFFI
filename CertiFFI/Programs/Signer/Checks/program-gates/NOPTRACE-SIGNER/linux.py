#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""NOPTRACE-SIGNER, Linux instance (Doug D3875): the pinned OSWitness check NOPTRACE, run on the sealed signer.
A program's profile may require only the library profile it extends and gates of its own (OSWitness deploy/tools/catalog.py),
and the library profile does not require NOPTRACE. So this gate runs that check and adds no condition of its own.
It takes the check from the pinned package: the library's lock file must have the digest in tools/deploy-programs.tsv,
and the check must have the digest in that lock file. The bytes that were compared are the bytes that run.
Phase: the seal only. kernel.yama.ptrace_scope is therefore read at the seal, not at launch and exit.
usage: as the library's deploy/checks/NOPTRACE/linux.py; all arguments are passed on.
'VERDICT PASS' (rc 0) or 'VERDICT FAIL' (rc 1); a missing file, a wrong digest or any error fails closed."""
from hashlib import sha256
from pathlib import Path
import sys

CHECK = "checks/NOPTRACE/linux.py"


def pinned(program):
    lib = program / ".lake/packages/OSWitness/deploy"
    head, *rows = [l.split("\t") for l in (program / "tools/deploy-programs.tsv").read_text().splitlines()]
    lock = (lib / "lock.tsv").read_bytes()
    if not rows or {r[head.index("lock_sha")] for r in rows} != {sha256(lock).hexdigest()}:
        raise ValueError("the library lock is not the pinned one")
    code = (lib / CHECK).read_bytes()
    if [l for l in lock.decode().splitlines() if l.split("\t")[1:2] == [CHECK]] != [f"file\t{CHECK}\t{sha256(code).hexdigest()}"]:
        raise ValueError(f"{CHECK} is not the locked one")
    return lib / CHECK, code


if __name__ == "__main__":
    try:
        path, code = pinned(Path(__file__).resolve().parents[3])
        print(f"library check {sha256(code).hexdigest()}")
        exec(compile(code, str(path), "exec"), {"__name__": "__main__", "__file__": str(path)})
        raise ValueError("the library check gave no verdict")
    except SystemExit:
        raise
    except Exception as e:  # fail closed
        print(f"ERROR {type(e).__name__}: {e}")
        print("VERDICT FAIL")
        sys.exit(1)
