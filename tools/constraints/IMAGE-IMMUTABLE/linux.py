#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""IMAGE-IMMUTABLE, Linux instance: premise row D-IMAGEUNMOD (D2311 L2, note v5.10: '(a) the
backing files are unchanged during the run (host check). (c) the only file mappings are the 4
image segments'), NOPERF shape.
(a) HOST, every --image PATH (the deployment's backing files; a profile parameter, runtime-arch
18:24Z; without --image the check FAILs closed): at launch the content SHA-256 and the identity and
metadata (dev, inode, size, mode, uid, gid, nlink, mtime_ns, ctime_ns) are recorded; at exit
they must be identical (a write and a revert still moves mtime/ctime; a rename-over moves the
inode). Each path is also declared as a NODE, so the deploy gate snapshots it too.
(c) PROGRAM, with --pid PID (the deployment, at the seal): every file-backed mapping in
/proc/PID/maps is of an --image file (matched by dev:inode, not by name), and there are at most
--segments N of them (the row's '4 image segments': N is the profile's number; default 4).
Without --pid, (c) is reported as not checked here (INFO): it is the program part.
usage: python3 -I linux.py [--root /] --phase pre|exit --state FILE --image PATH [--image ...]
       [--pid PID] [--segments N]
'VERDICT PASS' (rc 0) or 'VERDICT FAIL' (rc 1); a missing control or any error fails closed."""
import argparse, hashlib, json, os, sys


def ident(path):
    s = os.stat(path)
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return {"sha256": h.hexdigest(), "dev": s.st_dev, "ino": s.st_ino, "size": s.st_size,
            "mode": s.st_mode, "uid": s.st_uid, "gid": s.st_gid, "nlink": s.st_nlink,
            "mtime_ns": s.st_mtime_ns, "ctime_ns": s.st_ctime_ns}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default="/")
    ap.add_argument("--phase", choices=("pre", "exit"), required=True)
    ap.add_argument("--state", required=True)
    ap.add_argument("--image", action="append", default=[])
    ap.add_argument("--pid", type=int)
    ap.add_argument("--segments", type=int, default=4)
    a = ap.parse_args()
    root = os.path.abspath(a.root)
    fail = False

    def cond(ok, what):
        nonlocal fail
        fail |= not ok
        print(f"{'PASS' if ok else 'FAIL'} {what}")

    cond(bool(a.image), f"{len(a.image)} image file(s)" if a.image else
         "needs --image PATH (the deployment's backing files)")
    seen = {}
    for p in a.image:
        ap_ = os.path.abspath(p)
        print(f"NODE {ap_}")
        seen[ap_] = ident(ap_)
        cond(True, f"image {ap_}: sha256 {seen[ap_]['sha256'][:16]}.. inode {seen[ap_]['ino']}")
    if a.pid is None:
        print("INFO (c) file mappings not checked here (no --pid): the program part, at the seal")
    else:
        rel = f"proc/{a.pid}/maps"
        print(f"NODE /{rel}")
        ids = {(v["dev"], v["ino"]) for v in seen.values()}
        files, bad = 0, []
        for l in open(os.path.join(root, rel)).read().splitlines():
            f = l.split(None, 5)
            dev, ino = f[3], int(f[4])
            if ino == 0:
                continue                      # anonymous, [heap], [stack], [vdso], [vvar]
            files += 1
            mj, mn = (int(x, 16) for x in dev.split(":"))
            if (os.makedev(mj, mn), ino) not in ids:
                bad.append(f[5].strip() if len(f) > 5 else f"{dev}:{ino}")
        cond(not bad, f"(c) pid {a.pid}: file mappings not of an image: {bad[:6]} (need none)")
        cond(files <= a.segments, f"(c) pid {a.pid}: {files} file-backed mapping(s) "
                                  f"(need <= {a.segments})")
    if a.phase == "pre":
        json.dump(seen, open(a.state, "w"))
        print(f"STATE {len(seen)} image file(s) -> {a.state}")
    else:
        before = json.load(open(a.state))
        for p in sorted(set(before) | set(seen)):
            b, n = before.get(p), seen.get(p)
            moved = sorted(k for k in (b or {}) if n is None or b[k] != n.get(k))
            cond(b is not None and n is not None and not moved,
                 f"image {p} launch -> exit unchanged" + (f" (moved: {moved})" if moved else "")
                 + ("" if b is not None and n is not None else " (not in both phases)"))
    print(f"VERDICT {'FAIL' if fail else 'PASS'}")
    sys.exit(1 if fail else 0)


if __name__ == "__main__":
    try:
        main()
    except SystemExit:
        raise
    except Exception as e:  # fail closed
        print(f"ERROR {type(e).__name__}: {e}")
        print("VERDICT FAIL")
        sys.exit(1)
