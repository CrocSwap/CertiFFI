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
(c) PROGRAM, with --pid PID (the deployment): every file-backed mapping is of an --image file
(matched by dev:inode, not by name), and there are at most --segments N of them (the row's '4
image segments': N is the profile's number; default 4). The mappings are read from --maps FILE
(runtime-arch MED-1: after PR_SET_DUMPABLE(0) /proc/PID/maps is EACCES to a non-root reader, so
the maps are taken at a pre-dumpable probe point or from the run record) or, without --maps, from
/proc/PID/maps live (a root gate); unreadable -> a clear FAIL. That the mappings do not change
after the reading point is the program condition: none of mmap 222, mremap 216,
remap_file_pages 234, shmat 196, execve 221, execveat 281 is in the deployment's post-reading
syscall allowlist, --filter-allow N,N,... (a profile parameter from the static facts,
@facts:Signer.filterAllow); without it (c) FAILs. Without --pid, (c) is reported as not checked
here (INFO): it is the program part.
ROOT TRUST: a root process can rewrite and restore an image between the two readings without
moving what is compared only if it also restores ctime, which needs a clock change: root trust.
usage: python3 -I linux.py [--root /] --phase pre|exit --state FILE --image PATH [--image ...]
       [--pid PID [--maps FILE] --filter-allow N,N,...] [--segments N]
'VERDICT PASS' (rc 0) or 'VERDICT FAIL' (rc 1); a missing control or any error fails closed."""
import argparse, hashlib, json, os, sys

NOMAP_DENY = (196, 216, 221, 222, 234, 281)   # arm64: shmat, mremap, execve, mmap, remap_file_pages,
                                              # execveat


def filter_allow(spec, deny, cond, why):
    """The deployment's post-seal syscall allowlist (--filter-allow N,N,..., a profile parameter
    taken from the static facts, e.g. @facts:Signer.filterAllow): none of `deny` may be in it."""
    if spec is None:
        cond(False, f"needs --filter-allow (the post-seal syscall allowlist): {why}")
        return
    allow = {int(x) for x in spec.split(",") if x.strip()}
    hit = sorted(n for n in deny if n in allow)
    cond(not hit, f"post-seal allowlist ({len(allow)} syscalls) excludes {sorted(deny)}: "
                  f"{'yes' if not hit else f'NO, allows {hit}'} ({why})")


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
    ap.add_argument("--maps")
    ap.add_argument("--filter-allow")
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
        if a.maps:
            src = os.path.abspath(a.maps)
            print(f"NODE {src}")
        else:
            src = os.path.join(root, f"proc/{a.pid}/maps")
            print(f"NODE /proc/{a.pid}/maps")
        try:
            text = open(src).read()
        except PermissionError:
            text = None
            cond(False, f"(c) pid {a.pid}: {src} unreadable (EACCES: the deployment is non-dumpable; "
                        "give --maps from the pre-dumpable probe point or the run record)")
        ids = {(v["dev"], v["ino"]) for v in seen.values()}
        files, bad = 0, []
        for l in (text or "").splitlines():
            f = l.split(None, 5)
            dev, ino = f[3], int(f[4])
            if ino == 0:
                continue                      # anonymous, [heap], [stack], [vdso], [vvar]
            files += 1
            mj, mn = (int(x, 16) for x in dev.split(":"))
            if (os.makedev(mj, mn), ino) not in ids:
                bad.append(f[5].strip() if len(f) > 5 else f"{dev}:{ino}")
        cond(not bad, f"(c) pid {a.pid}: file mappings not of an image: {bad[:6]} (need none)")
        if text is not None:
            cond(files <= a.segments, f"(c) pid {a.pid}: {files} file-backed mapping(s) "
                                      f"(need <= {a.segments})")
        filter_allow(a.filter_allow, NOMAP_DENY, cond, "no new file mapping after the reading")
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
