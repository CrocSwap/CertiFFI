#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plants for IMAGE-IMMUTABLE/linux.py, both ways. Image files are real temp files (pre, then an
optional mutation, then exit). REAL (c) probes on --root /: a child that maps only image files
(it maps one image file, the check is given its own interpreter's files as images too) PASSes;
an extra mapping of a non-image file FAILs; too many mappings for --segments FAILs.
Prints 'PLANT <name> <expected> <rc> VERDICT <v>'; a plant whose reason line is missing prints
'VERDICT NONE'."""
import ctypes, mmap, os, shutil, signal, subprocess, sys, tempfile, time

CHECK = os.path.join(os.path.dirname(os.path.abspath(__file__)), "linux.py")


def run(phase, st, images, extra=()):
    return subprocess.run([sys.executable, "-I", CHECK, "--phase", phase, "--state", st,
                           *sum((["--image", i] for i in images), []), *extra],
                          capture_output=True, text=True, timeout=60)


def report(name, expect, r, need=()):
    v = [l for l in r.stdout.splitlines() if l.startswith("VERDICT ")]
    for n in need:
        if n not in r.stdout:
            v = [f"VERDICT NONE (missing: {n})"]
    print(f"PLANT {name} {expect} {r.returncode} {v[-1] if v else 'VERDICT NONE'}")
    if os.environ.get("PLANT_VERBOSE"):
        print(r.stdout + r.stderr)


def plant(name, expect, mutate=None, n=2, pre_images=None, need=(), pre_only=False):
    d = tempfile.mkdtemp(prefix="rta-imgimm-")
    try:
        imgs = [os.path.join(d, f"seg{i}.bin") for i in range(n)]
        for i, p in enumerate(imgs):
            open(p, "wb").write(bytes([i]) * 4096)
        st = os.path.join(d, "st.json")
        r = run("pre", st, imgs if pre_images is None else pre_images(imgs))
        if not pre_only:
            if mutate:
                mutate(imgs, d)
            r = run("exit", st, imgs)
        report(name, expect, r, tuple(f"NODE {i}" for i in imgs[:1]) + tuple(need))
    finally:
        shutil.rmtree(d)


def rewrite_same(imgs, d):
    b = open(imgs[0], "rb").read()
    time.sleep(0.01)
    open(imgs[0], "wb").write(b)          # same bytes, but mtime/ctime move


def rename_over(imgs, d):
    t = os.path.join(d, "new.bin")
    shutil.copy(imgs[0], t)
    os.replace(t, imgs[0])                # same bytes, new inode


plant("unchanged", "PASS")
plant("no-image-arg", "FAIL", n=0, pre_only=True, need=("needs --image",))
plant("image-missing", "FAIL", pre_images=lambda i: i + ["/nonexistent/seg9.bin"], pre_only=True)
plant("content-flipped", "FAIL", mutate=lambda i, d: open(i[1], "r+b").write(b"\xff"),
      need=("moved: ['ctime_ns', 'mtime_ns', 'sha256']",))
plant("rewritten-same-bytes", "FAIL", mutate=rewrite_same, need=("mtime_ns",))
plant("renamed-over-same-bytes", "FAIL", mutate=rename_over, need=("'ino'",))
plant("chmod-during-run", "FAIL", mutate=lambda i, d: os.chmod(i[0], 0o666), need=("'mode'",))
plant("hardlinked-during-run", "FAIL", mutate=lambda i, d: os.link(i[0], os.path.join(d, "l")),
      need=("'nlink'",))
plant("image-deleted", "FAIL", mutate=lambda i, d: os.unlink(i[0]))
plant("image-set-changed", "FAIL", pre_images=lambda i: i[:1], need=("not in both phases",))


ALLOW = ("--filter-allow", "94,64,98,22")   # tools/facts/signer.tsv filterAllow


def real(name, expect, extra_map, segments, need, extra=ALLOW, nodump=False, record=False):
    """A child maps image files then sleeps; images = the child's own interpreter files (every file
    mapping it already has) + the mapped image, optionally plus a non-image mapping."""
    d = tempfile.mkdtemp(prefix="rta-imgimm-real-")
    rd, wr = os.pipe()
    img, other = os.path.join(d, "image.bin"), os.path.join(d, "other.bin")
    open(img, "wb").write(b"\x01" * 4096)
    open(other, "wb").write(b"\x02" * 4096)
    pid = os.fork()
    if pid == 0:
        os.close(rd)
        keep = [mmap.mmap(os.open(img, os.O_RDONLY), 4096, prot=mmap.PROT_READ)]
        if extra_map:
            keep.append(mmap.mmap(os.open(other, os.O_RDONLY), 4096, prot=mmap.PROT_READ))
        if record or nodump:   # the pre-dumpable probe point: the process's own maps, recorded
            open(os.path.join(d, "maps.rec"), "w").write(open("/proc/self/maps").read())
        if nodump:
            ctypes.CDLL(None).prctl(4, 0, 0, 0, 0)    # PR_SET_DUMPABLE 0
        os.write(wr, b"r")
        time.sleep(30)
        os._exit(0)
    os.close(wr)
    os.read(rd, 1)
    try:
        mp = os.path.join(d, "maps.rec") if record or nodump else f"/proc/{pid}/maps"
        maps = [l.split(None, 5) for l in open(mp).read().splitlines()]
        if record:
            extra = tuple(extra) + ("--maps", mp)
        own = sorted({f[5].strip() for f in maps if len(f) > 5 and int(f[4]) != 0
                      and f[5].strip() not in (img, other)})
        nseg = sum(1 for f in maps if int(f[4]) != 0)
        st = os.path.join(d, "st.json")
        r = run("pre", st, own + [img], ("--pid", str(pid), "--segments", str(nseg + segments),
                                          *extra))
        report(name, expect, r, need)
    finally:
        os.kill(pid, signal.SIGKILL)
        os.waitpid(pid, 0)
        shutil.rmtree(d)


if os.path.exists("/proc/self/maps"):
    real("real-only-image-mappings", "PASS", False, 0, ("file mappings not of an image: []",))
    real("real-extra-non-image-mapping", "FAIL", True, 0, ("other.bin",))
    real("real-too-many-mappings", "FAIL", False, -1, ("file-backed mapping(s)",))
    real("real-nondumpable-live-maps-unreadable", "FAIL", False, 0, ("unreadable (EACCES",),
         nodump=True)
    real("real-nondumpable-recorded-maps", "PASS", False, 0, ("file mappings not of an image: []",),
         nodump=True, record=True)
    real("real-recorded-maps-extra-mapping", "FAIL", True, 0, ("other.bin",), nodump=True,
         record=True)
    real("real-no-filter-allow", "FAIL", False, 0, ("needs --filter-allow",), extra=())
    real("real-allowlist-has-mmap", "FAIL", False, 0, ("NO, allows [222]",),
         extra=("--filter-allow", "94,64,98,22,222"))
