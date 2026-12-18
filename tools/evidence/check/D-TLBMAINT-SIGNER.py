"""Evidence check for the program premise D-TLBMAINT-SIGNER (tools/programs/signer-v2; D2461 P8 split of D-TLBMAINT).

Post-seal map neutrality of the signer, its own part, on the pinned signer-v2 image and its recorded runs (facts
table only, D2177):
 (1) Filter: @facts:Signer.filterAllow is a subset of NONMAP (epoll_pwait, read, write, exit, exit_group, futex),
     calls that cannot change the caller's mappings, so after the seal the signer cannot create, remove, remap or
     re-protect a mapping (seccomp kill). In particular mmap 222, munmap 215, mprotect 226, mremap 216 and madvise 233
     are not allowed.
 (2) The 10 full-strace runs of the pinned image (external.txt, hashed; the same files D-NOPTRACE reads): each installs
     the filter once and makes only write and exit_group after it. No run calls mmap, munmap, mremap or madvise, and
     each makes exactly one mprotect, before the seal, with PROT_READ (glibc RELRO).
 (3) Static census of the pinned image: the svc sites whose syscall number resolves to 222/215/226/216/233 are listed
     (RESULT mapSvc), and so are the sites that do not resolve (RESULT svcUnresolved). Nothing about them is proved
     here: after the seal (1) covers them, and before it (2) covers the paths the 10 runs took. RESIDUAL: a pre-seal
     path the 10 runs did not take may still map, unmap or re-protect. The premise's claim about the whole run rests
     on the recorded runs, not on control flow.
NOT checked here (host half, constraint TLBMAINT): that the kernel's own page-table changes (migration, compaction,
NUMA balancing, reclaim, KSM) keep the TLB-off abstraction sound.
usage: python3 -I tools/evidence/check/D-TLBMAINT-SIGNER.py [REPO_ROOT]"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, facts, image, run, svc_numbers, strace_runs, strace_shape, NONMAP

MAP = {222: "mmap", 215: "munmap", 226: "mprotect", 216: "mremap", 233: "madvise"}
# reviewer-2 LOW-1: an allow-list, not a deny-list. Mappings also change via brk 214, pkey_mprotect 288,
# remap_file_pages 234, shmat 196, shmdt 197, mseal 462 and more, so every post-seal call must be one of these,
# none of which can create, remove, remap or re-protect a mapping of the caller.
# NONMAP (the named non-mapping list) is _common.NONMAP, shared with the NORESIDUAL/NORMALLEAF-SIGNER checks
c = Check("D-TLBMAINT-SIGNER")
fx = facts(c)
allow = {int(x) for x in fx.raw("filterAllow").split(",")}
if allow & set(MAP): c.fail("filterAllow %r admits a mapping call" % sorted(allow))
if not allow <= set(NONMAP): c.fail("filterAllow %r admits calls outside the non-mapping list %r" % (sorted(allow), sorted(NONMAP)))

runs = strace_runs(c)
if len(runs) != 10: c.fail("%d strace runs, want exactly 10" % len(runs))
for (p, ls), (pre, post) in zip(runs, strace_shape(c, runs)):
    bad = [l for l in ls if re.match(r"(mmap|munmap|mremap|madvise)\(", l)]
    if bad: c.fail("%s: %r" % (p, bad[:3]))
    mp = [l for l in ls if l.startswith("mprotect(")]
    if len(mp) != 1 or mp[0] not in pre or not re.fullmatch(r"mprotect\(0x[0-9a-f]+, \d+, PROT_READ\) = 0", mp[0]):
        c.fail("%s: mprotect calls %r (want one pre-seal PROT_READ)" % (p, mp))
c.result("straceRuns", "%d runs: no mmap/munmap/mremap/madvise; one pre-seal mprotect PROT_READ each" % len(runs))

img, sha = image(c, fx)
sv = svc_numbers(run("objdump", "-d", "--no-show-raw-insn", img).splitlines())
ms = sorted((f, a, MAP[n]) for f, a, n in sv if n in MAP)
unl = sorted((f, a) for f, a, n in sv if n is None)
c.result("mapSvc", ",".join("%s@%#x:%s" % m for m in ms))
c.result("svcUnresolved", ",".join("%s@%#x" % u for u in unl))
c.ok("222/215/226/216/233 not allowed; %d strace runs: no mmap/munmap/mremap/madvise, one pre-seal mprotect PROT_READ; "
     "image %s: %d mapping svc sites, %d unresolved (listed)" % (len(runs), sha[:8], len(ms), len(unl)))
