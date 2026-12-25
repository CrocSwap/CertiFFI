#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""R3 evidence check for premise D-R1-MLOCK (boss D2448 R3 P5; static and recorded parts; facts table only).

 (1) Static, on the pinned image (_common.mlock_seal): the post-seal allowlist @facts:Signer.filterAllow admits
     none of munlock 229, mlockall 230, munlockall 231; the image's one mlockall svc and one seccomp svc are in one
     function (the seal), mlockall first, with x0 = 3 (MCL_CURRENT|MCL_FUTURE); between them the code is straight
     line (only prctl 167), every svc checked by `cbnz x0` to one failure handler that never returns and only
     calls exit_group. So in every run that seals, all VMAs are VM_LOCKED and mm->def_flags has VM_LOCKED before
     the filter is installed, and after it nothing can clear them (no munlock/munlockall/mlockall, no mmap at all).
 (2) The 10 full-strace runs (external.txt, hashed): each calls mlockall(MCL_CURRENT|MCL_FUTURE) = 0 exactly once,
     before the seal, and none calls munlock or munlockall.
NOT re-checked: the kernel source argument (mm/mlock.c: MCL_FUTURE sets mm->def_flags; VM_LOCKED folios are
not reclaimed); the svc sites the conservative resolver cannot number (INFO line), which are not between the lock
and the seal by (1) and after it are under the filter; migration of locked pages (D-R1-COMPACT, D-R1-HOTPLUG).
usage: python3 -I tools/evidence/check/D-R1-MLOCK.py [REPO_ROOT]"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, facts, image, run, mlock_seal, strace_runs, strace_shape

c = Check("D-R1-MLOCK")
fx = facts(c)
allow = {int(x) for x in fx.raw("filterAllow").split(",")}
img, _ = image(c, fx)
bad, F, unres = mlock_seal(run("objdump", "-d", "--no-show-raw-insn", img).splitlines(), allow)
for b in bad: c.fail(b)
print("INFO svc sites the resolver leaves unnumbered, in: %s" % ", ".join(unres))
c.result("sealLocks", "allowlist %s has no munlock/mlockall/munlockall; mlockall(3) then prctl then seccomp, straight line in %s; failure -> exit_group" % (sorted(allow), F))

runs = strace_runs(c)
for (p, ls), (pre, post) in zip(runs, strace_shape(c, runs)):
    m = [l for l in pre if l.startswith("mlockall(")]
    if m != ["mlockall(MCL_CURRENT|MCL_FUTURE) = 0"]: c.fail("%s: mlockall calls %r" % (p, m))
    u = [l for l in ls if re.match(r"munlock(all)?\(", l)]
    if u: c.fail("%s: %r" % (p, u[:3]))
c.result("straceRuns", "%d runs: mlockall(MCL_CURRENT|MCL_FUTURE) = 0 once before the seal; no munlock/munlockall" % len(runs))
c.ok("seal locks first, nothing can unlock after; %d strace runs agree" % len(runs))
