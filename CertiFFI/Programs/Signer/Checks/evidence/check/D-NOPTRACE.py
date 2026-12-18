"""R3 evidence check for premise D-NOPTRACE (the static and recorded parts; D2177: facts table only).

 (1) Filter: ptrace 117, process_vm_readv 270, process_vm_writev 271, prctl 167, execve 221 and execveat 281
     are not in @facts:Signer.filterAllow, so post-seal the signer cannot invite a tracer, reset dumpable, or exec
     (an exec resets dumpability; reviewer-2 LOW-1) (seccomp kill).
 (2) The 10 full-strace runs of the pinned image (external.txt, hashed): each installs the filter once, makes only
     write and exit_group after it, and before it calls prctl(PR_SET_DUMPABLE, SUID_DUMP_DISABLE) = 0 exactly once;
     no run calls ptrace, process_vm_readv/writev or prctl(PR_SET_PTRACER), and none clones.
 (3) tools/evidence/gb10-noptrace-2026-12-16.txt (the at-seal probe): ptrace_scope = 1; the normal run gets EACCES
     on /proc/pid/mem O_RDONLY and O_RDWR and on /proc/pid/maps; the control run (dumpable rewritten to 1) gets OK
     on all three; no PR_SET_PTRACER / ptrace / process_vm_* in any run.
NOT re-checked: the kernel source argument (ptrace.c, base.c, process_vm_access.c, yama), and the operator premises
(a) no CAP_SYS_PTRACE tracer, (b) no tracer at launch.
usage: python3 -I tools/evidence/check/D-NOPTRACE.py [REPO_ROOT]"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, facts, strace_runs, strace_shape, EV

c = Check("D-NOPTRACE")
fx = facts(c)
allow = {int(x) for x in fx.raw("filterAllow").split(",")}
if allow & {117, 167, 221, 270, 271, 281}: c.fail("filterAllow %r admits ptrace/prctl/execve/process_vm" % sorted(allow))

runs = strace_runs(c)
for (p, ls), (pre, post) in zip(runs, strace_shape(c, runs)):
    d = [l for l in pre if l.startswith("prctl(PR_SET_DUMPABLE")]
    if d != ["prctl(PR_SET_DUMPABLE, SUID_DUMP_DISABLE) = 0"]: c.fail("%s: dumpable calls %r" % (p, d))
    bad = [l for l in ls if re.match(r"(ptrace|process_vm_readv|process_vm_writev|clone3?)\(", l) or "PR_SET_PTRACER" in l]
    if bad: c.fail("%s: %r" % (p, bad[:3]))
c.result("straceRuns", "%d runs: dumpable 0 pre-seal once each; no ptrace/process_vm/PTRACER/clone" % len(runs))

log = open(os.path.join(EV, "gb10-noptrace-2026-12-16.txt"), encoding="utf-8").read()
want = ["PTRACE_TEST normal open /proc/pid/mem O_RDONLY EACCES", "PTRACE_TEST normal open /proc/pid/mem O_RDWR EACCES",
        "PTRACE_TEST normal read /proc/pid/maps EACCES", "PTRACE_TEST control open /proc/pid/mem O_RDONLY OK",
        "PTRACE_TEST control open /proc/pid/mem O_RDWR OK", "PTRACE_TEST control read /proc/pid/maps OK"]
got = [l for l in log.splitlines() if l.startswith("PTRACE_TEST ")]
if got != want: c.fail("probe lines %r" % got)
if not re.search(r"(?m)^kernel\.yama\.ptrace_scope = 1$", log): c.fail("ptrace_scope line")
if not re.search(r"(?m)^## signer: any PR_SET_PTRACER / ptrace / process_vm_\* in any run\n  none$", log):
    c.fail("the log does not record 'none' for PR_SET_PTRACER / ptrace / process_vm_*")
c.ok("117/167/221/270/271/281 not allowed; %d strace runs: dumpable 0 once pre-seal, no tracer invitation; probe: EACCES x3 "
     "normal, OK x3 control" % len(runs))
