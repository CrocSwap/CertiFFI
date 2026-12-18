"""Evidence check for the program premise D-NOPTRACE-SIGNER (tools/programs/signer-v2; D2461 P8 split of D-NOPTRACE).

The signer's own part: it makes itself non-dumpable before the seal and never invites a tracer. Checked on the pinned
signer-v2 image and its recorded runs (facts table only, D2177):
 (1) Filter: ptrace 117, process_vm_readv 270, process_vm_writev 271, prctl 167, execve 221 and execveat 281 are not
     in @facts:Signer.filterAllow, so after the seal the signer cannot reset dumpable, invite a tracer or exec.
 (2) The 10 full-strace runs of the pinned image (external.txt, hashed; the same files D-NOPTRACE reads): each installs
     the filter once and makes only write and exit_group after it. Before it each calls
     prctl(PR_SET_DUMPABLE, SUID_DUMP_DISABLE) = 0 exactly once. No run calls ptrace, process_vm_readv/writev,
     prctl(PR_SET_PTRACER) or clone/clone3.
 (3) Static census of the pinned image: no svc whose syscall number resolves to 117/270/271, and no function named
     ptrace or process_vm_*. Sites whose number does not resolve are listed (RESULT svcUnresolved, as D-RSEQ does), not
     proved. After the seal (1) covers them. Before it, (2) covers the paths the 10 runs took. RESIDUAL (reviewer-2
     LOW-3): a pre-seal path not exercised by the 10 runs that reaches an unresolved svc with number 117/270/271 is not
     excluded here. No other check closes it: D-ALLOCOUT's census is of allocator stores, not syscall numbers.
PR_SET_PTRACER is excluded by the recorded runs (2) only. reviewer-2 LOW-2 proposes a static proof via the fail-closed
prctl arg0 resolver of D-LINUXMAP (v). That resolver is in the D2476 layout commit (batch held for Doug), not on master,
so this is a follow-up once that batch lands.
NOT checked here (host half, D-NOPTRACE and constraint NOPTRACE): the at-seal probe (ptrace_scope, EACCES on
/proc/pid/mem), the kernel source argument, and the operator premises (no CAP_SYS_PTRACE tracer, no tracer at launch).
'Before the seal' comes from the run order of (2), not from the image's control flow.
usage: python3 -I tools/evidence/check/D-NOPTRACE-SIGNER.py [REPO_ROOT]"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, facts, image, run, svc_numbers, parse_funcs, strace_runs, strace_shape

c = Check("D-NOPTRACE-SIGNER")
fx = facts(c)
allow = {int(x) for x in fx.raw("filterAllow").split(",")}
if allow & {117, 167, 221, 270, 271, 281}: c.fail("filterAllow %r admits ptrace/prctl/execve/process_vm" % sorted(allow))

runs = strace_runs(c)
for (p, ls), (pre, post) in zip(runs, strace_shape(c, runs)):
    d = [l for l in pre if l.startswith("prctl(PR_SET_DUMPABLE")]
    if d != ["prctl(PR_SET_DUMPABLE, SUID_DUMP_DISABLE) = 0"]: c.fail("%s: dumpable calls %r" % (p, d))
    bad = [l for l in ls if re.match(r"(ptrace|process_vm_readv|process_vm_writev|clone3?)\(", l) or "PR_SET_PTRACER" in l]
    if bad: c.fail("%s: %r" % (p, bad[:3]))
if len(runs) != 10: c.fail("%d strace runs, want exactly 10" % len(runs))   # reviewer-2 LOW-1
c.result("straceRuns", "%d runs: dumpable 0 pre-seal once each; no ptrace/process_vm/PTRACER/clone" % len(runs))

img, sha = image(c, fx)
lines = run("objdump", "-d", "--no-show-raw-insn", img).splitlines()
sv = svc_numbers(lines)
hit = [(f, hex(a), n) for f, a, n in sv if n in (117, 270, 271)]
if hit: c.fail("svc ptrace/process_vm sites %r" % hit[:3])
named = sorted(f for f in parse_funcs(lines) if re.search(r"(^|_)ptrace$|process_vm_(readv|writev)", f))
if named: c.fail("tracer functions present %r" % named)
unl = sorted((f, a) for f, a, n in sv if n is None); unres = len(unl)
c.result("svcUnresolved", ",".join("%s@%#x" % u for u in unl))
c.result("imageCensus", "%d svc sites, none resolves to 117/270/271, %d unresolved; no ptrace/process_vm_* function; on %s"
         % (len(sv), unres, sha[:8]))
c.ok("117/167/221/270/271/281 not allowed; %d strace runs: dumpable 0 once pre-seal, no tracer invitation; image: no "
     "ptrace/process_vm site (%d unresolved svc)" % (len(runs), unres))
