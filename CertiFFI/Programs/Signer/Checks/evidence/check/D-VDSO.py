"""R3 evidence check for premise D-VDSO (static parts, over the committed vDSO dump; allowlist from facts).

 (0) the dump tools/evidence/vdso/vdso-*.so hashes to the sha256 recorded in the scan log vdso-scan-*.txt;
 (1) objdump: 0 msr; every mrs reads cntvctss_el0;
 (2) closure_vdso.py over every exported __kernel_* function: every function 'callee-saved OK' with msr=0,
     indirect=0, jt=0;
 (3) every svc has x8 resolved (_common.svc_numbers, conservative) to an immediate, and none is in
     @facts:Signer.filterAllow (so each fallback is a seccomp kill post-seal);
 (4) (Doug D2396, D2311 L4 option A) on the pinned image (facts sha): the post-seal code is the tail of the function
     holding @facts:Signer.postSealRootOff, which has no control transfer but bl; its sound indirect closure
     (closure_b --resolve-indirect --prune-noreturn from those bl targets) reaches the vDSO only through the functions
     this row names: every image function that reads a glibc _dl_vdso_* pointer, directly or through its GOT slot
     (an R_AARCH64_RELATIVE word whose addend is that pointer; adrp/adr/add value tracking per function), is
     clock_gettime, gettimeofday, clock_getres or getrandom; the only other references are stores in
     _dl_non_dynamic_init, which is outside the post-seal closure; and the closure does reach a reader (non-vacuity).
That the running kernel maps the same bytes is a per-boot host fact (launch check), not checked here.
usage: python3 -I tools/evidence/check/D-VDSO.py [REPO_ROOT]"""
import glob, hashlib, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import collections
from _common import Check, facts, image, run, svc_numbers, EV, vdso_dump, vdso_svc, vdso_reach

c = Check("D-VDSO")
fx = facts(c)
allow = {int(x) for x in fx.raw("filterAllow").split(",")}
so, h, dis, ins = vdso_dump(c)
VD = os.path.join(EV, "vdso")
if any(op == "msr" for _, _, op, _ in ins): c.fail("msr in the vDSO")
mrs = [a for _, _, op, a in ins if op == "mrs"]
if any(not re.match(r"^[xw]\d+, cntvctss_el0$", a) for a in mrs): c.fail("mrs of another register: %r" % mrs)

exports = sorted(m.group(1) for m in re.finditer(r" T (__kernel_\w+)(?:@@\S+)?$", run("nm", "-D", so), re.M))
if not exports: c.fail("no exported __kernel_* functions")
out = run("python3", "-I", os.path.join(VD, "closure_vdso.py"), so, *exports)
rows = re.findall(r"^  0x[0-9a-f]+\s+0x[0-9a-f]+ [0-9a-f]{64} (\S+) \| msr=(\d+) svc=\d+ indirect=(\d+) .*jt=(\d+) \| (.*)$", out, re.M)
heads = re.findall(r"^## root (\S+): (\d+) functions", out, re.M)
if sorted(r for r, _ in heads) != exports or len(rows) != sum(int(n) for _, n in heads): c.fail("closure listing: %r" % heads)
bad = [r for r in rows if r[1] != "0" or r[2] != "0" or r[3] != "0" or r[4].strip() != "callee-saved OK"]
if bad: c.fail("closure functions failing: %r" % bad)

svcs = vdso_svc(c, dis, allow)
# (4) post-seal vDSO reach = the named functions (Doug D2396)
roots, cl, reach, readers = vdso_reach(c, fx)
c.result("postSealRoots", ",".join(roots)); c.result("postSealClosure", len(cl)); c.result("postSealVdso", ",".join(reach) or "none")
c.result("vdsoReaders", ",".join(readers))
c.result("sha", h); c.result("mrs", len(mrs)); c.result("closureFns", len(rows)); c.result("svcNrs", ",".join(map(str, sorted(set(svcs)))))
c.ok("post-seal closure %d functions reaches the vDSO only via %s (D-VDSO named); "
     % (len(cl), ",".join(reach)) + "vdso %s: 0 msr, %d mrs all cntvctss_el0; %d exports, %d closure functions callee-saved OK; svc %s outside %s"
     % (h[:8], len(mrs), len(exports), len(rows), sorted(set(svcs)), sorted(allow)))
