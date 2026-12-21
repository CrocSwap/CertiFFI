"""Evidence check for the program premise D-VDSO-SIGNER (tools/programs/signer-v2; D2461 P8 split of D-VDSO).

The signer's side of the vDSO premise, on the pinned signer-v2 image and the committed vDSO dump (facts table only,
D2177). The image-side parts of D-VDSO, re-run through the shared _common functions (D-VDSO.py's own output is
byte-identical after the refactor):
 (1) Reach (vdso_reach, D-VDSO (4), Doug D2396): the post-seal closure of the pinned image (closure_b,
     resolve-indirect, prune-noreturn, from the bl roots after @facts:Signer.postSealRootOff) reaches the vDSO only
     through functions that read a glibc _dl_vdso_* pointer. Every such reader is clock_gettime, gettimeofday,
     clock_getres or getrandom. The only writer is _dl_non_dynamic_init, outside the closure, and the closure reaches
     at least one reader (non-vacuity).
 (2) Fallbacks (vdso_dump + vdso_svc, D-VDSO (0)/(3)): the dump hashes to its scan log. Every svc in it has a resolved
     number, the set of numbers is exactly the row's {113 clock_gettime, 114 clock_getres, 139 rt_sigreturn,
     169 gettimeofday, 278 getrandom}, and none is in @facts:Signer.filterAllow. So after the seal each fallback is a
     seccomp kill (Terminal).
NOT checked here (host half, constraint VDSO and D-VDSO): that the vDSO code has no msr and restores callee-saved
registers at every ret, and that the running kernel maps the dumped bytes (a per-boot host fact).
usage: python3 -I tools/evidence/check/D-VDSO-SIGNER.py [REPO_ROOT]"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, facts, vdso_dump, vdso_svc, vdso_reach

ROW_SVC = {113, 114, 139, 169, 278}
c = Check("D-VDSO-SIGNER")
fx = facts(c)
allow = {int(x) for x in fx.raw("filterAllow").split(",")}
roots, cl, reach, readers = vdso_reach(c, fx)
c.result("postSealVdso", ",".join(reach) or "none"); c.result("vdsoReaders", ",".join(readers))
so, h, dis, ins = vdso_dump(c)
svcs = set(vdso_svc(c, dis, allow))
if svcs != ROW_SVC: c.fail("vDSO svc numbers %r, the row names %r" % (sorted(svcs), sorted(ROW_SVC)))
c.result("svcNrs", ",".join(map(str, sorted(svcs))))
c.ok("post-seal closure %d functions reaches the vDSO only via %s; readers %s all named; vdso %s fallbacks %s, none in %s"
     % (len(cl), ",".join(reach), ",".join(readers), h[:8], sorted(svcs), sorted(allow)))
